//! Defines the `TxBuilder` trait, and the `SpecTxBuilder` type
#![allow(dead_code)]

use core::cmp;
use core::ops::Deref;

use bitcoin::secp256k1::{self, PublicKey, Secp256k1};

use crate::ln::chan_utils::{
	commit_tx_fee_sat, htlc_success_tx_weight, htlc_timeout_tx_weight, htlc_tx_fees_sat,
	RgbClosingAnchor, RgbClosingOutputs, RgbCommitmentAnchor,
	second_stage_tx_fees_sat, ChannelTransactionParameters, CommitmentTransaction,
	AssetCommitmentInput, HTLCOutputInCommitment,
};
use crate::ln::channel::{CommitmentStats, ANCHOR_OUTPUT_VALUE_SATOSHI};
use crate::ln::rgb::{
	RgbBalanceOutputs, RgbChannelState, RgbClosingRequest, RgbCommitmentAllocation,
	RgbCommitmentRequest, RgbHtlc, RgbHtlcRequest, RgbOutputAmount,
};
use crate::sign::ChannelSigner;
use crate::prelude::*;
use crate::types::features::ChannelTypeFeatures;
use crate::util::logger::Logger;

pub(crate) struct HTLCAmountDirection {
	pub outbound: bool,
	pub amount_msat: u64,
}

impl HTLCAmountDirection {
	fn is_dust(
		&self, local: bool, feerate_per_kw: u32, broadcaster_dust_limit_satoshis: u64,
		channel_type: &ChannelTypeFeatures,
	) -> bool {
		let (success_tx_fee_sat, timeout_tx_fee_sat) =
			second_stage_tx_fees_sat(channel_type, feerate_per_kw);
		let htlc_tx_fee_sat =
			if self.outbound == local { timeout_tx_fee_sat } else { success_tx_fee_sat };
		self.amount_msat / 1000 < broadcaster_dust_limit_satoshis + htlc_tx_fee_sat
	}
}

pub(crate) struct NextCommitmentStats {
	pub is_outbound_from_holder: bool,
	pub inbound_htlcs_count: usize,
	pub inbound_htlcs_value_msat: u64,
	pub holder_balance_before_fee_msat: u64,
	pub counterparty_balance_before_fee_msat: u64,
	pub nondust_htlc_count: usize,
	pub commit_tx_fee_sat: u64,
	pub dust_exposure_msat: u64,
	pub extra_accepted_htlc_dust_exposure_msat: u64,
}

impl NextCommitmentStats {
	pub(crate) fn get_holder_counterparty_balances_incl_fee_msat(&self) -> Result<(u64, u64), ()> {
		if self.is_outbound_from_holder {
			Ok((
				self.holder_balance_before_fee_msat
					.checked_sub(self.commit_tx_fee_sat * 1000)
					.ok_or(())?,
				self.counterparty_balance_before_fee_msat,
			))
		} else {
			Ok((
				self.holder_balance_before_fee_msat,
				self.counterparty_balance_before_fee_msat
					.checked_sub(self.commit_tx_fee_sat * 1000)
					.ok_or(())?,
			))
		}
	}
}

fn commit_plus_htlc_tx_fees_msat(
	local: bool, next_commitment_htlcs: &[HTLCAmountDirection], dust_buffer_feerate: u32,
	feerate: u32, broadcaster_dust_limit_satoshis: u64, channel_type: &ChannelTypeFeatures,
) -> (u64, u64) {
	let accepted_nondust_htlcs = next_commitment_htlcs
		.iter()
		.filter(|htlc| {
			htlc.outbound != local
				&& !htlc.is_dust(
					local,
					dust_buffer_feerate,
					broadcaster_dust_limit_satoshis,
					channel_type,
				)
		})
		.count();
	let offered_nondust_htlcs = next_commitment_htlcs
		.iter()
		.filter(|htlc| {
			htlc.outbound == local
				&& !htlc.is_dust(
					local,
					dust_buffer_feerate,
					broadcaster_dust_limit_satoshis,
					channel_type,
				)
		})
		.count();

	let commitment_fee_sat =
		commit_tx_fee_sat(feerate, accepted_nondust_htlcs + offered_nondust_htlcs, channel_type);
	let second_stage_fees_sat =
		htlc_tx_fees_sat(feerate, accepted_nondust_htlcs, offered_nondust_htlcs, channel_type);
	let total_fees_msat = (commitment_fee_sat + second_stage_fees_sat) * 1000;

	let extra_accepted_htlc_commitment_fee_sat = commit_tx_fee_sat(
		feerate,
		accepted_nondust_htlcs + 1 + offered_nondust_htlcs,
		channel_type,
	);
	let extra_accepted_htlc_second_stage_fees_sat =
		htlc_tx_fees_sat(feerate, accepted_nondust_htlcs + 1, offered_nondust_htlcs, channel_type);
	let extra_accepted_htlc_total_fees_msat =
		(extra_accepted_htlc_commitment_fee_sat + extra_accepted_htlc_second_stage_fees_sat) * 1000;

	(total_fees_msat, extra_accepted_htlc_total_fees_msat)
}

fn subtract_addl_outputs(
	is_outbound_from_holder: bool, value_to_self_after_htlcs_msat: u64,
	value_to_remote_after_htlcs_msat: u64, channel_type: &ChannelTypeFeatures,
) -> Result<(u64, u64), ()> {
	let total_anchors_sat = if channel_type.supports_anchors_zero_fee_htlc_tx() {
		ANCHOR_OUTPUT_VALUE_SATOSHI * 2
	} else {
		0
	};

	// We MUST use checked subs here, as the funder's balance is not guaranteed to be greater
	// than or equal to `total_anchors_sat`.
	//
	// This is because when the remote party sends an `update_fee` message, we build the new
	// commitment transaction *before* checking whether the remote party's balance is enough to
	// cover the total anchor sum.

	if is_outbound_from_holder {
		Ok((
			value_to_self_after_htlcs_msat.checked_sub(total_anchors_sat * 1000).ok_or(())?,
			value_to_remote_after_htlcs_msat,
		))
	} else {
		Ok((
			value_to_self_after_htlcs_msat,
			value_to_remote_after_htlcs_msat.checked_sub(total_anchors_sat * 1000).ok_or(())?,
		))
	}
}

fn get_dust_buffer_feerate(feerate_per_kw: u32) -> u32 {
	// When calculating our exposure to dust HTLCs, we assume that the channel feerate
	// may, at any point, increase by at least 10 sat/vB (i.e 2530 sat/kWU) or 25%,
	// whichever is higher. This ensures that we aren't suddenly exposed to significantly
	// more dust balance if the feerate increases when we have several HTLCs pending
	// which are near the dust limit.
	let feerate_plus_quarter = feerate_per_kw.checked_mul(1250).map(|v| v / 1000);
	cmp::max(feerate_per_kw.saturating_add(2530), feerate_plus_quarter.unwrap_or(u32::MAX))
}

pub(crate) trait TxBuilder {
	fn get_next_commitment_stats(
		&self, local: bool, is_outbound_from_holder: bool, channel_value_satoshis: u64,
		value_to_holder_msat: u64, next_commitment_htlcs: &[HTLCAmountDirection],
		addl_nondust_htlc_count: usize, feerate_per_kw: u32,
		dust_exposure_limiting_feerate: Option<u32>, broadcaster_dust_limit_satoshis: u64,
		channel_type: &ChannelTypeFeatures,
	) -> Result<NextCommitmentStats, ()>;
	fn commit_tx_fee_sat(
		&self, feerate_per_kw: u32, nondust_htlc_count: usize, channel_type: &ChannelTypeFeatures,
	) -> u64;
	fn subtract_non_htlc_outputs(
		&self, is_outbound_from_holder: bool, value_to_self_after_htlcs: u64,
		value_to_remote_after_htlcs: u64, channel_type: &ChannelTypeFeatures,
	) -> (u64, u64);
	fn build_commitment_transaction<L: Deref>(
		&self, local: bool, commitment_number: u64, per_commitment_point: &PublicKey,
		channel_parameters: &ChannelTransactionParameters, secp_ctx: &Secp256k1<secp256k1::All>,
		value_to_self_msat: u64, htlcs_in_tx: Vec<HTLCOutputInCommitment>, feerate_per_kw: u32,
		broadcaster_dust_limit_satoshis: u64, rgb: Option<RgbCommitmentInput<'_>>, logger: &L,
	) -> (CommitmentTransaction, CommitmentStats)
	where
		L::Target: Logger,
	{
		self.build_anchored_commitment_transaction(
			local,
			commitment_number,
			per_commitment_point,
			channel_parameters,
			secp_ctx,
			value_to_self_msat,
			htlcs_in_tx,
			feerate_per_kw,
			broadcaster_dust_limit_satoshis,
			rgb,
			None,
			logger,
		)
	}
	fn build_anchored_commitment_transaction<L: Deref>(
		&self, local: bool, commitment_number: u64, per_commitment_point: &PublicKey,
		channel_parameters: &ChannelTransactionParameters, secp_ctx: &Secp256k1<secp256k1::All>,
		value_to_self_msat: u64, htlcs_in_tx: Vec<HTLCOutputInCommitment>, feerate_per_kw: u32,
		broadcaster_dust_limit_satoshis: u64, rgb: Option<RgbCommitmentInput<'_>>,
		asset: Option<AssetCommitmentInput<'_>>, logger: &L,
	) -> (CommitmentTransaction, CommitmentStats)
	where
		L::Target: Logger;
}

pub(crate) struct RgbCommitmentInput<'a> {
	pub state: RgbChannelState,
	pub signer: &'a dyn ChannelSigner,
}

struct RgbAnchorFor<'a> {
	input: &'a RgbCommitmentInput<'a>,
	for_counterparty: bool,
}

pub(crate) fn commitment_allocation(
	state: &RgbChannelState, for_counterparty: bool, nondust_htlcs: &[HTLCOutputInCommitment],
) -> Option<RgbCommitmentAllocation> {
	let htlcs = nondust_htlcs
		.iter()
		.map(|htlc| {
			htlc.rgb_amount.map(|amount| RgbHtlc { offered: htlc.offered, amount })
		})
		.collect::<Option<Vec<_>>>()?;
	state.allocate(for_counterparty, &htlcs).ok()
}

pub(crate) fn resolve_rgb_outputs(
	allocation: &RgbCommitmentAllocation, balances: &RgbBalanceOutputs,
	nondust_htlcs: &[HTLCOutputInCommitment],
) -> Option<Vec<RgbOutputAmount>> {
	if allocation.htlcs.len() != nondust_htlcs.len() {
		return None;
	}
	let placed = [
		(allocation.to_broadcaster, balances.to_broadcaster),
		(allocation.to_countersignatory, balances.to_countersignatory),
	]
	.into_iter()
	.chain(
		allocation
			.htlcs
			.iter()
			.copied()
			.zip(nondust_htlcs.iter().map(|htlc| htlc.transaction_output_index)),
	);

	let mut outputs = Vec::new();
	for (amount, vout) in placed {
		if amount == 0 {
			continue;
		}
		outputs.push(RgbOutputAmount { vout: vout?, amount });
	}
	Some(outputs)
}

pub(crate) struct RgbClosingInput<'a> {
	pub local_amount: u64,
	pub remote_amount: u64,
	pub signer: &'a dyn ChannelSigner,
}

impl RgbClosingAnchor for RgbClosingInput<'_> {
	fn anchor(
		&self, closing: &bitcoin::Transaction, placed: &RgbClosingOutputs,
	) -> Option<[u8; 32]> {
		let mut outputs = Vec::with_capacity(2);
		for (amount, vout) in
			[(self.local_amount, placed.to_holder), (self.remote_amount, placed.to_counterparty)]
		{
			if amount == 0 {
				continue;
			}
			outputs.push(RgbOutputAmount { vout: vout?, amount });
		}
		outputs.sort_unstable_by_key(|output| output.vout);
		self.signer.rgb_closing_anchor(&RgbClosingRequest {
			closing,
			anchor_vout: placed.anchor,
			outputs: &outputs,
		})
	}
}

impl RgbCommitmentAnchor for RgbAnchorFor<'_> {
	fn anchor(
		&self, commitment_number: u64, commitment: &bitcoin::Transaction,
		balances: &RgbBalanceOutputs, nondust_htlcs: &[HTLCOutputInCommitment],
	) -> Option<[u8; 32]> {
		let allocation =
			commitment_allocation(&self.input.state, self.for_counterparty, nondust_htlcs)?;
		let outputs = resolve_rgb_outputs(&allocation, balances, nondust_htlcs)?;
		self.input.signer.rgb_commitment_anchor(&RgbCommitmentRequest {
			commitment_number,
			for_counterparty: self.for_counterparty,
			commitment,
			outputs: &outputs,
		})
	}

	fn htlc_anchor(
		&self, commitment_number: u64, htlc_transaction: &bitcoin::Transaction,
		htlc: &HTLCOutputInCommitment,
	) -> Option<[u8; 32]> {
		self.input.signer.rgb_htlc_anchor(&RgbHtlcRequest {
			commitment_number,
			for_counterparty: self.for_counterparty,
			htlc_transaction,
			anchor_vout: htlc_transaction.output.len() as u32,
			amount: htlc.rgb_amount,
		})
	}
}

pub(crate) struct SpecTxBuilder {}

impl TxBuilder for SpecTxBuilder {
	fn get_next_commitment_stats(
		&self, local: bool, is_outbound_from_holder: bool, channel_value_satoshis: u64,
		value_to_holder_msat: u64, next_commitment_htlcs: &[HTLCAmountDirection],
		addl_nondust_htlc_count: usize, feerate_per_kw: u32,
		dust_exposure_limiting_feerate: Option<u32>, broadcaster_dust_limit_satoshis: u64,
		channel_type: &ChannelTypeFeatures,
	) -> Result<NextCommitmentStats, ()> {
		let excess_feerate =
			feerate_per_kw.saturating_sub(dust_exposure_limiting_feerate.unwrap_or(feerate_per_kw));
		if channel_type.supports_anchor_zero_fee_commitments() {
			debug_assert_eq!(feerate_per_kw, 0);
			debug_assert_eq!(excess_feerate, 0);
		}

		// Calculate inbound htlc count
		let inbound_htlcs_count =
			next_commitment_htlcs.iter().filter(|htlc| !htlc.outbound).count();

		// Calculate balances after htlcs
		let value_to_counterparty_msat =
			(channel_value_satoshis * 1000).checked_sub(value_to_holder_msat).ok_or(())?;
		let outbound_htlcs_value_msat: u64 = next_commitment_htlcs
			.iter()
			.filter_map(|htlc| htlc.outbound.then_some(htlc.amount_msat))
			.sum();
		let inbound_htlcs_value_msat: u64 = next_commitment_htlcs
			.iter()
			.filter_map(|htlc| (!htlc.outbound).then_some(htlc.amount_msat))
			.sum();
		let value_to_holder_after_htlcs_msat =
			value_to_holder_msat.checked_sub(outbound_htlcs_value_msat).ok_or(())?;
		let value_to_counterparty_after_htlcs_msat =
			value_to_counterparty_msat.checked_sub(inbound_htlcs_value_msat).ok_or(())?;

		// Subtract the anchors from the channel funder
		let (holder_balance_before_fee_msat, counterparty_balance_before_fee_msat) =
			subtract_addl_outputs(
				is_outbound_from_holder,
				value_to_holder_after_htlcs_msat,
				value_to_counterparty_after_htlcs_msat,
				channel_type,
			)?;

		// Increment the feerate by a buffer to calculate dust exposure
		let dust_buffer_feerate = get_dust_buffer_feerate(feerate_per_kw);

		// Calculate fees on commitment transaction
		let nondust_htlc_count = next_commitment_htlcs
			.iter()
			.filter(|htlc| {
				!htlc.is_dust(local, feerate_per_kw, broadcaster_dust_limit_satoshis, channel_type)
			})
			.count();
		let commit_tx_fee_sat = commit_tx_fee_sat(
			feerate_per_kw,
			nondust_htlc_count + addl_nondust_htlc_count,
			channel_type,
		);

		// Calculate dust exposure on commitment transaction
		let dust_exposure_msat = next_commitment_htlcs
			.iter()
			.filter_map(|htlc| {
				htlc.is_dust(
					local,
					dust_buffer_feerate,
					broadcaster_dust_limit_satoshis,
					channel_type,
				)
				.then_some(htlc.amount_msat)
			})
			.sum();

		// Add any excess fees to dust exposure on counterparty transactions
		let (dust_exposure_msat, extra_accepted_htlc_dust_exposure_msat) = if local {
			(dust_exposure_msat, dust_exposure_msat)
		} else {
			let (excess_fees_msat, extra_accepted_htlc_excess_fees_msat) =
				commit_plus_htlc_tx_fees_msat(
					local,
					&next_commitment_htlcs,
					dust_buffer_feerate,
					excess_feerate,
					broadcaster_dust_limit_satoshis,
					channel_type,
				);
			(
				dust_exposure_msat + excess_fees_msat,
				dust_exposure_msat + extra_accepted_htlc_excess_fees_msat,
			)
		};

		Ok(NextCommitmentStats {
			is_outbound_from_holder,
			inbound_htlcs_count,
			inbound_htlcs_value_msat,
			holder_balance_before_fee_msat,
			counterparty_balance_before_fee_msat,
			nondust_htlc_count: nondust_htlc_count + addl_nondust_htlc_count,
			commit_tx_fee_sat,
			dust_exposure_msat,
			extra_accepted_htlc_dust_exposure_msat,
		})
	}
	fn commit_tx_fee_sat(
		&self, feerate_per_kw: u32, nondust_htlc_count: usize, channel_type: &ChannelTypeFeatures,
	) -> u64 {
		commit_tx_fee_sat(feerate_per_kw, nondust_htlc_count, channel_type)
	}
	fn subtract_non_htlc_outputs(
		&self, is_outbound_from_holder: bool, value_to_self_after_htlcs: u64,
		value_to_remote_after_htlcs: u64, channel_type: &ChannelTypeFeatures,
	) -> (u64, u64) {
		let total_anchors_sat = if channel_type.supports_anchors_zero_fee_htlc_tx() {
			ANCHOR_OUTPUT_VALUE_SATOSHI * 2
		} else {
			0
		};

		let mut local_balance_before_fee_msat = value_to_self_after_htlcs;
		let mut remote_balance_before_fee_msat = value_to_remote_after_htlcs;

		// We MUST use saturating subs here, as the funder's balance is not guaranteed to be greater
		// than or equal to `total_anchors_sat`.
		//
		// This is because when the remote party sends an `update_fee` message, we build the new
		// commitment transaction *before* checking whether the remote party's balance is enough to
		// cover the total anchor sum.

		if is_outbound_from_holder {
			local_balance_before_fee_msat =
				local_balance_before_fee_msat.saturating_sub(total_anchors_sat * 1000);
		} else {
			remote_balance_before_fee_msat =
				remote_balance_before_fee_msat.saturating_sub(total_anchors_sat * 1000);
		}

		(local_balance_before_fee_msat, remote_balance_before_fee_msat)
	}
	fn build_anchored_commitment_transaction<L: Deref>(
		&self, local: bool, commitment_number: u64, per_commitment_point: &PublicKey,
		channel_parameters: &ChannelTransactionParameters, secp_ctx: &Secp256k1<secp256k1::All>,
		value_to_self_msat: u64, mut htlcs_in_tx: Vec<HTLCOutputInCommitment>, feerate_per_kw: u32,
		broadcaster_dust_limit_satoshis: u64, rgb: Option<RgbCommitmentInput<'_>>,
		asset: Option<AssetCommitmentInput<'_>>, logger: &L,
	) -> (CommitmentTransaction, CommitmentStats)
	where
		L::Target: Logger,
	{
		let mut local_htlc_total_msat = 0;
		let mut remote_htlc_total_msat = 0;
		let channel_type = &channel_parameters.channel_type_features;

		let is_dust = |offered: bool, amount_msat: u64| -> bool {
			let htlc_tx_fee_sat = if channel_type.supports_anchors_zero_fee_htlc_tx() {
				0
			} else {
				let htlc_tx_weight = if offered {
					htlc_timeout_tx_weight(channel_type)
				} else {
					htlc_success_tx_weight(channel_type)
				};
				// As required by the spec, round down
				feerate_per_kw as u64 * htlc_tx_weight / 1000
			};
			amount_msat / 1000 < broadcaster_dust_limit_satoshis + htlc_tx_fee_sat
		};

		// Trim dust htlcs
		htlcs_in_tx.retain(|htlc| {
			if htlc.offered == local {
				// This is an outbound htlc
				local_htlc_total_msat += htlc.amount_msat;
			} else {
				remote_htlc_total_msat += htlc.amount_msat;
			}
			if is_dust(htlc.offered, htlc.amount_msat) {
				log_trace!(
					logger,
					"   ...trimming {} HTLC with value {}sat, hash {}, due to dust limit {}",
					if htlc.offered == local { "outbound" } else { "inbound" },
					htlc.amount_msat / 1000,
					htlc.payment_hash,
					broadcaster_dust_limit_satoshis
				);
				false
			} else {
				true
			}
		});

		// # Panics
		//
		// The value going to each party MUST be 0 or positive, even if all HTLCs pending in the
		// commitment clear by failure.

		let commit_tx_fee_sat = self.commit_tx_fee_sat(
			feerate_per_kw,
			htlcs_in_tx.len(),
			&channel_parameters.channel_type_features,
		);
		let value_to_self_after_htlcs_msat =
			value_to_self_msat.checked_sub(local_htlc_total_msat).unwrap();
		let value_to_remote_after_htlcs_msat = (channel_parameters.channel_value_satoshis * 1000)
			.checked_sub(value_to_self_msat)
			.unwrap()
			.checked_sub(remote_htlc_total_msat)
			.unwrap();
		let (local_balance_before_fee_msat, remote_balance_before_fee_msat) = self
			.subtract_non_htlc_outputs(
				channel_parameters.is_outbound_from_holder,
				value_to_self_after_htlcs_msat,
				value_to_remote_after_htlcs_msat,
				&channel_parameters.channel_type_features,
			);

		// We MUST use saturating subs here, as the funder's balance is not guaranteed to be greater
		// than or equal to `commit_tx_fee_sat`.
		//
		// This is because when the remote party sends an `update_fee` message, we build the new
		// commitment transaction *before* checking whether the remote party's balance is enough to
		// cover the total fee.

		let (value_to_self, value_to_remote) = if channel_parameters.is_outbound_from_holder {
			(
				(local_balance_before_fee_msat / 1000).saturating_sub(commit_tx_fee_sat),
				remote_balance_before_fee_msat / 1000,
			)
		} else {
			(
				local_balance_before_fee_msat / 1000,
				(remote_balance_before_fee_msat / 1000).saturating_sub(commit_tx_fee_sat),
			)
		};

		let mut to_broadcaster_value_sat = if local { value_to_self } else { value_to_remote };
		let mut to_countersignatory_value_sat = if local { value_to_remote } else { value_to_self };

		if to_broadcaster_value_sat >= broadcaster_dust_limit_satoshis {
			log_trace!(
				logger,
				"   ...including {} output with value {}",
				if local { "to_local" } else { "to_remote" },
				to_broadcaster_value_sat
			);
		} else {
			to_broadcaster_value_sat = 0;
		}

		if to_countersignatory_value_sat >= broadcaster_dust_limit_satoshis {
			log_trace!(
				logger,
				"   ...including {} output with value {}",
				if local { "to_remote" } else { "to_local" },
				to_countersignatory_value_sat
			);
		} else {
			to_countersignatory_value_sat = 0;
		}

		let directed_parameters = if local {
			channel_parameters.as_holder_broadcastable()
		} else {
			channel_parameters.as_counterparty_broadcastable()
		};
		let tx = CommitmentTransaction::new_anchored(
			commitment_number,
			per_commitment_point,
			to_broadcaster_value_sat,
			to_countersignatory_value_sat,
			feerate_per_kw,
			htlcs_in_tx,
			&directed_parameters,
			rgb.as_ref().map(|input| RgbAnchorFor { input, for_counterparty: !local }).as_ref()
				.map(|anchor| anchor as &dyn RgbCommitmentAnchor),
			asset,
			secp_ctx,
		);

		(
			tx,
			CommitmentStats {
				commit_tx_fee_sat,
				local_balance_before_fee_msat,
				remote_balance_before_fee_msat,
			},
		)
	}
}

#[cfg(test)]
mod rgb_tests {
	use super::*;
	use crate::types::payment::PaymentHash;

	const TOTAL: u64 = 50_000_000_000;
	const PAYMENT: u64 = 123_456_789;
	const BASE_LOCAL: u64 = 49_310_000_000;
	const BASE_REMOTE: u64 = 690_000_000;

	fn htlc(offered: bool, rgb_amount: Option<u64>, amount_msat: u64) -> HTLCOutputInCommitment {
		HTLCOutputInCommitment {
			offered,
			amount_msat,
			cltv_expiry: 500,
			payment_hash: PaymentHash([7; 32]),
			transaction_output_index: None,
			rgb_amount,
			asset_amount: None,
		}
	}

	#[test]
	fn allocation_reads_offered_from_the_broadcasters_side() {
		let state = RgbChannelState::new(BASE_LOCAL, BASE_REMOTE);

		let ours = commitment_allocation(&state, false, &[htlc(true, Some(PAYMENT), 2_000_000)])
			.expect("allocation");
		assert_eq!(ours.to_broadcaster, BASE_LOCAL - PAYMENT);
		assert_eq!(ours.to_countersignatory, BASE_REMOTE);
		assert_eq!(ours.total(), TOTAL);

		let theirs = commitment_allocation(&state, true, &[htlc(false, Some(PAYMENT), 2_000_000)])
			.expect("allocation");
		assert_eq!(theirs.to_broadcaster, BASE_REMOTE);
		assert_eq!(theirs.to_countersignatory, BASE_LOCAL - PAYMENT);
		assert_eq!(theirs.total(), TOTAL);

		assert_eq!(ours.to_broadcaster, theirs.to_countersignatory);
		assert_eq!(ours.to_countersignatory, theirs.to_broadcaster);
	}

	#[test]
	fn allocation_follows_the_htlcs_into_output_order() {
		let state = RgbChannelState::new(1_000, 1_000);
		let a = htlc(true, Some(100), 3_000_000);
		let b = htlc(false, Some(250), 1_000_000);

		let forwards = commitment_allocation(&state, false, &[a.clone(), b.clone()]).unwrap();
		let backwards = commitment_allocation(&state, false, &[b, a]).unwrap();

		assert_eq!(forwards.to_broadcaster, 900);
		assert_eq!(forwards.to_countersignatory, 750);
		assert_eq!(forwards.htlcs, vec![100, 250]);
		assert_eq!(backwards.htlcs, vec![250, 100]);
		assert_eq!(forwards.to_broadcaster, backwards.to_broadcaster);
		assert_eq!(forwards.to_countersignatory, backwards.to_countersignatory);
		assert_eq!(forwards.total(), backwards.total());
	}

	#[test]
	fn an_htlc_without_an_rgb_amount_refuses_to_allocate() {
		let state = RgbChannelState::new(BASE_LOCAL, BASE_REMOTE);
		assert!(commitment_allocation(&state, false, &[htlc(true, None, 2_000_000)]).is_none());
	}

	struct RgbSigner {
		anchor: [u8; 32],
		asked: crate::sync::Mutex<Option<(u64, bool, usize, Vec<RgbOutputAmount>)>>,
	}

	impl ChannelSigner for RgbSigner {
		fn get_per_commitment_point(
			&self, _idx: u64, _secp_ctx: &Secp256k1<secp256k1::All>,
		) -> Result<PublicKey, ()> {
			unimplemented!()
		}
		fn release_commitment_secret(&self, _idx: u64) -> Result<[u8; 32], ()> {
			unimplemented!()
		}
		fn validate_holder_commitment(
			&self, _holder_tx: &crate::ln::chan_utils::HolderCommitmentTransaction,
			_outbound_htlc_preimages: Vec<crate::types::payment::PaymentPreimage>,
		) -> Result<(), ()> {
			unimplemented!()
		}
		fn validate_counterparty_revocation(
			&self, _idx: u64, _secret: &secp256k1::SecretKey,
		) -> Result<(), ()> {
			unimplemented!()
		}
		fn pubkeys(
			&self, _secp_ctx: &Secp256k1<secp256k1::All>,
		) -> crate::ln::chan_utils::ChannelPublicKeys {
			unimplemented!()
		}
		fn new_funding_pubkey(
			&self, _splice_parent_funding_txid: bitcoin::Txid,
			_secp_ctx: &Secp256k1<secp256k1::All>,
		) -> PublicKey {
			unimplemented!()
		}
		fn channel_keys_id(&self) -> [u8; 32] {
			[0; 32]
		}
		fn rgb_commitment_anchor(&self, request: &RgbCommitmentRequest<'_>) -> Option<[u8; 32]> {
			*self.asked.lock().unwrap() = Some((
				request.commitment_number,
				request.for_counterparty,
				request.commitment.output.len(),
				request.outputs.to_vec(),
			));
			Some(self.anchor)
		}
	}

	fn three_output_commitment() -> bitcoin::Transaction {
		let txout = |sats| bitcoin::TxOut {
			value: bitcoin::Amount::from_sat(sats),
			script_pubkey: bitcoin::ScriptBuf::new(),
		};
		bitcoin::Transaction {
			version: bitcoin::transaction::Version::TWO,
			lock_time: bitcoin::absolute::LockTime::ZERO,
			input: Vec::new(),
			output: vec![txout(2_000), txout(1_000), txout(330)],
		}
	}

	#[test]
	fn the_signer_is_asked_for_the_anchor_with_the_allocation_on_real_outputs() {
		let signer = RgbSigner { anchor: [0x5a; 32], asked: crate::sync::Mutex::new(None) };
		let input = RgbCommitmentInput {
			state: RgbChannelState::new(BASE_LOCAL, BASE_REMOTE),
			signer: &signer,
		};
		let bridge = RgbAnchorFor { input: &input, for_counterparty: true };

		let commitment = three_output_commitment();
		let mut htlcs = vec![htlc(false, Some(PAYMENT), 2_000_000)];
		htlcs[0].transaction_output_index = Some(0);
		let balances = RgbBalanceOutputs { to_broadcaster: Some(2), to_countersignatory: Some(1) };
		let anchor = bridge.anchor(42, &commitment, &balances, &htlcs);

		assert_eq!(anchor, Some([0x5a; 32]));
		let (number, for_counterparty, output_count, outputs) =
			signer.asked.lock().unwrap().clone().expect("the signer was asked");
		assert_eq!(number, 42);
		assert!(for_counterparty);
		assert_eq!(output_count, 3);
		assert_eq!(
			outputs,
			vec![
				RgbOutputAmount { vout: 2, amount: BASE_REMOTE },
				RgbOutputAmount { vout: 1, amount: BASE_LOCAL - PAYMENT },
				RgbOutputAmount { vout: 0, amount: PAYMENT },
			]
		);
		assert_eq!(outputs.iter().map(|o| o.amount).sum::<u64>(), TOTAL);
	}

	#[test]
	fn an_allocation_with_nowhere_to_put_the_asset_is_refused() {
		let state = RgbChannelState::new(BASE_LOCAL, BASE_REMOTE);
		let allocation = commitment_allocation(&state, false, &[]).unwrap();
		let gone = RgbBalanceOutputs { to_broadcaster: None, to_countersignatory: Some(0) };
		assert!(resolve_rgb_outputs(&allocation, &gone, &[]).is_none());

		let empty = RgbChannelState::new(0, BASE_REMOTE);
		let allocation = commitment_allocation(&empty, false, &[]).unwrap();
		let resolved = resolve_rgb_outputs(&allocation, &gone, &[]).expect("nothing to place");
		assert_eq!(resolved, vec![RgbOutputAmount { vout: 0, amount: BASE_REMOTE }]);
	}

	#[test]
	fn an_htlc_count_that_does_not_match_the_allocation_is_refused() {
		let state = RgbChannelState::new(BASE_LOCAL, BASE_REMOTE);
		let allocation = commitment_allocation(&state, false, &[]).unwrap();
		let mut extra = vec![htlc(true, Some(PAYMENT), 2_000_000)];
		extra[0].transaction_output_index = Some(0);
		let balances = RgbBalanceOutputs { to_broadcaster: Some(1), to_countersignatory: Some(2) };
		assert!(resolve_rgb_outputs(&allocation, &balances, &extra).is_none());
	}

	#[test]
	fn a_signer_that_does_not_do_rgb_answers_none_by_default() {
		struct Plain;
		impl ChannelSigner for Plain {
			fn get_per_commitment_point(
				&self, _idx: u64, _secp_ctx: &Secp256k1<secp256k1::All>,
			) -> Result<PublicKey, ()> {
				unimplemented!()
			}
			fn release_commitment_secret(&self, _idx: u64) -> Result<[u8; 32], ()> {
				unimplemented!()
			}
			fn validate_holder_commitment(
				&self, _holder_tx: &crate::ln::chan_utils::HolderCommitmentTransaction,
				_outbound_htlc_preimages: Vec<crate::types::payment::PaymentPreimage>,
			) -> Result<(), ()> {
				unimplemented!()
			}
			fn validate_counterparty_revocation(
				&self, _idx: u64, _secret: &secp256k1::SecretKey,
			) -> Result<(), ()> {
				unimplemented!()
			}
			fn pubkeys(
				&self, _secp_ctx: &Secp256k1<secp256k1::All>,
			) -> crate::ln::chan_utils::ChannelPublicKeys {
				unimplemented!()
			}
			fn new_funding_pubkey(
				&self, _splice_parent_funding_txid: bitcoin::Txid,
				_secp_ctx: &Secp256k1<secp256k1::All>,
			) -> PublicKey {
				unimplemented!()
			}
			fn channel_keys_id(&self) -> [u8; 32] {
				[0; 32]
			}
		}
		let input =
			RgbCommitmentInput { state: RgbChannelState::new(1, 1), signer: &Plain };
		let bridge = RgbAnchorFor { input: &input, for_counterparty: false };
		let empty = bitcoin::Transaction {
			version: bitcoin::transaction::Version::TWO,
			lock_time: bitcoin::absolute::LockTime::ZERO,
			input: Vec::new(),
			output: Vec::new(),
		};
		let balances = RgbBalanceOutputs { to_broadcaster: Some(0), to_countersignatory: Some(0) };
		assert_eq!(bridge.anchor(1, &empty, &balances, &[]), None);
	}

	#[test]
	fn the_offset_carries_a_settled_payment_with_no_htlc_left() {
		let state = RgbChannelState {
			local_amount: BASE_LOCAL,
			remote_amount: BASE_REMOTE,
			local_offset: -(PAYMENT as i64),
		};
		let ours = commitment_allocation(&state, false, &[]).unwrap();
		assert_eq!(ours.to_broadcaster, 49_186_543_211);
		assert_eq!(ours.to_countersignatory, 813_456_789);
		assert_eq!(ours.total(), TOTAL);

		let in_flight =
			commitment_allocation(&RgbChannelState::new(BASE_LOCAL, BASE_REMOTE), false,
				&[htlc(true, Some(PAYMENT), 2_000_000)]).unwrap();
		assert_eq!(ours.to_broadcaster, in_flight.to_broadcaster);
	}
}
