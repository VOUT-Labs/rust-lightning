// This file is Copyright its original authors, visible in version control
// history.
//
// This file is licensed under the Apache License, Version 2.0 <LICENSE-APACHE
// or http://www.apache.org/licenses/LICENSE-2.0> or the MIT license
// <LICENSE-MIT or http://opensource.org/licenses/MIT>, at your option.
// You may not use this file except in accordance with one or both of these
// licenses.

//! Various utilities for building scripts related to channels. These are
//! largely of interest for those implementing the traits on [`crate::sign`] by hand.

use bitcoin::amount::Amount;
use bitcoin::constants::WITNESS_SCALE_FACTOR;
use bitcoin::opcodes;
use bitcoin::script::{Builder, Script, ScriptBuf};
use bitcoin::sighash;
use bitcoin::sighash::EcdsaSighashType;
use bitcoin::transaction::Version;
use bitcoin::transaction::{OutPoint, Transaction, TxIn, TxOut};
use bitcoin::{PubkeyHash, WPubkeyHash};

use bitcoin::hash_types::Txid;
use bitcoin::hashes::hash160::Hash as Hash160;
use bitcoin::hashes::ripemd160::Hash as Ripemd160;
use bitcoin::hashes::sha256::Hash as Sha256;
use bitcoin::hashes::{Hash, HashEngine};

use crate::chain::chaininterface::{
	fee_for_weight, ConfirmationTarget, FeeEstimator, LowerBoundedFeeEstimator,
};
use crate::chain::package::WEIGHT_REVOKED_OUTPUT;
use crate::ln::msgs::{AssetChannelOpen, DecodeError};
use crate::ln::rgb::RgbBalanceOutputs;
use crate::sign::{ChannelSigner, EntropySource};
use crate::types::payment::{PaymentHash, PaymentPreimage};
use crate::util::ser::{Readable, ReadableArgs, RequiredWrapper, Writeable, Writer};
use crate::util::transaction_utils;

use bitcoin::ecdsa::Signature as BitcoinSignature;
use bitcoin::locktime::absolute::LockTime;
use bitcoin::secp256k1::{ecdsa::Signature, Message, Secp256k1};
use bitcoin::secp256k1::{PublicKey, Scalar, SecretKey};
use bitcoin::{secp256k1, Sequence, Witness};

use super::channel_keys::{
	DelayedPaymentBasepoint, DelayedPaymentKey, HtlcBasepoint, HtlcKey, RevocationBasepoint,
	RevocationKey,
};
use crate::chain;
use crate::crypto::utils::{sign, sign_with_aux_rand};
use crate::io;
use crate::ln::channel::{ANCHOR_OUTPUT_VALUE_SATOSHI, INITIAL_COMMITMENT_NUMBER};
use crate::types::features::ChannelTypeFeatures;
use core::cmp;
use core::ops::Deref;

#[allow(unused_imports)]
use crate::prelude::*;

/// Maximum pending HTLCs per direction.
pub const ASSET_CHANNEL_MAX_HTLCS: u16 = 2;

/// Maximum number of in-flight HTLCs in each direction allowed by the lightning protocol.
///
///
/// Actual maximums can be set equal to or below this value by each channel participant.
pub fn max_htlcs(channel_type: &ChannelTypeFeatures) -> u16 {
	if channel_type.supports_asset_channel() {
		ASSET_CHANNEL_MAX_HTLCS
	} else if channel_type.supports_anchor_zero_fee_commitments() {
		// TRUC restricts the size of our commitment transactions to 10K vB rather than 100K vB
		114
	} else {
		483
	}
}
/// The weight of a BIP141 witnessScript for a BOLT3's "offered HTLC output" on a commitment transaction, non-anchor and p2a anchor variant.
pub const OFFERED_HTLC_SCRIPT_WEIGHT: usize = 133;
/// The weight of a BIP141 witnessScript for a BOLT3's "offered HTLC output" on a commitment transaction, keyed anchor variant.
pub const OFFERED_HTLC_SCRIPT_WEIGHT_KEYED_ANCHORS: usize = 136;

/// The weight of a BIP141 witnessScript for a BOLT3's "received HTLC output" can vary in function of its CLTV argument value.
/// We define a range that encompasses both its non-anchors and anchors variants.
pub(crate) const MIN_ACCEPTED_HTLC_SCRIPT_WEIGHT: usize = 136;
/// The weight of a BIP141 witnessScript for a BOLT3's "received HTLC output" can vary in function of its CLTV argument value.
/// We define a range that encompasses both its non-anchors and anchors variants.
/// This is the maximum post-anchor value.
pub const MAX_ACCEPTED_HTLC_SCRIPT_WEIGHT: usize = 143;

/// The upper bound weight of an anchor input.
#[cfg(feature = "grind_signatures")]
pub const ANCHOR_INPUT_WITNESS_WEIGHT: u64 = 114;
/// The upper bound weight of an anchor input.
#[cfg(not(feature = "grind_signatures"))]
pub const ANCHOR_INPUT_WITNESS_WEIGHT: u64 = 115;

/// The weight of an empty witness; used to spend a P2A output.
pub const EMPTY_WITNESS_WEIGHT: u64 = 1;

/// The maximum value of a P2A anchor.
pub const P2A_MAX_VALUE: u64 = 240;

/// The maximum weight of a TRUC transaction, see BIP431.
pub const TRUC_MAX_WEIGHT: u64 = 10_000 * WITNESS_SCALE_FACTOR as u64;

/// The maximum weight of a TRUC transaction with an unconfirmed TRUC ancestor, see BIP431.
pub const TRUC_CHILD_MAX_WEIGHT: u64 = 1000 * WITNESS_SCALE_FACTOR as u64;

/// The upper bound weight of an HTLC timeout input from a commitment transaction with keyed anchor outputs.
pub const HTLC_TIMEOUT_INPUT_KEYED_ANCHOR_WITNESS_WEIGHT: u64 = 288;
/// The upper bound weight of an HTLC timeout input from a commitment transaction with a p2a anchor output.
/// Note the corresponding outputs no longer have the 1 CSV lock.
pub const HTLC_TIMEOUT_INPUT_P2A_ANCHOR_WITNESS_WEIGHT: u64 = 285;
/// The upper bound weight of an HTLC success input from a commitment transaction with keyed anchor outputs.
pub const HTLC_SUCCESS_INPUT_KEYED_ANCHOR_WITNESS_WEIGHT: u64 = 327;
/// The upper bound weight of an HTLC success input from a commitment transaction with a p2a anchor output.
/// Note the corresponding outputs no longer have the 1 CSV lock.
pub const HTLC_SUCCESS_INPUT_P2A_ANCHOR_WITNESS_WEIGHT: u64 = 324;

/// The size of the 2-of-2 multisig script
const MULTISIG_SCRIPT_SIZE: u64 = 1 + // OP_2
	1 + // data len
	crate::sign::COMPRESSED_PUBLIC_KEY_SIZE as u64 + // pubkey1
	1 + // data len
	crate::sign::COMPRESSED_PUBLIC_KEY_SIZE as u64 + // pubkey2
	1 + // OP_2
	1; // OP_CHECKMULTISIG

/// The weight of a funding transaction input (2-of-2 P2WSH).
///
/// Unlike in the [spec], 72 WU is used for the max signature size since 73 WU signatures are
/// non-standard.
///
/// Note: If you have the `grind_signatures` feature enabled, this will be at least 1 byte
/// shorter.
///
/// [spec]: https://github.com/lightning/bolts/blob/master/03-transactions.md#expected-weight-of-the-commitment-transaction
pub const FUNDING_TRANSACTION_WITNESS_WEIGHT: u64 = 1 + // number_of_witness_elements
	1 + // nil_len
	1 + // sig len
	crate::sign::MAX_STANDARD_SIGNATURE_SIZE as u64 + // sig1
	1 + // sig len
	crate::sign::MAX_STANDARD_SIGNATURE_SIZE as u64 + // sig2
	1 + // witness_script_length
	MULTISIG_SCRIPT_SIZE;

pub(crate) const BASE_TX_SIZE: u64 = 4 /* version */ + 1 /* input count */ + 1 /* output count */ + 4 /* locktime */;
pub(crate) const SEGWIT_MARKER_FLAG_WEIGHT: u64 = 2;
pub(crate) const EMPTY_SCRIPT_SIG_WEIGHT: u64 =
	1 /* empty script_sig */ * WITNESS_SCALE_FACTOR as u64;
pub(crate) const BASE_INPUT_SIZE: u64 = 32 /* txid */ + 4 /* vout */ + 4 /* sequence */;
pub(crate) const BASE_INPUT_WEIGHT: u64 = BASE_INPUT_SIZE * WITNESS_SCALE_FACTOR as u64;
pub(crate) const P2WSH_TXOUT_WEIGHT: u64 =
	(8 /* value */ + 1 /* var_int */ + 34/* p2wsh spk */) * WITNESS_SCALE_FACTOR as u64;

/// Gets the weight for an HTLC-Success transaction.
#[inline]
#[rustfmt::skip]
pub fn htlc_success_tx_weight(channel_type_features: &ChannelTypeFeatures) -> u64 {
	const HTLC_SUCCESS_TX_WEIGHT: u64 = 703;
	const HTLC_SUCCESS_ANCHOR_TX_WEIGHT: u64 = 706;
	let base = if channel_type_features.supports_anchors_zero_fee_htlc_tx() { HTLC_SUCCESS_ANCHOR_TX_WEIGHT } else { HTLC_SUCCESS_TX_WEIGHT };
	base + if rgb_htlc_anchor_applies(channel_type_features) { COMMITMENT_TX_RGB_OPRET_WEIGHT } else { 0 }
		+ asset_htlc_anchor_output_weight(channel_type_features)
}

/// Gets the weight of a single input-output pair in externally funded HTLC-success transactions
pub fn aggregated_htlc_success_input_output_pair_weight(
	channel_type_features: &ChannelTypeFeatures,
) -> u64 {
	let satisfaction_weight = if channel_type_features.supports_anchors_zero_fee_htlc_tx() {
		EMPTY_SCRIPT_SIG_WEIGHT + HTLC_SUCCESS_INPUT_KEYED_ANCHOR_WITNESS_WEIGHT
	} else {
		EMPTY_SCRIPT_SIG_WEIGHT + HTLC_SUCCESS_INPUT_P2A_ANCHOR_WITNESS_WEIGHT
	};
	BASE_INPUT_WEIGHT + P2WSH_TXOUT_WEIGHT + satisfaction_weight
}

/// Gets the weight for an HTLC-Timeout transaction.
#[inline]
#[rustfmt::skip]
pub fn htlc_timeout_tx_weight(channel_type_features: &ChannelTypeFeatures) -> u64 {
	const HTLC_TIMEOUT_TX_WEIGHT: u64 = 663;
	const HTLC_TIMEOUT_ANCHOR_TX_WEIGHT: u64 = 666;
	let base = if channel_type_features.supports_anchors_zero_fee_htlc_tx() { HTLC_TIMEOUT_ANCHOR_TX_WEIGHT } else { HTLC_TIMEOUT_TX_WEIGHT };
	base + if rgb_htlc_anchor_applies(channel_type_features) { COMMITMENT_TX_RGB_OPRET_WEIGHT } else { 0 }
		+ asset_htlc_anchor_output_weight(channel_type_features)
}

fn asset_htlc_anchor_output_weight(channel_type_features: &ChannelTypeFeatures) -> u64 {
	if channel_type_features.supports_asset_channel() {
		(8 + 1 + 4) * WITNESS_SCALE_FACTOR as u64
	} else {
		0
	}
}

/// Gets the weight of a single input-output pair in externally funded HTLC-timeout transactions
pub fn aggregated_htlc_timeout_input_output_pair_weight(
	channel_type_features: &ChannelTypeFeatures,
) -> u64 {
	let satisfaction_weight = if channel_type_features.supports_anchors_zero_fee_htlc_tx() {
		EMPTY_SCRIPT_SIG_WEIGHT + HTLC_TIMEOUT_INPUT_KEYED_ANCHOR_WITNESS_WEIGHT
	} else {
		EMPTY_SCRIPT_SIG_WEIGHT + HTLC_TIMEOUT_INPUT_P2A_ANCHOR_WITNESS_WEIGHT
	};
	BASE_INPUT_WEIGHT + P2WSH_TXOUT_WEIGHT + satisfaction_weight
}

/// Describes the type of HTLC claim as determined by analyzing the witness.
#[derive(PartialEq, Eq, Debug)]
pub enum HTLCClaim {
	/// Claims an offered output on a commitment transaction through the timeout path.
	OfferedTimeout,
	/// Claims an offered output on a commitment transaction through the success path.
	OfferedPreimage,
	/// Claims an accepted output on a commitment transaction through the timeout path.
	AcceptedTimeout,
	/// Claims an accepted output on a commitment transaction through the success path.
	AcceptedPreimage,
	/// Claims an offered/accepted output on a commitment transaction through the revocation path.
	Revocation,
}

impl HTLCClaim {
	/// Check if a given input witness attempts to claim a HTLC.
	#[rustfmt::skip]
	pub fn from_witness(witness: &Witness) -> Option<Self> {
		debug_assert_eq!(OFFERED_HTLC_SCRIPT_WEIGHT_KEYED_ANCHORS, MIN_ACCEPTED_HTLC_SCRIPT_WEIGHT);
		if witness.len() < 2 {
			return None;
		}
		let witness_script = witness.last().unwrap();
		let second_to_last = witness.second_to_last().unwrap();
		if witness_script.len() == OFFERED_HTLC_SCRIPT_WEIGHT {
			if witness.len() == 3 && second_to_last.len() == 33 {
				// <revocation sig> <revocationpubkey> <witness_script>
				Some(Self::Revocation)
			} else if witness.len() == 3 && second_to_last.len() == 32 {
				// <remotehtlcsig> <payment_preimage> <witness_script>
				Some(Self::OfferedPreimage)
			} else if witness.len() == 5 && second_to_last.len() == 0 {
				// 0 <remotehtlcsig> <localhtlcsig> <> <witness_script>
				Some(Self::OfferedTimeout)
			} else {
				None
			}
		} else if witness_script.len() == OFFERED_HTLC_SCRIPT_WEIGHT_KEYED_ANCHORS {
			// It's possible for the weight of `offered_htlc_script` and `accepted_htlc_script` to
			// match so we check for both here.
			if witness.len() == 3 && second_to_last.len() == 33 {
				// <revocation sig> <revocationpubkey> <witness_script>
				Some(Self::Revocation)
			} else if witness.len() == 3 && second_to_last.len() == 32 {
				// <remotehtlcsig> <payment_preimage> <witness_script>
				Some(Self::OfferedPreimage)
			} else if witness.len() == 5 && second_to_last.len() == 0 {
				// 0 <remotehtlcsig> <localhtlcsig> <> <witness_script>
				Some(Self::OfferedTimeout)
			} else if witness.len() == 3 && second_to_last.len() == 0 {
				// <remotehtlcsig> <> <witness_script>
				Some(Self::AcceptedTimeout)
			} else if witness.len() == 5 && second_to_last.len() == 32 {
				// 0 <remotehtlcsig> <localhtlcsig> <payment_preimage> <witness_script>
				Some(Self::AcceptedPreimage)
			} else {
				None
			}
		} else if witness_script.len() > MIN_ACCEPTED_HTLC_SCRIPT_WEIGHT &&
			witness_script.len() <= MAX_ACCEPTED_HTLC_SCRIPT_WEIGHT {
			// Handle remaining range of ACCEPTED_HTLC_SCRIPT_WEIGHT.
			if witness.len() == 3 && second_to_last.len() == 33 {
				// <revocation sig> <revocationpubkey> <witness_script>
				Some(Self::Revocation)
			} else if witness.len() == 3 && second_to_last.len() == 0 {
				// <remotehtlcsig> <> <witness_script>
				Some(Self::AcceptedTimeout)
			} else if witness.len() == 5 && second_to_last.len() == 32 {
				// 0 <remotehtlcsig> <localhtlcsig> <payment_preimage> <witness_script>
				Some(Self::AcceptedPreimage)
			} else {
				None
			}
		} else {
			None
		}
	}
}

#[cfg(not(any(test, feature = "_test_utils")))]
const COMMITMENT_TX_WEIGHT_PER_HTLC: u64 = 172;
#[cfg(any(test, feature = "_test_utils"))]
pub const COMMITMENT_TX_WEIGHT_PER_HTLC: u64 = 172;

/// Additional commitment weight for the RGB output.
pub const COMMITMENT_TX_RGB_OPRET_WEIGHT: u64 = 172;

/// Whether this HTLC transaction needs an RGB anchor.
pub fn rgb_htlc_anchor_applies(channel_type_features: &ChannelTypeFeatures) -> bool {
	channel_type_features.supports_rgb_channel()
		&& !channel_type_features.supports_anchors_zero_fee_htlc_tx()
		&& !channel_type_features.supports_anchor_zero_fee_commitments()
}

#[rustfmt::skip]
pub(crate) fn commitment_tx_base_weight(channel_type_features: &ChannelTypeFeatures) -> u64 {
	const COMMITMENT_TX_BASE_WEIGHT: u64 = 724;
	const COMMITMENT_TX_BASE_ANCHOR_WEIGHT: u64 = 1124;
	let base = if channel_type_features.supports_anchors_zero_fee_htlc_tx() { COMMITMENT_TX_BASE_ANCHOR_WEIGHT } else { COMMITMENT_TX_BASE_WEIGHT };
	base + if channel_type_features.supports_rgb_channel() { COMMITMENT_TX_RGB_OPRET_WEIGHT } else { 0 }
}

pub(crate) enum RgbAnchorRequest<'a> {
	Compute { anchor: Option<&'a dyn RgbCommitmentAnchor>, commitment_number: u64 },
	#[allow(unused)]
	Reproduce(Option<[u8; 32]>),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum NonHtlcOutputRole {
	ToBroadcaster,
	ToCountersignatory,
	Other,
}

/// Supplies anchors for RGB commitments and their HTLCs.
pub trait RgbCommitmentAnchor {
	/// Returns the commitment anchor.
	fn anchor(
		&self, commitment_number: u64, commitment: &Transaction, balances: &RgbBalanceOutputs,
		nondust_htlcs: &[HTLCOutputInCommitment],
	) -> Option<[u8; 32]>;

	/// Returns the HTLC transaction anchor.
	fn htlc_anchor(
		&self, commitment_number: u64, htlc_transaction: &Transaction,
		htlc: &HTLCOutputInCommitment,
	) -> Option<[u8; 32]>;
}

/// Builds the RGB OP_RETURN output.
pub fn build_rgb_opret_output(rgb_commitment: &[u8; 32]) -> TxOut {
	TxOut { script_pubkey: ScriptBuf::new_op_return(rgb_commitment), value: Amount::ZERO }
}

/// Builds the zero-value asset anchor output.
pub fn build_asset_anchor_output(anchor: &Script) -> TxOut {
	TxOut { script_pubkey: anchor.to_owned(), value: Amount::ZERO }
}

/// Inputs for an asset commitment anchor.
pub struct AssetCommitmentRequest<'a> {
	/// Descending commitment number.
	pub commitment_number: u64,
	/// Negotiated asset terms.
	pub asset_open: &'a AssetChannelOpen,
	/// Whether the commitment belongs to the peer.
	pub for_counterparty: bool,
	/// Unsigned commitment before anchoring.
	pub commitment: &'a Transaction,
	/// Balance output positions.
	pub balances: &'a RgbBalanceOutputs,
	/// Non-dust HTLCs in output order.
	pub nondust_htlcs: &'a [HTLCOutputInCommitment],
	/// Broadcaster balance in asset units.
	pub broadcaster_asset_amount: u64,
	/// Countersignatory balance in asset units.
	pub countersignatory_asset_amount: u64,
}

#[derive(Clone, Copy)]
pub(crate) struct AssetCommitmentInput<'a> {
	pub(crate) signer: &'a dyn ChannelSigner,
	pub(crate) asset_open: &'a AssetChannelOpen,
	pub(crate) broadcaster_amount: u64,
	pub(crate) countersignatory_amount: u64,
}

/// Inputs for an asset closing anchor.
pub struct AssetClosingRequest<'a> {
	/// Negotiated asset terms.
	pub asset_open: &'a AssetChannelOpen,
	/// Unsigned close before anchoring.
	pub closing: &'a Transaction,
	/// Closing balance output positions.
	pub outputs: &'a RgbClosingOutputs,
	/// Holder balance in asset units.
	pub holder_asset_amount: u64,
	/// Peer balance in asset units.
	pub counterparty_asset_amount: u64,
}

#[derive(Clone, Copy)]
pub(crate) struct AssetClosingInput<'a> {
	pub(crate) signer: &'a dyn ChannelSigner,
	pub(crate) asset_open: &'a AssetChannelOpen,
	pub(crate) holder_amount: u64,
	pub(crate) counterparty_amount: u64,
}

/// Get the fee cost of a commitment tx with a given number of HTLC outputs.
/// Note that num_htlcs should not include dust HTLCs.
#[rustfmt::skip]
pub(crate) fn commit_tx_fee_sat(feerate_per_kw: u32, num_htlcs: usize, channel_type_features: &ChannelTypeFeatures) -> u64 {
	feerate_per_kw as u64 *
		(commitment_tx_base_weight(channel_type_features) +
			num_htlcs as u64 * COMMITMENT_TX_WEIGHT_PER_HTLC)
		/ 1000
}

/// Returns the fees for success and timeout second stage HTLC transactions.
pub(crate) fn second_stage_tx_fees_sat(
	channel_type: &ChannelTypeFeatures, feerate_sat_per_1000_weight: u32,
) -> (u64, u64) {
	if channel_type.supports_anchors_zero_fee_htlc_tx()
		|| channel_type.supports_anchor_zero_fee_commitments()
	{
		(0, 0)
	} else {
		(
			feerate_sat_per_1000_weight as u64 * htlc_success_tx_weight(channel_type) / 1000,
			feerate_sat_per_1000_weight as u64 * htlc_timeout_tx_weight(channel_type) / 1000,
		)
	}
}

#[rustfmt::skip]
pub(crate) fn htlc_tx_fees_sat(feerate_per_kw: u32, num_accepted_htlcs: usize, num_offered_htlcs: usize, channel_type_features: &ChannelTypeFeatures) -> u64 {
	let (htlc_success_tx_fee_sat, htlc_timeout_tx_fee_sat) = second_stage_tx_fees_sat(
		channel_type_features, feerate_per_kw,
	);

	num_accepted_htlcs as u64 * htlc_success_tx_fee_sat + num_offered_htlcs as u64 * htlc_timeout_tx_fee_sat
}

/// Returns a fee estimate for the commitment transaction that we would ideally like to set,
/// depending on channel type.
pub(super) fn selected_commitment_sat_per_1000_weight<F: Deref>(
	fee_estimator: &LowerBoundedFeeEstimator<F>, channel_type: &ChannelTypeFeatures,
) -> u32
where
	F::Target: FeeEstimator,
{
	if channel_type.supports_anchor_zero_fee_commitments() {
		0
	} else if channel_type.supports_anchors_zero_fee_htlc_tx() {
		fee_estimator.bounded_sat_per_1000_weight(ConfirmationTarget::AnchorChannelFee)
	} else {
		fee_estimator.bounded_sat_per_1000_weight(ConfirmationTarget::NonAnchorChannelFee)
	}
}

// Various functions for key derivation and transaction creation for use within channels. Primarily
// used in Channel and ChannelMonitor.

/// Build the commitment secret from the seed and the commitment number
pub fn build_commitment_secret(commitment_seed: &[u8; 32], idx: u64) -> [u8; 32] {
	let mut res: [u8; 32] = commitment_seed.clone();
	for i in 0..48 {
		let bitpos = 47 - i;
		if idx & (1 << bitpos) == (1 << bitpos) {
			res[bitpos / 8] ^= 1 << (bitpos & 7);
			res = Sha256::hash(&res).to_byte_array();
		}
	}
	res
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
/// Output positions for a cooperative close.
pub struct RgbClosingOutputs {
	/// Anchor output index.
	pub anchor: u32,
	/// Holder output index.
	pub to_holder: Option<u32>,
	/// Peer output index.
	pub to_counterparty: Option<u32>,
}

/// Supplies a cooperative close anchor.
pub trait RgbClosingAnchor {
	/// Returns the closing anchor if available.
	fn anchor(&self, closing: &Transaction, outputs: &RgbClosingOutputs) -> Option<[u8; 32]>;
}

#[rustfmt::skip]
fn build_closing_outputs(to_holder_value_sat: Amount, to_counterparty_value_sat: Amount, to_holder_script: ScriptBuf, to_counterparty_script: ScriptBuf, anchored: bool) -> (Vec<TxOut>, RgbClosingOutputs) {
	let mut txouts: Vec<(TxOut, bool)> = Vec::new();

	if to_counterparty_value_sat > Amount::ZERO {
		txouts.push((TxOut {
			script_pubkey: to_counterparty_script,
			value: to_counterparty_value_sat
		}, false));
	}

	if to_holder_value_sat > Amount::ZERO {
		txouts.push((TxOut {
			script_pubkey: to_holder_script,
			value: to_holder_value_sat
		}, true));
	}

	transaction_utils::sort_outputs(&mut txouts, |_, _| { cmp::Ordering::Equal }); // Ordering doesnt matter if they used our pubkey...

	let offset = if anchored { 1 } else { 0 };
	let mut placed = RgbClosingOutputs { anchor: 0, to_holder: None, to_counterparty: None };
	let mut outputs: Vec<TxOut> = Vec::new();
	for (index, (out, is_holder)) in txouts.drain(..).enumerate() {
		let index = index as u32 + offset;
		if is_holder {
			placed.to_holder = Some(index);
		} else {
			placed.to_counterparty = Some(index);
		}
		outputs.push(out);
	}

	(outputs, placed)
}

fn make_closing_transaction(funding_outpoint: OutPoint, mut outputs: Vec<TxOut>, rgb_commitment: Option<[u8; 32]>) -> Transaction {
	if let Some(commitment) = rgb_commitment.as_ref() {
		outputs.insert(0, build_rgb_opret_output(commitment));
	}
	Transaction {
		version: Version::TWO,
		lock_time: LockTime::ZERO,
		input: vec![TxIn {
			previous_output: funding_outpoint,
			script_sig: ScriptBuf::new(),
			sequence: Sequence::MAX,
			witness: Witness::new(),
		}],
		output: outputs,
	}
}

#[rustfmt::skip]
/// Builds a cooperative closing transaction.
pub fn build_closing_transaction(to_holder_value_sat: Amount, to_counterparty_value_sat: Amount, to_holder_script: ScriptBuf, to_counterparty_script: ScriptBuf, funding_outpoint: OutPoint, rgb_commitment: Option<[u8; 32]>) -> Transaction {
	let (outputs, _) = build_closing_outputs(to_holder_value_sat, to_counterparty_value_sat, to_holder_script, to_counterparty_script, rgb_commitment.is_some());
	make_closing_transaction(funding_outpoint, outputs, rgb_commitment)
}

/// Implements the per-commitment secret storage scheme from
/// [BOLT 3](https://github.com/lightning/bolts/blob/dcbf8583976df087c79c3ce0b535311212e6812d/03-transactions.md#efficient-per-commitment-secret-storage).
///
/// Allows us to keep track of all of the revocation secrets of our counterparty in just 50*32 bytes
/// or so.
#[derive(Clone)]
pub struct CounterpartyCommitmentSecrets {
	old_secrets: [([u8; 32], u64); 49],
}

impl Eq for CounterpartyCommitmentSecrets {}
impl PartialEq for CounterpartyCommitmentSecrets {
	#[rustfmt::skip]
	fn eq(&self, other: &Self) -> bool {
		for (&(ref secret, ref idx), &(ref o_secret, ref o_idx)) in self.old_secrets.iter().zip(other.old_secrets.iter()) {
			if secret != o_secret || idx != o_idx {
				return false
			}
		}
		true
	}
}

impl CounterpartyCommitmentSecrets {
	/// Creates a new empty `CounterpartyCommitmentSecrets` structure.
	#[rustfmt::skip]
	pub fn new() -> Self {
		Self { old_secrets: [([0; 32], 1 << 48); 49], }
	}

	#[inline]
	#[rustfmt::skip]
	fn place_secret(idx: u64) -> u8 {
		for i in 0..48 {
			if idx & (1 << i) == (1 << i) {
				return i
			}
		}
		48
	}

	/// Returns the minimum index of all stored secrets. Note that indexes start
	/// at 1 << 48 and get decremented by one for each new secret.
	pub fn get_min_seen_secret(&self) -> u64 {
		//TODO This can be optimized?
		let mut min = 1 << 48;
		for &(_, idx) in self.old_secrets.iter() {
			if idx < min {
				min = idx;
			}
		}
		min
	}

	#[inline]
	fn derive_secret(secret: [u8; 32], bits: u8, idx: u64) -> [u8; 32] {
		let mut res: [u8; 32] = secret;
		for i in 0..bits {
			let bitpos = bits - 1 - i;
			if idx & (1 << bitpos) == (1 << bitpos) {
				res[(bitpos / 8) as usize] ^= 1 << (bitpos & 7);
				res = Sha256::hash(&res).to_byte_array();
			}
		}
		res
	}

	/// Inserts the `secret` at `idx`. Returns `Ok(())` if the secret
	/// was generated in accordance with BOLT 3 and is consistent with previous secrets.
	pub fn provide_secret(&mut self, idx: u64, secret: [u8; 32]) -> Result<(), ()> {
		let pos = Self::place_secret(idx);
		for i in 0..pos {
			let (old_secret, old_idx) = self.old_secrets[i as usize];
			if Self::derive_secret(secret, pos, old_idx) != old_secret {
				return Err(());
			}
		}
		if self.get_min_seen_secret() <= idx {
			return Ok(());
		}
		self.old_secrets[pos as usize] = (secret, idx);
		Ok(())
	}

	/// Returns the secret at `idx`.
	/// Returns `None` if `idx` is < [`CounterpartyCommitmentSecrets::get_min_seen_secret`].
	#[rustfmt::skip]
	pub fn get_secret(&self, idx: u64) -> Option<[u8; 32]> {
		for i in 0..self.old_secrets.len() {
			if (idx & (!((1 << i) - 1))) == self.old_secrets[i].1 {
				return Some(Self::derive_secret(self.old_secrets[i].0, i as u8, idx))
			}
		}
		assert!(idx < self.get_min_seen_secret());
		None
	}
}

impl Writeable for CounterpartyCommitmentSecrets {
	fn write<W: Writer>(&self, writer: &mut W) -> Result<(), io::Error> {
		for &(ref secret, ref idx) in self.old_secrets.iter() {
			writer.write_all(secret)?;
			writer.write_all(&idx.to_be_bytes())?;
		}
		write_tlv_fields!(writer, {});
		Ok(())
	}
}
impl Readable for CounterpartyCommitmentSecrets {
	fn read<R: io::Read>(reader: &mut R) -> Result<Self, DecodeError> {
		let mut old_secrets = [([0; 32], 1 << 48); 49];
		for &mut (ref mut secret, ref mut idx) in old_secrets.iter_mut() {
			*secret = Readable::read(reader)?;
			*idx = Readable::read(reader)?;
		}
		read_tlv_fields!(reader, {});
		Ok(Self { old_secrets })
	}
}

/// Derives a per-commitment-transaction private key (eg an htlc key or delayed_payment key)
/// from the base secret and the per_commitment_point.
pub fn derive_private_key<T: secp256k1::Signing>(
	secp_ctx: &Secp256k1<T>, per_commitment_point: &PublicKey, base_secret: &SecretKey,
) -> SecretKey {
	let mut sha = Sha256::engine();
	sha.input(&per_commitment_point.serialize());
	sha.input(&PublicKey::from_secret_key(&secp_ctx, &base_secret).serialize());
	let res = Sha256::from_engine(sha).to_byte_array();

	base_secret.clone().add_tweak(&Scalar::from_be_bytes(res).unwrap())
		.expect("Addition only fails if the tweak is the inverse of the key. This is not possible when the tweak contains the hash of the key.")
}

/// Derives a per-commitment-transaction revocation key from its constituent parts.
///
/// Only the cheating participant owns a valid witness to propagate a revoked
/// commitment transaction, thus per_commitment_secret always come from cheater
/// and revocation_base_secret always come from punisher, which is the broadcaster
/// of the transaction spending with this key knowledge.
#[rustfmt::skip]
pub fn derive_private_revocation_key<T: secp256k1::Signing>(secp_ctx: &Secp256k1<T>,
	per_commitment_secret: &SecretKey, countersignatory_revocation_base_secret: &SecretKey)
-> SecretKey {
	let countersignatory_revocation_base_point = PublicKey::from_secret_key(&secp_ctx, &countersignatory_revocation_base_secret);
	let per_commitment_point = PublicKey::from_secret_key(&secp_ctx, &per_commitment_secret);

	let rev_append_commit_hash_key = {
		let mut sha = Sha256::engine();
		sha.input(&countersignatory_revocation_base_point.serialize());
		sha.input(&per_commitment_point.serialize());

		Sha256::from_engine(sha).to_byte_array()
	};
	let commit_append_rev_hash_key = {
		let mut sha = Sha256::engine();
		sha.input(&per_commitment_point.serialize());
		sha.input(&countersignatory_revocation_base_point.serialize());

		Sha256::from_engine(sha).to_byte_array()
	};

	let countersignatory_contrib = countersignatory_revocation_base_secret.clone().mul_tweak(&Scalar::from_be_bytes(rev_append_commit_hash_key).unwrap())
		.expect("Multiplying a secret key by a hash is expected to never fail per secp256k1 docs");
	let broadcaster_contrib = per_commitment_secret.clone().mul_tweak(&Scalar::from_be_bytes(commit_append_rev_hash_key).unwrap())
		.expect("Multiplying a secret key by a hash is expected to never fail per secp256k1 docs");
	countersignatory_contrib.add_tweak(&Scalar::from_be_bytes(broadcaster_contrib.secret_bytes()).unwrap())
		.expect("Addition only fails if the tweak is the inverse of the key. This is not possible when the tweak commits to the key.")
}

/// The set of public keys which are used in the creation of one commitment transaction.
/// These are derived from the channel base keys and per-commitment data.
///
/// A broadcaster key is provided from potential broadcaster of the computed transaction.
/// A countersignatory key is coming from a protocol participant unable to broadcast the
/// transaction.
///
/// These keys are assumed to be good, either because the code derived them from
/// channel basepoints via the new function, or they were obtained via
/// CommitmentTransaction.trust().keys() because we trusted the source of the
/// pre-calculated keys.
#[derive(PartialEq, Eq, Clone, Debug)]
pub struct TxCreationKeys {
	/// The broadcaster's per-commitment public key which was used to derive the other keys.
	pub per_commitment_point: PublicKey,
	/// The revocation key which is used to allow the broadcaster of the commitment
	/// transaction to provide their counterparty the ability to punish them if they broadcast
	/// an old state.
	pub revocation_key: RevocationKey,
	/// Broadcaster's HTLC Key
	pub broadcaster_htlc_key: HtlcKey,
	/// Countersignatory's HTLC Key
	pub countersignatory_htlc_key: HtlcKey,
	/// Broadcaster's Payment Key (which isn't allowed to be spent from for some delay)
	pub broadcaster_delayed_payment_key: DelayedPaymentKey,
}

impl_writeable_tlv_based!(TxCreationKeys, {
	(0, per_commitment_point, required),
	(2, revocation_key, required),
	(4, broadcaster_htlc_key, required),
	(6, countersignatory_htlc_key, required),
	(8, broadcaster_delayed_payment_key, required),
});

/// One counterparty's public keys which do not change over the life of a channel.
#[derive(Clone, Debug, Hash, PartialEq, Eq)]
pub struct ChannelPublicKeys {
	/// The public key which is used to sign all commitment transactions, as it appears in the
	/// on-chain channel lock-in 2-of-2 multisig output.
	pub funding_pubkey: PublicKey,
	/// The base point which is used (with [`RevocationKey::from_basepoint`]) to derive per-commitment
	/// revocation keys. This is combined with the per-commitment-secret generated by the
	/// counterparty to create a secret which the counterparty can reveal to revoke previous
	/// states.
	pub revocation_basepoint: RevocationBasepoint,
	/// The public key on which the non-broadcaster (ie the countersignatory) receives an immediately
	/// spendable primary channel balance on the broadcaster's commitment transaction. This key is
	/// static across every commitment transaction.
	pub payment_point: PublicKey,
	/// The base point which is used (with derive_public_key) to derive a per-commitment payment
	/// public key which receives non-HTLC-encumbered funds which are only available for spending
	/// after some delay (or can be claimed via the revocation path).
	pub delayed_payment_basepoint: DelayedPaymentBasepoint,
	/// The base point which is used (with derive_public_key) to derive a per-commitment public key
	/// which is used to encumber HTLC-in-flight outputs.
	pub htlc_basepoint: HtlcBasepoint,
}

impl_writeable_tlv_based!(ChannelPublicKeys, {
	(0, funding_pubkey, required),
	(2, revocation_basepoint, required),
	(4, payment_point, required),
	(6, delayed_payment_basepoint, required),
	(8, htlc_basepoint, required),
});

impl TxCreationKeys {
	/// Create per-state keys from channel base points and the per-commitment point.
	/// Key set is asymmetric and can't be used as part of counter-signatory set of transactions.
	#[rustfmt::skip]
	pub fn derive_new<T: secp256k1::Signing + secp256k1::Verification>(secp_ctx: &Secp256k1<T>, per_commitment_point: &PublicKey, broadcaster_delayed_payment_base: &DelayedPaymentBasepoint, broadcaster_htlc_base: &HtlcBasepoint, countersignatory_revocation_base: &RevocationBasepoint, countersignatory_htlc_base: &HtlcBasepoint) -> TxCreationKeys {
		TxCreationKeys {
			per_commitment_point: per_commitment_point.clone(),
			revocation_key: RevocationKey::from_basepoint(&secp_ctx, &countersignatory_revocation_base, &per_commitment_point),
			broadcaster_htlc_key: HtlcKey::from_basepoint(&secp_ctx, &broadcaster_htlc_base, &per_commitment_point),
			countersignatory_htlc_key: HtlcKey::from_basepoint(&secp_ctx, &countersignatory_htlc_base, &per_commitment_point),
			broadcaster_delayed_payment_key: DelayedPaymentKey::from_basepoint(&secp_ctx, &broadcaster_delayed_payment_base, &per_commitment_point),
		}
	}

	/// Generate per-state keys from channel static keys.
	/// Key set is asymmetric and can't be used as part of counter-signatory set of transactions.
	pub fn from_channel_static_keys<T: secp256k1::Signing + secp256k1::Verification>(
		per_commitment_point: &PublicKey, broadcaster_keys: &ChannelPublicKeys,
		countersignatory_keys: &ChannelPublicKeys, secp_ctx: &Secp256k1<T>,
	) -> TxCreationKeys {
		TxCreationKeys::derive_new(
			&secp_ctx,
			&per_commitment_point,
			&broadcaster_keys.delayed_payment_basepoint,
			&broadcaster_keys.htlc_basepoint,
			&countersignatory_keys.revocation_basepoint,
			&countersignatory_keys.htlc_basepoint,
		)
	}
}

/// The maximum length of a script returned by get_revokeable_redeemscript.
// Calculated as 6 bytes of opcodes, 1 byte push plus 3 bytes for contest_delay, and two public
// keys of 33 bytes (+ 1 push). Generally, pushes are only 2 bytes (for values below 0x7fff, i.e.
// around 7 months), however, a 7 month contest delay shouldn't result in being unable to reclaim
// on-chain funds.
pub const REVOKEABLE_REDEEMSCRIPT_MAX_LENGTH: usize = 6 + 4 + 34 * 2;

/// A script either spendable by the revocation
/// key or the broadcaster_delayed_payment_key and satisfying the relative-locktime OP_CSV constrain.
/// Encumbering a `to_holder` output on a commitment transaction or 2nd-stage HTLC transactions.
#[rustfmt::skip]
pub fn get_revokeable_redeemscript(revocation_key: &RevocationKey, contest_delay: u16, broadcaster_delayed_payment_key: &DelayedPaymentKey) -> ScriptBuf {
	let res = Builder::new().push_opcode(opcodes::all::OP_IF)
	              .push_slice(&revocation_key.to_public_key().serialize())
	              .push_opcode(opcodes::all::OP_ELSE)
	              .push_int(contest_delay as i64)
	              .push_opcode(opcodes::all::OP_CSV)
	              .push_opcode(opcodes::all::OP_DROP)
	              .push_slice(&broadcaster_delayed_payment_key.to_public_key().serialize())
	              .push_opcode(opcodes::all::OP_ENDIF)
	              .push_opcode(opcodes::all::OP_CHECKSIG)
	              .into_script();
	debug_assert!(res.len() <= REVOKEABLE_REDEEMSCRIPT_MAX_LENGTH);
	res
}

/// Returns the script for the countersigner's (i.e. non-broadcaster's) output on a commitment
/// transaction based on the channel type.
pub fn get_countersigner_payment_script(
	channel_type_features: &ChannelTypeFeatures, payment_key: &PublicKey,
) -> ScriptBuf {
	if channel_type_features.supports_anchors_zero_fee_htlc_tx() {
		get_to_countersigner_keyed_anchor_redeemscript(payment_key).to_p2wsh()
	} else {
		ScriptBuf::new_p2wpkh(&WPubkeyHash::hash(&payment_key.serialize()))
	}
}

/// Information about an HTLC as it appears in a commitment transaction
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HTLCOutputInCommitment {
	/// Whether the HTLC was "offered" (ie outbound in relation to this commitment transaction).
	/// Note that this is not the same as whether it is ountbound *from us*. To determine that you
	/// need to compare this value to whether the commitment transaction in question is that of
	/// the counterparty or our own.
	pub offered: bool,
	/// The value, in msat, of the HTLC. The value as it appears in the commitment transaction is
	/// this divided by 1000.
	pub amount_msat: u64,
	/// The CLTV lock-time at which this HTLC expires.
	pub cltv_expiry: u32,
	/// RGB units carried by the HTLC.
	pub rgb_amount: Option<u64>,
	/// Asset units carried by the HTLC.
	pub asset_amount: Option<u64>,
	/// The hash of the preimage which unlocks this HTLC.
	pub payment_hash: PaymentHash,
	/// The position within the commitment transactions' outputs. This may be None if the value is
	/// below the dust limit (in which case no output appears in the commitment transaction and the
	/// value is spent to additional transaction fees).
	pub transaction_output_index: Option<u32>,
}

impl HTLCOutputInCommitment {
	/// Converts HTLC's value with millisatoshi precision into [bitcoin::Amount] with satoshi precision.
	/// Typically this conversion is needed when transitioning from LN into base-layer Bitcoin,
	/// e. g. in commitment transactions.
	pub const fn to_bitcoin_amount(&self) -> Amount {
		Amount::from_sat(self.amount_msat / 1000)
	}

	/// This method intentionally does not compare the transaction output indices, as it serves to
	/// match HTLCs that do not have their output index populated with those that do.
	pub(crate) fn is_data_equal(&self, other: &HTLCOutputInCommitment) -> bool {
		self.offered == other.offered
			&& self.amount_msat == other.amount_msat
			&& self.cltv_expiry == other.cltv_expiry
			&& self.payment_hash == other.payment_hash
			&& self.asset_amount == other.asset_amount
	}
}

impl_writeable_tlv_based!(HTLCOutputInCommitment, {
	(0, offered, required),
	(2, amount_msat, required),
	(4, cltv_expiry, required),
	(6, payment_hash, required),
	(8, transaction_output_index, option),
	(827167, rgb_amount, option),
	(827175, asset_amount, option),
});

#[inline]
#[rustfmt::skip]
pub(crate) fn get_htlc_redeemscript_with_explicit_keys(htlc: &HTLCOutputInCommitment, channel_type_features: &ChannelTypeFeatures, broadcaster_htlc_key: &HtlcKey, countersignatory_htlc_key: &HtlcKey, revocation_key: &RevocationKey) -> ScriptBuf {
	let payment_hash160 = Ripemd160::hash(&htlc.payment_hash.0[..]).to_byte_array();
	if htlc.offered {
		let mut bldr = Builder::new().push_opcode(opcodes::all::OP_DUP)
		              .push_opcode(opcodes::all::OP_HASH160)
		              .push_slice(PubkeyHash::hash(&revocation_key.to_public_key().serialize()))
		              .push_opcode(opcodes::all::OP_EQUAL)
		              .push_opcode(opcodes::all::OP_IF)
		              .push_opcode(opcodes::all::OP_CHECKSIG)
		              .push_opcode(opcodes::all::OP_ELSE)
		              .push_slice(&countersignatory_htlc_key.to_public_key().serialize())
		              .push_opcode(opcodes::all::OP_SWAP)
		              .push_opcode(opcodes::all::OP_SIZE)
		              .push_int(32)
		              .push_opcode(opcodes::all::OP_EQUAL)
		              .push_opcode(opcodes::all::OP_NOTIF)
		              .push_opcode(opcodes::all::OP_DROP)
		              .push_int(2)
		              .push_opcode(opcodes::all::OP_SWAP)
		              .push_slice(&broadcaster_htlc_key.to_public_key().serialize())
		              .push_int(2)
		              .push_opcode(opcodes::all::OP_CHECKMULTISIG)
		              .push_opcode(opcodes::all::OP_ELSE)
		              .push_opcode(opcodes::all::OP_HASH160)
		              .push_slice(&payment_hash160)
		              .push_opcode(opcodes::all::OP_EQUALVERIFY)
		              .push_opcode(opcodes::all::OP_CHECKSIG)
		              .push_opcode(opcodes::all::OP_ENDIF);
		if channel_type_features.supports_anchors_zero_fee_htlc_tx() {
			bldr = bldr.push_opcode(opcodes::all::OP_PUSHNUM_1)
				.push_opcode(opcodes::all::OP_CSV)
				.push_opcode(opcodes::all::OP_DROP);
		}
		bldr.push_opcode(opcodes::all::OP_ENDIF)
			.into_script()
	} else {
			let mut bldr = Builder::new().push_opcode(opcodes::all::OP_DUP)
		              .push_opcode(opcodes::all::OP_HASH160)
		              .push_slice(&PubkeyHash::hash(&revocation_key.to_public_key().serialize()))
		              .push_opcode(opcodes::all::OP_EQUAL)
		              .push_opcode(opcodes::all::OP_IF)
		              .push_opcode(opcodes::all::OP_CHECKSIG)
		              .push_opcode(opcodes::all::OP_ELSE)
		              .push_slice(&countersignatory_htlc_key.to_public_key().serialize())
		              .push_opcode(opcodes::all::OP_SWAP)
		              .push_opcode(opcodes::all::OP_SIZE)
		              .push_int(32)
		              .push_opcode(opcodes::all::OP_EQUAL)
		              .push_opcode(opcodes::all::OP_IF)
		              .push_opcode(opcodes::all::OP_HASH160)
		              .push_slice(&payment_hash160)
		              .push_opcode(opcodes::all::OP_EQUALVERIFY)
		              .push_int(2)
		              .push_opcode(opcodes::all::OP_SWAP)
		              .push_slice(&broadcaster_htlc_key.to_public_key().serialize())
		              .push_int(2)
		              .push_opcode(opcodes::all::OP_CHECKMULTISIG)
		              .push_opcode(opcodes::all::OP_ELSE)
		              .push_opcode(opcodes::all::OP_DROP)
		              .push_int(htlc.cltv_expiry as i64)
		              .push_opcode(opcodes::all::OP_CLTV)
		              .push_opcode(opcodes::all::OP_DROP)
		              .push_opcode(opcodes::all::OP_CHECKSIG)
		              .push_opcode(opcodes::all::OP_ENDIF);
		if channel_type_features.supports_anchors_zero_fee_htlc_tx() {
			bldr = bldr.push_opcode(opcodes::all::OP_PUSHNUM_1)
				.push_opcode(opcodes::all::OP_CSV)
				.push_opcode(opcodes::all::OP_DROP);
		}
		bldr.push_opcode(opcodes::all::OP_ENDIF)
			.into_script()
	}
}

/// Gets the witness redeemscript for an HTLC output in a commitment transaction. Note that htlc
/// does not need to have its previous_output_index filled.
#[inline]
#[rustfmt::skip]
pub fn get_htlc_redeemscript(htlc: &HTLCOutputInCommitment, channel_type_features: &ChannelTypeFeatures, keys: &TxCreationKeys) -> ScriptBuf {
	get_htlc_redeemscript_with_explicit_keys(htlc, channel_type_features, &keys.broadcaster_htlc_key, &keys.countersignatory_htlc_key, &keys.revocation_key)
}

/// Gets the redeemscript for a funding output from the two funding public keys.
/// Note that the order of funding public keys does not matter.
pub fn make_funding_redeemscript(
	broadcaster: &PublicKey, countersignatory: &PublicKey,
) -> ScriptBuf {
	let broadcaster_funding_key = broadcaster.serialize();
	let countersignatory_funding_key = countersignatory.serialize();

	make_funding_redeemscript_from_slices(&broadcaster_funding_key, &countersignatory_funding_key)
}

#[rustfmt::skip]
pub(crate) fn make_funding_redeemscript_from_slices(broadcaster_funding_key: &[u8; 33], countersignatory_funding_key: &[u8; 33]) -> ScriptBuf {
	let builder = Builder::new().push_opcode(opcodes::all::OP_PUSHNUM_2);
	if broadcaster_funding_key[..] < countersignatory_funding_key[..] {
		builder.push_slice(broadcaster_funding_key)
			.push_slice(countersignatory_funding_key)
	} else {
		builder.push_slice(countersignatory_funding_key)
			.push_slice(broadcaster_funding_key)
	}.push_opcode(opcodes::all::OP_PUSHNUM_2).push_opcode(opcodes::all::OP_CHECKMULTISIG).into_script()
}

/// Builds an unsigned HTLC-Success or HTLC-Timeout transaction from the given channel and HTLC
/// parameters. This is used by [`TrustedCommitmentTransaction::get_htlc_sigs`] to fetch the
/// transaction which needs signing, and can be used to construct an HTLC transaction which is
/// broadcastable given a counterparty HTLC signature.
///
/// Panics if htlc.transaction_output_index.is_none() (as such HTLCs do not appear in the
/// commitment transaction).
pub fn build_htlc_transaction(
	commitment_txid: &Txid, feerate_per_kw: u32, contest_delay: u16, htlc: &HTLCOutputInCommitment,
	channel_type_features: &ChannelTypeFeatures,
	broadcaster_delayed_payment_key: &DelayedPaymentKey, revocation_key: &RevocationKey,
	rgb_anchor: Option<&[u8; 32]>,
) -> Transaction {
	debug_assert_eq!(
		rgb_anchor.is_some(),
		rgb_htlc_anchor_applies(channel_type_features),
		"an HTLC transaction carries an anchor exactly where one would be signed and broadcast"
	);
	let mut transaction = build_bare_htlc_transaction(
		commitment_txid,
		feerate_per_kw,
		contest_delay,
		htlc,
		channel_type_features,
		broadcaster_delayed_payment_key,
		revocation_key,
	);
	if let Some(anchor) = rgb_anchor {
		transaction.output.push(build_rgb_opret_output(anchor));
	}
	transaction
}

pub(crate) fn build_bare_htlc_transaction(
	commitment_txid: &Txid, feerate_per_kw: u32, contest_delay: u16, htlc: &HTLCOutputInCommitment,
	channel_type_features: &ChannelTypeFeatures,
	broadcaster_delayed_payment_key: &DelayedPaymentKey, revocation_key: &RevocationKey,
) -> Transaction {
	let txins = vec![build_htlc_input(commitment_txid, htlc, channel_type_features)];

	let mut txouts: Vec<TxOut> = vec![build_htlc_output(
		feerate_per_kw,
		contest_delay,
		htlc,
		channel_type_features,
		broadcaster_delayed_payment_key,
		revocation_key,
	)];
	if channel_type_features.supports_asset_channel() {
		txouts.push(asset_htlc_anchor_output());
	}

	let version = if channel_type_features.supports_anchor_zero_fee_commitments() {
		Version::non_standard(3)
	} else {
		Version::TWO
	};

	let transaction = Transaction {
		version,
		lock_time: LockTime::from_consensus(if htlc.offered { htlc.cltv_expiry } else { 0 }),
		input: txins,
		output: txouts,
	};
	debug_assert!(
		!channel_type_features.supports_asset_channel()
			|| is_asset_htlc_transaction(&transaction, htlc.to_bitcoin_amount()),
		"an asset channel's HTLC transaction is v3, pays no fee and ends in its P2A"
	);
	transaction
}

fn asset_htlc_anchor_output() -> TxOut {
	TxOut { script_pubkey: shared_anchor_script_pubkey(), value: Amount::ZERO }
}

pub(crate) fn is_asset_htlc_transaction(htlc_tx: &Transaction, htlc_amount: Amount) -> bool {
	htlc_tx.version == Version::non_standard(3)
		&& htlc_tx.input.len() == 1
		&& htlc_tx.output.len() == 2
		&& htlc_tx.output[0].value == htlc_amount
		&& htlc_tx.output[1] == asset_htlc_anchor_output()
}

/// Returns the sighash type for the peer's HTLC signature.
pub fn htlc_tx_sighash_type(channel_type_features: &ChannelTypeFeatures) -> EcdsaSighashType {
	if channel_type_features.supports_asset_channel() {
		EcdsaSighashType::All
	} else if channel_type_features.supports_anchors_zero_fee_htlc_tx()
		|| channel_type_features.supports_anchor_zero_fee_commitments()
	{
		EcdsaSighashType::SinglePlusAnyoneCanPay
	} else {
		EcdsaSighashType::All
	}
}

#[rustfmt::skip]
pub(crate) fn build_htlc_input(commitment_txid: &Txid, htlc: &HTLCOutputInCommitment, channel_type_features: &ChannelTypeFeatures) -> TxIn {
	TxIn {
		previous_output: OutPoint {
			txid: commitment_txid.clone(),
			vout: htlc.transaction_output_index.expect("Can't build an HTLC transaction for a dust output"),
		},
		script_sig: ScriptBuf::new(),
		sequence: Sequence(if channel_type_features.supports_anchors_zero_fee_htlc_tx() { 1 } else { 0 }),
		witness: Witness::new(),
	}
}

#[rustfmt::skip]
pub(crate) fn build_htlc_output(
	feerate_per_kw: u32, contest_delay: u16, htlc: &HTLCOutputInCommitment, channel_type_features: &ChannelTypeFeatures, broadcaster_delayed_payment_key: &DelayedPaymentKey, revocation_key: &RevocationKey
) -> TxOut {
	let (htlc_success_tx_fee_sat, htlc_timeout_tx_fee_sat) = second_stage_tx_fees_sat(
		channel_type_features, feerate_per_kw,
	);

	let output_value = {
		let total_fee = if htlc.offered {
			htlc_timeout_tx_fee_sat
		} else {
			htlc_success_tx_fee_sat
		};
		htlc.to_bitcoin_amount() - Amount::from_sat(total_fee)
	};

	TxOut {
		script_pubkey: get_revokeable_redeemscript(revocation_key, contest_delay, broadcaster_delayed_payment_key).to_p2wsh(),
		value: output_value,
	}
}

/// Returns the witness required to satisfy and spend a HTLC input.
pub fn build_htlc_input_witness(
	local_sig: &Signature, remote_sig: &Signature, preimage: &Option<PaymentPreimage>,
	redeem_script: &Script, channel_type_features: &ChannelTypeFeatures,
) -> Witness {
	let remote_sighash_type = htlc_tx_sighash_type(channel_type_features);

	let mut witness = Witness::new();
	// First push the multisig dummy, note that due to BIP147 (NULLDUMMY) it must be a zero-length element.
	witness.push(vec![]);
	witness.push_ecdsa_signature(&BitcoinSignature {
		signature: *remote_sig,
		sighash_type: remote_sighash_type,
	});
	witness.push_ecdsa_signature(&BitcoinSignature::sighash_all(*local_sig));
	if let Some(preimage) = preimage {
		witness.push(preimage.0.to_vec());
	} else {
		// Due to BIP146 (MINIMALIF) this must be a zero-length element to relay.
		witness.push(vec![]);
	}
	witness.push(redeem_script.to_bytes());
	witness
}

/// Pre-anchors channel type features did not use to get serialized in the following six structs:
/// — [`ChannelTransactionParameters`]
/// — [`CommitmentTransaction`]
/// — [`CounterpartyOfferedHTLCOutput`]
/// — [`CounterpartyReceivedHTLCOutput`]
/// — [`HolderHTLCOutput`]
/// — [`HolderFundingOutput`]
///
/// To ensure a forwards-compatible serialization, we use odd TLV fields. However, if new features
/// are used that could break security, where old signers should be prevented from handling the
/// serialized data, an optional even-field TLV will be used as a stand-in to break compatibility.
///
/// This method determines whether or not that option needs to be set based on the chanenl type
/// features, and returns it.
///
/// [`CounterpartyOfferedHTLCOutput`]: crate::chain::package::CounterpartyOfferedHTLCOutput
/// [`CounterpartyReceivedHTLCOutput`]: crate::chain::package::CounterpartyReceivedHTLCOutput
/// [`HolderHTLCOutput`]: crate::chain::package::HolderHTLCOutput
/// [`HolderFundingOutput`]: crate::chain::package::HolderFundingOutput
pub(crate) fn legacy_deserialization_prevention_marker_for_channel_type_features(
	features: &ChannelTypeFeatures,
) -> Option<()> {
	let mut legacy_version_bit_set = ChannelTypeFeatures::only_static_remote_key();
	legacy_version_bit_set.set_scid_privacy_required();
	legacy_version_bit_set.set_zero_conf_required();

	debug_assert!(!legacy_version_bit_set.supports_any_optional_bits());
	debug_assert!(!features.supports_any_optional_bits());
	if features.requires_unknown_bits_from(&legacy_version_bit_set) {
		Some(())
	} else {
		None
	}
}

/// Gets the witnessScript for the to_remote output when anchors are enabled.
#[inline]
pub fn get_to_countersigner_keyed_anchor_redeemscript(payment_point: &PublicKey) -> ScriptBuf {
	Builder::new()
		.push_slice(payment_point.serialize())
		.push_opcode(opcodes::all::OP_CHECKSIGVERIFY)
		.push_int(1)
		.push_opcode(opcodes::all::OP_CSV)
		.into_script()
}

/// Gets the script_pubkey for a shared anchor
pub fn shared_anchor_script_pubkey() -> ScriptBuf {
	Builder::new().push_int(1).push_slice(&[0x4e, 0x73]).into_script()
}

/// Gets the witnessScript for a keyed anchor (non-zero-fee-commitments) output from the funding
/// public key.
///
/// The witness in the spending input must be:
/// <BIP 143 funding_signature>
/// After 16 blocks of confirmation, an alternative satisfying witness could be:
/// <>
/// (empty vector required to satisfy compliance with MINIMALIF-standard rule)
#[rustfmt::skip]
pub fn get_keyed_anchor_redeemscript(funding_pubkey: &PublicKey) -> ScriptBuf {
	Builder::new().push_slice(funding_pubkey.serialize())
		.push_opcode(opcodes::all::OP_CHECKSIG)
		.push_opcode(opcodes::all::OP_IFDUP)
		.push_opcode(opcodes::all::OP_NOTIF)
		.push_int(16)
		.push_opcode(opcodes::all::OP_CSV)
		.push_opcode(opcodes::all::OP_ENDIF)
		.into_script()
}

/// Returns the witness required to satisfy and spend a keyed anchor (non-zero-fee-commitments)
/// input.
pub fn build_keyed_anchor_input_witness(
	funding_key: &PublicKey, funding_sig: &Signature,
) -> Witness {
	let anchor_redeem_script = get_keyed_anchor_redeemscript(funding_key);
	let mut ret = Witness::new();
	ret.push_ecdsa_signature(&BitcoinSignature::sighash_all(*funding_sig));
	ret.push(anchor_redeem_script.as_bytes());
	ret
}

/// Per-channel data used to build transactions in conjunction with the per-commitment data (CommitmentTransaction).
/// The fields are organized by holder/counterparty.
///
/// Normally, this is converted to the broadcaster/countersignatory-organized DirectedChannelTransactionParameters
/// before use, via the as_holder_broadcastable and as_counterparty_broadcastable functions.
#[derive(Clone, Debug, Hash, PartialEq, Eq)]
pub struct ChannelTransactionParameters {
	/// Holder public keys
	pub holder_pubkeys: ChannelPublicKeys,
	/// The contest delay selected by the holder, which applies to counterparty-broadcast transactions
	pub holder_selected_contest_delay: u16,
	/// Whether the holder is the initiator of this channel.
	/// This is an input to the commitment number obscure factor computation.
	pub is_outbound_from_holder: bool,
	/// The late-bound counterparty channel transaction parameters.
	/// These parameters are populated at the point in the protocol where the counterparty provides them.
	pub counterparty_parameters: Option<CounterpartyChannelTransactionParameters>,
	/// The late-bound funding outpoint
	pub funding_outpoint: Option<chain::transaction::OutPoint>,
	/// The parent funding txid for a channel that has been spliced.
	///
	/// If a channel was funded with transaction A, and later spliced with transaction B, this field
	/// tracks the txid of transaction A.
	///
	/// See [`compute_funding_key_tweak`] and [`ChannelSigner::new_funding_pubkey`] for more context
	/// on how this may be used.
	///
	/// [`compute_funding_key_tweak`]: crate::sign::compute_funding_key_tweak
	/// [`ChannelSigner::new_funding_pubkey`]: crate::sign::ChannelSigner::new_funding_pubkey
	pub splice_parent_funding_txid: Option<Txid>,
	/// This channel's type, as negotiated during channel open. For old objects where this field
	/// wasn't serialized, it will default to static_remote_key at deserialization.
	pub channel_type_features: ChannelTypeFeatures,
	/// The value locked in the channel, denominated in satoshis.
	pub channel_value_satoshis: u64,
}

/// Late-bound per-channel counterparty data used to build transactions.
#[derive(Clone, Debug, Hash, PartialEq, Eq)]
pub struct CounterpartyChannelTransactionParameters {
	/// Counter-party public keys
	pub pubkeys: ChannelPublicKeys,
	/// The contest delay selected by the counterparty, which applies to holder-broadcast transactions
	pub selected_contest_delay: u16,
}

impl ChannelTransactionParameters {
	/// Whether the late bound parameters are populated.
	pub fn is_populated(&self) -> bool {
		self.counterparty_parameters.is_some() && self.funding_outpoint.is_some()
	}

	/// Convert the holder/counterparty parameters to broadcaster/countersignatory-organized parameters,
	/// given that the holder is the broadcaster.
	///
	/// self.is_populated() must be true before calling this function.
	#[rustfmt::skip]
	pub fn as_holder_broadcastable(&self) -> DirectedChannelTransactionParameters<'_> {
		assert!(self.is_populated(), "self.late_parameters must be set before using as_holder_broadcastable");
		DirectedChannelTransactionParameters {
			inner: self,
			holder_is_broadcaster: true
		}
	}

	/// Convert the holder/counterparty parameters to broadcaster/countersignatory-organized parameters,
	/// given that the counterparty is the broadcaster.
	///
	/// self.is_populated() must be true before calling this function.
	#[rustfmt::skip]
	pub fn as_counterparty_broadcastable(&self) -> DirectedChannelTransactionParameters<'_> {
		assert!(self.is_populated(), "self.late_parameters must be set before using as_counterparty_broadcastable");
		DirectedChannelTransactionParameters {
			inner: self,
			holder_is_broadcaster: false
		}
	}

	pub(crate) fn make_funding_redeemscript(&self) -> ScriptBuf {
		self.make_funding_redeemscript_opt().unwrap()
	}

	pub(crate) fn make_funding_redeemscript_opt(&self) -> Option<ScriptBuf> {
		self.counterparty_parameters.as_ref().map(|p| {
			make_funding_redeemscript(
				&self.holder_pubkeys.funding_pubkey,
				&p.pubkeys.funding_pubkey,
			)
		})
	}

	/// Returns the counterparty's pubkeys.
	pub fn counterparty_pubkeys(&self) -> Option<&ChannelPublicKeys> {
		self.counterparty_parameters.as_ref().map(|params| &params.pubkeys)
	}

	#[cfg(test)]
	#[rustfmt::skip]
	pub fn test_dummy(channel_value_satoshis: u64) -> Self {
		let dummy_keys = ChannelPublicKeys {
			funding_pubkey: PublicKey::from_slice(&[2; 33]).unwrap(),
			revocation_basepoint: PublicKey::from_slice(&[2; 33]).unwrap().into(),
			payment_point: PublicKey::from_slice(&[2; 33]).unwrap(),
			delayed_payment_basepoint: PublicKey::from_slice(&[2; 33]).unwrap().into(),
			htlc_basepoint: PublicKey::from_slice(&[2; 33]).unwrap().into(),
		};
		Self {
			holder_pubkeys: dummy_keys.clone(),
			holder_selected_contest_delay: 42,
			is_outbound_from_holder: true,
			counterparty_parameters: Some(CounterpartyChannelTransactionParameters {
				pubkeys: dummy_keys,
				selected_contest_delay: 42,
			}),
			funding_outpoint: Some(chain::transaction::OutPoint {
				txid: Txid::from_byte_array([42; 32]), index: 0
			}),
			splice_parent_funding_txid: None,
			channel_type_features: ChannelTypeFeatures::empty(),
			channel_value_satoshis,
		}
	}
}

impl_writeable_tlv_based!(CounterpartyChannelTransactionParameters, {
	(0, pubkeys, required),
	(2, selected_contest_delay, required),
});

impl Writeable for ChannelTransactionParameters {
	#[rustfmt::skip]
	fn write<W: Writer>(&self, writer: &mut W) -> Result<(), io::Error> {
		let legacy_deserialization_prevention_marker = legacy_deserialization_prevention_marker_for_channel_type_features(&self.channel_type_features);
		write_tlv_fields!(writer, {
			(0, self.holder_pubkeys, required),
			(2, self.holder_selected_contest_delay, required),
			(4, self.is_outbound_from_holder, required),
			(6, self.counterparty_parameters, option),
			(8, self.funding_outpoint, option),
			(10, legacy_deserialization_prevention_marker, option),
			(11, self.channel_type_features, required),
			(12, self.splice_parent_funding_txid, option),
			(13, self.channel_value_satoshis, required),
		});
		Ok(())
	}
}

impl ReadableArgs<Option<u64>> for ChannelTransactionParameters {
	#[rustfmt::skip]
	fn read<R: io::Read>(reader: &mut R, read_args: Option<u64>) -> Result<Self, DecodeError> {
		let mut holder_pubkeys = RequiredWrapper(None);
		let mut holder_selected_contest_delay = RequiredWrapper(None);
		let mut is_outbound_from_holder = RequiredWrapper(None);
		let mut counterparty_parameters = None;
		let mut funding_outpoint = None;
		let mut splice_parent_funding_txid = None;
		let mut _legacy_deserialization_prevention_marker: Option<()> = None;
		let mut channel_type_features = None;
		let mut channel_value_satoshis = None;

		read_tlv_fields!(reader, {
			(0, holder_pubkeys, required),
			(2, holder_selected_contest_delay, required),
			(4, is_outbound_from_holder, required),
			(6, counterparty_parameters, option),
			(8, funding_outpoint, option),
			(10, _legacy_deserialization_prevention_marker, option),
			(11, channel_type_features, option),
			(12, splice_parent_funding_txid, option),
			(13, channel_value_satoshis, option),
		});

		let channel_value_satoshis = match read_args {
			None => channel_value_satoshis.ok_or(DecodeError::InvalidValue)?,
			Some(expected_value) => {
				let channel_value_satoshis = channel_value_satoshis.unwrap_or(expected_value);
				if channel_value_satoshis == expected_value {
					channel_value_satoshis
				} else {
					return Err(DecodeError::InvalidValue);
				}
			},
		};

		let mut additional_features = ChannelTypeFeatures::empty();
		additional_features.set_anchors_nonzero_fee_htlc_tx_required();
		chain::package::verify_channel_type_features(&channel_type_features, Some(&additional_features))?;

		Ok(Self {
			holder_pubkeys: holder_pubkeys.0.unwrap(),
			holder_selected_contest_delay: holder_selected_contest_delay.0.unwrap(),
			is_outbound_from_holder: is_outbound_from_holder.0.unwrap(),
			counterparty_parameters,
			funding_outpoint,
			splice_parent_funding_txid,
			channel_type_features: channel_type_features.unwrap_or(ChannelTypeFeatures::only_static_remote_key()),
			channel_value_satoshis,
		})
	}
}

/// Static channel fields used to build transactions given per-commitment fields, organized by
/// broadcaster/countersignatory.
///
/// This is derived from the holder/counterparty-organized ChannelTransactionParameters via the
/// as_holder_broadcastable and as_counterparty_broadcastable functions.
pub struct DirectedChannelTransactionParameters<'a> {
	/// The holder's channel static parameters
	inner: &'a ChannelTransactionParameters,
	/// Whether the holder is the broadcaster
	holder_is_broadcaster: bool,
}

impl<'a> DirectedChannelTransactionParameters<'a> {
	/// Get the channel pubkeys for the broadcaster
	pub fn broadcaster_pubkeys(&self) -> &'a ChannelPublicKeys {
		if self.holder_is_broadcaster {
			&self.inner.holder_pubkeys
		} else {
			&self.inner.counterparty_parameters.as_ref().unwrap().pubkeys
		}
	}

	/// Get the channel pubkeys for the countersignatory
	pub fn countersignatory_pubkeys(&self) -> &'a ChannelPublicKeys {
		if self.holder_is_broadcaster {
			&self.inner.counterparty_parameters.as_ref().unwrap().pubkeys
		} else {
			&self.inner.holder_pubkeys
		}
	}

	/// Get the contest delay applicable to the transactions.
	/// Note that the contest delay was selected by the countersignatory.
	#[rustfmt::skip]
	pub fn contest_delay(&self) -> u16 {
		let counterparty_parameters = self.inner.counterparty_parameters.as_ref().unwrap();
		if self.holder_is_broadcaster { counterparty_parameters.selected_contest_delay } else { self.inner.holder_selected_contest_delay }
	}

	/// Whether the channel is outbound from the broadcaster.
	///
	/// The boolean representing the side that initiated the channel is
	/// an input to the commitment number obscure factor computation.
	#[rustfmt::skip]
	pub fn is_outbound(&self) -> bool {
		if self.holder_is_broadcaster { self.inner.is_outbound_from_holder } else { !self.inner.is_outbound_from_holder }
	}

	/// The funding outpoint
	pub fn funding_outpoint(&self) -> OutPoint {
		self.inner.funding_outpoint.unwrap().into_bitcoin_outpoint()
	}

	/// The type of channel these parameters are for
	pub fn channel_type_features(&self) -> &'a ChannelTypeFeatures {
		&self.inner.channel_type_features
	}

	/// The value locked in the channel, denominated in satoshis.
	pub fn channel_value_satoshis(&self) -> u64 {
		self.inner.channel_value_satoshis
	}
}

/// Information needed to build and sign a holder's commitment transaction.
///
/// The transaction is only signed once we are ready to broadcast.
#[derive(Clone, Debug)]
pub struct HolderCommitmentTransaction {
	inner: CommitmentTransaction,
	/// Our counterparty's signature for the transaction
	pub counterparty_sig: Signature,
	/// All non-dust counterparty HTLC signatures, in the order they appear in the transaction
	pub counterparty_htlc_sigs: Vec<Signature>,
	// Which order the signatures should go in when constructing the final commitment tx witness.
	// The user should be able to reconstruct this themselves, so we don't bother to expose it.
	holder_sig_first: bool,
}

impl Deref for HolderCommitmentTransaction {
	type Target = CommitmentTransaction;

	#[rustfmt::skip]
	fn deref(&self) -> &Self::Target { &self.inner }
}

impl Eq for HolderCommitmentTransaction {}
impl PartialEq for HolderCommitmentTransaction {
	// We dont care whether we are signed in equality comparison
	fn eq(&self, o: &Self) -> bool {
		self.inner == o.inner
	}
}

impl_writeable_tlv_based!(HolderCommitmentTransaction, {
	(0, inner, required),
	(2, counterparty_sig, required),
	(4, holder_sig_first, required),
	(6, counterparty_htlc_sigs, required_vec),
});

impl HolderCommitmentTransaction {
	#[cfg(test)]
	#[rustfmt::skip]
	pub fn dummy(channel_value_satoshis: u64, funding_outpoint: chain::transaction::OutPoint, nondust_htlcs: Vec<HTLCOutputInCommitment>) -> Self {
		let secp_ctx = Secp256k1::new();
		let dummy_key = PublicKey::from_secret_key(&secp_ctx, &SecretKey::from_slice(&[42; 32]).unwrap());
		let dummy_sig = sign(&secp_ctx, &secp256k1::Message::from_digest([42; 32]), &SecretKey::from_slice(&[42; 32]).unwrap());

		let channel_pubkeys = ChannelPublicKeys {
			funding_pubkey: dummy_key.clone(),
			revocation_basepoint: RevocationBasepoint::from(dummy_key),
			payment_point: dummy_key.clone(),
			delayed_payment_basepoint: DelayedPaymentBasepoint::from(dummy_key.clone()),
			htlc_basepoint: HtlcBasepoint::from(dummy_key.clone())
		};
		let channel_parameters = ChannelTransactionParameters {
			holder_pubkeys: channel_pubkeys.clone(),
			holder_selected_contest_delay: 0,
			is_outbound_from_holder: false,
			counterparty_parameters: Some(CounterpartyChannelTransactionParameters { pubkeys: channel_pubkeys.clone(), selected_contest_delay: 0 }),
			funding_outpoint: Some(funding_outpoint),
			splice_parent_funding_txid: None,
			channel_type_features: ChannelTypeFeatures::only_static_remote_key(),
			channel_value_satoshis,
		};
		let mut counterparty_htlc_sigs = Vec::new();
		for _ in 0..nondust_htlcs.len() {
			counterparty_htlc_sigs.push(dummy_sig);
		}
		let inner = CommitmentTransaction::new(0, &dummy_key, 0, 0, 0, nondust_htlcs, &channel_parameters.as_counterparty_broadcastable(), None, &secp_ctx);
		HolderCommitmentTransaction {
			inner,
			counterparty_sig: dummy_sig,
			counterparty_htlc_sigs,
			holder_sig_first: false
		}
	}

	/// Create a new holder transaction with the given counterparty signatures.
	/// The funding keys are used to figure out which signature should go first when building the transaction for broadcast.
	#[rustfmt::skip]
	pub fn new(commitment_tx: CommitmentTransaction, counterparty_sig: Signature, counterparty_htlc_sigs: Vec<Signature>, holder_funding_key: &PublicKey, counterparty_funding_key: &PublicKey) -> Self {
		Self {
			inner: commitment_tx,
			counterparty_sig,
			counterparty_htlc_sigs,
			holder_sig_first: holder_funding_key.serialize()[..] < counterparty_funding_key.serialize()[..],
		}
	}

	#[rustfmt::skip]
	pub(crate) fn add_holder_sig(&self, funding_redeemscript: &Script, holder_sig: Signature) -> Transaction {
		// First push the multisig dummy, note that due to BIP147 (NULLDUMMY) it must be a zero-length element.
		let mut tx = self.inner.built.transaction.clone();
		tx.input[0].witness.push(Vec::new());

		if self.holder_sig_first {
			tx.input[0].witness.push_ecdsa_signature(&BitcoinSignature::sighash_all(holder_sig));
			tx.input[0].witness.push_ecdsa_signature(&BitcoinSignature::sighash_all(self.counterparty_sig));
		} else {
			tx.input[0].witness.push_ecdsa_signature(&BitcoinSignature::sighash_all(self.counterparty_sig));
			tx.input[0].witness.push_ecdsa_signature(&BitcoinSignature::sighash_all(holder_sig));
		}

		tx.input[0].witness.push(funding_redeemscript.as_bytes().to_vec());
		tx
	}
}

/// A pre-built Bitcoin commitment transaction and its txid.
#[derive(Clone, Debug)]
pub struct BuiltCommitmentTransaction {
	/// The commitment transaction
	pub transaction: Transaction,
	/// The txid for the commitment transaction.
	///
	/// This is provided as a performance optimization, instead of calling transaction.txid()
	/// multiple times.
	pub txid: Txid,
}

impl_writeable_tlv_based!(BuiltCommitmentTransaction, {
	(0, transaction, required),
	(2, txid, required),
});

impl BuiltCommitmentTransaction {
	/// Get the SIGHASH_ALL sighash value of the transaction.
	///
	/// This can be used to verify a signature.
	#[rustfmt::skip]
	pub fn get_sighash_all(&self, funding_redeemscript: &Script, channel_value_satoshis: u64) -> Message {
		let sighash = &sighash::SighashCache::new(&self.transaction).p2wsh_signature_hash(0, funding_redeemscript, Amount::from_sat(channel_value_satoshis), EcdsaSighashType::All).unwrap()[..];
		hash_to_message!(sighash)
	}

	/// Signs the counterparty's commitment transaction.
	pub fn sign_counterparty_commitment<T: secp256k1::Signing>(
		&self, funding_key: &SecretKey, funding_redeemscript: &Script, channel_value_satoshis: u64,
		secp_ctx: &Secp256k1<T>,
	) -> Signature {
		let sighash = self.get_sighash_all(funding_redeemscript, channel_value_satoshis);
		sign(secp_ctx, &sighash, funding_key)
	}

	/// Signs the holder commitment transaction because we are about to broadcast it.
	pub fn sign_holder_commitment<T: secp256k1::Signing, ES: Deref>(
		&self, funding_key: &SecretKey, funding_redeemscript: &Script, channel_value_satoshis: u64,
		entropy_source: &ES, secp_ctx: &Secp256k1<T>,
	) -> Signature
	where
		ES::Target: EntropySource,
	{
		let sighash = self.get_sighash_all(funding_redeemscript, channel_value_satoshis);
		sign_with_aux_rand(secp_ctx, &sighash, funding_key, entropy_source)
	}
}

/// This class tracks the per-transaction information needed to build a closing transaction and will
/// actually build it and sign.
///
/// This class can be used inside a signer implementation to generate a signature given the relevant
/// secret key.
#[derive(Clone, Hash, PartialEq, Eq)]
pub struct ClosingTransaction {
	to_holder_value_sat: Amount,
	to_counterparty_value_sat: Amount,
	to_holder_script: ScriptBuf,
	to_counterparty_script: ScriptBuf,
	rgb_commitment: Option<[u8; 32]>,
	asset_anchor: Option<ScriptBuf>,
	built: Transaction,
}

impl ClosingTransaction {
	/// Construct an object of the class
	#[rustfmt::skip]
	pub fn new(
		to_holder_value_sat: u64,
		to_counterparty_value_sat: u64,
		to_holder_script: ScriptBuf,
		to_counterparty_script: ScriptBuf,
		funding_outpoint: OutPoint,
		rgb: Option<&dyn RgbClosingAnchor>,
	) -> Self {
		Self::new_anchored(to_holder_value_sat, to_counterparty_value_sat, to_holder_script, to_counterparty_script, funding_outpoint, rgb, None)
	}

	#[rustfmt::skip]
	pub(crate) fn new_anchored(
		to_holder_value_sat: u64,
		to_counterparty_value_sat: u64,
		to_holder_script: ScriptBuf,
		to_counterparty_script: ScriptBuf,
		funding_outpoint: OutPoint,
		rgb: Option<&dyn RgbClosingAnchor>,
		asset: Option<AssetClosingInput<'_>>,
	) -> Self {
		let to_holder_value_sat = Amount::from_sat(to_holder_value_sat);
		let to_counterparty_value_sat = Amount::from_sat(to_counterparty_value_sat);
		let (outputs, placed) = build_closing_outputs(
			to_holder_value_sat, to_counterparty_value_sat,
			to_holder_script.clone(), to_counterparty_script.clone(), rgb.is_some(),
		);
		let rgb_commitment = rgb.and_then(|anchor| {
			let unanchored = make_closing_transaction(funding_outpoint, outputs.clone(), None);
			anchor.anchor(&unanchored, &placed)
		});
		let asset_anchor = asset.and_then(|asset| {
			let unanchored = make_closing_transaction(funding_outpoint, outputs.clone(), None);
			let placed = RgbClosingOutputs { anchor: outputs.len() as u32, ..placed };
			asset.signer.asset_closing_anchor(&AssetClosingRequest {
				asset_open: asset.asset_open,
				closing: &unanchored,
				outputs: &placed,
				holder_asset_amount: asset.holder_amount,
				counterparty_asset_amount: asset.counterparty_amount,
			})
		});
		let mut built = make_closing_transaction(funding_outpoint, outputs, rgb_commitment);
		built.output.extend(asset_anchor.as_deref().map(build_asset_anchor_output));
		ClosingTransaction {
			to_holder_value_sat,
			to_counterparty_value_sat,
			to_holder_script,
			to_counterparty_script,
			rgb_commitment,
			asset_anchor,
			built
		}
	}

	/// Trust our pre-built transaction.
	///
	/// Applies a wrapper which allows access to the transaction.
	///
	/// This should only be used if you fully trust the builder of this object. It should not
	/// be used by an external signer - instead use the verify function.
	pub fn trust(&self) -> TrustedClosingTransaction<'_> {
		TrustedClosingTransaction { inner: self }
	}

	/// Verify our pre-built transaction.
	///
	/// Applies a wrapper which allows access to the transaction.
	///
	/// An external validating signer must call this method before signing
	/// or using the built transaction.
	#[rustfmt::skip]
	pub fn verify(&self, funding_outpoint: OutPoint) -> Result<TrustedClosingTransaction<'_>, ()> {
		let mut built = build_closing_transaction(
			self.to_holder_value_sat, self.to_counterparty_value_sat,
			self.to_holder_script.clone(), self.to_counterparty_script.clone(),
			funding_outpoint, self.rgb_commitment
		);
		built.output.extend(self.asset_anchor.as_deref().map(build_asset_anchor_output));
		if self.built != built {
			return Err(())
		}
		Ok(TrustedClosingTransaction { inner: self })
	}

	/// The value to be sent to the holder, or zero if the output will be omitted
	pub fn to_holder_value_sat(&self) -> u64 {
		self.to_holder_value_sat.to_sat()
	}

	/// The value to be sent to the counterparty, or zero if the output will be omitted
	pub fn to_counterparty_value_sat(&self) -> u64 {
		self.to_counterparty_value_sat.to_sat()
	}

	/// The destination of the holder's output
	pub fn to_holder_script(&self) -> &Script {
		&self.to_holder_script
	}

	/// The destination of the counterparty's output
	pub fn to_counterparty_script(&self) -> &Script {
		&self.to_counterparty_script
	}

	/// Returns the RGB commitment if present.
	pub fn rgb_commitment(&self) -> Option<[u8; 32]> {
		self.rgb_commitment
	}

	/// Returns the asset anchor script if present.
	pub fn asset_anchor(&self) -> Option<&ScriptBuf> {
		self.asset_anchor.as_ref()
	}
}

/// A wrapper on ClosingTransaction indicating that the built bitcoin
/// transaction is trusted.
///
/// See trust() and verify() functions on CommitmentTransaction.
///
/// This structure implements Deref.
pub struct TrustedClosingTransaction<'a> {
	inner: &'a ClosingTransaction,
}

impl<'a> Deref for TrustedClosingTransaction<'a> {
	type Target = ClosingTransaction;

	#[rustfmt::skip]
	fn deref(&self) -> &Self::Target { self.inner }
}

impl<'a> TrustedClosingTransaction<'a> {
	/// The pre-built Bitcoin commitment transaction
	pub fn built_transaction(&self) -> &'a Transaction {
		&self.inner.built
	}

	/// Get the SIGHASH_ALL sighash value of the transaction.
	///
	/// This can be used to verify a signature.
	#[rustfmt::skip]
	pub fn get_sighash_all(&self, funding_redeemscript: &Script, channel_value_satoshis: u64) -> Message {
		let sighash = &sighash::SighashCache::new(&self.inner.built).p2wsh_signature_hash(0, funding_redeemscript, Amount::from_sat(channel_value_satoshis), EcdsaSighashType::All).unwrap()[..];
		hash_to_message!(sighash)
	}

	/// Sign a transaction, either because we are counter-signing the counterparty's transaction or
	/// because we are about to broadcast a holder transaction.
	pub fn sign<T: secp256k1::Signing>(
		&self, funding_key: &SecretKey, funding_redeemscript: &Script, channel_value_satoshis: u64,
		secp_ctx: &Secp256k1<T>,
	) -> Signature {
		let sighash = self.get_sighash_all(funding_redeemscript, channel_value_satoshis);
		sign(secp_ctx, &sighash, funding_key)
	}
}

/// This class tracks the per-transaction information needed to build a commitment transaction and will
/// actually build it and sign.  It is used for holder transactions that we sign only when needed
/// and for transactions we sign for the counterparty.
///
/// This class can be used inside a signer implementation to generate a signature given the relevant
/// secret key.
#[derive(Clone, Debug)]
pub struct CommitmentTransaction {
	commitment_number: u64,
	to_broadcaster_value_sat: Amount,
	to_countersignatory_value_sat: Amount,
	to_broadcaster_delay: Option<u16>, // Added in 0.0.117
	feerate_per_kw: u32,
	// The set of non-dust HTLCs included in the commitment. They must be sorted in increasing
	// output index order.
	nondust_htlcs: Vec<HTLCOutputInCommitment>,
	// Note that on upgrades, some features of existing outputs may be missed.
	channel_type_features: ChannelTypeFeatures,
	// A cache of the parties' pubkeys required to construct the transaction, see doc for trust()
	keys: TxCreationKeys,
	// For access to the pre-built transaction, see doc for trust()
	built: BuiltCommitmentTransaction,
	rgb_commitment: Option<[u8; 32]>,
	rgb_htlc_anchors: Vec<[u8; 32]>,
	asset_anchor: Option<ScriptBuf>,
}

impl Eq for CommitmentTransaction {}
impl PartialEq for CommitmentTransaction {
	#[rustfmt::skip]
	fn eq(&self, o: &Self) -> bool {
		let eq = self.commitment_number == o.commitment_number &&
			self.to_broadcaster_value_sat == o.to_broadcaster_value_sat &&
			self.to_countersignatory_value_sat == o.to_countersignatory_value_sat &&
			self.feerate_per_kw == o.feerate_per_kw &&
			self.nondust_htlcs == o.nondust_htlcs &&
			self.channel_type_features == o.channel_type_features &&
			self.rgb_commitment == o.rgb_commitment &&
			self.rgb_htlc_anchors == o.rgb_htlc_anchors &&
			self.asset_anchor == o.asset_anchor &&
			self.keys == o.keys;
		if eq {
			debug_assert_eq!(self.built.transaction, o.built.transaction);
			debug_assert_eq!(self.built.txid, o.built.txid);
		}
		eq
	}
}

impl Writeable for CommitmentTransaction {
	#[rustfmt::skip]
	fn write<W: Writer>(&self, writer: &mut W) -> Result<(), io::Error> {
		let legacy_deserialization_prevention_marker = legacy_deserialization_prevention_marker_for_channel_type_features(&self.channel_type_features);
		write_tlv_fields!(writer, {
			(0, self.commitment_number, required),
			(1, self.to_broadcaster_delay, option),
			(2, self.to_broadcaster_value_sat, required),
			(4, self.to_countersignatory_value_sat, required),
			(6, self.feerate_per_kw, required),
			(8, self.keys, required),
			(10, self.built, required),
			(12, self.nondust_htlcs, required_vec),
			(14, legacy_deserialization_prevention_marker, option),
			(15, self.channel_type_features, required),
			(827167, self.rgb_commitment, option),
			(827173, self.rgb_htlc_anchors, optional_vec),
			(827175, self.asset_anchor, option),
		});
		Ok(())
	}
}

impl Readable for CommitmentTransaction {
	#[rustfmt::skip]
	fn read<R: io::Read>(reader: &mut R) -> Result<Self, DecodeError> {
		_init_and_read_len_prefixed_tlv_fields!(reader, {
			(0, commitment_number, required),
			(1, to_broadcaster_delay, option),
			(2, to_broadcaster_value_sat, required),
			(4, to_countersignatory_value_sat, required),
			(6, feerate_per_kw, required),
			(8, keys, required),
			(10, built, required),
			(12, nondust_htlcs, required_vec),
			(14, _legacy_deserialization_prevention_marker, (option, explicit_type: ())),
			(15, channel_type_features, option),
			(827167, rgb_commitment, option),
			(827173, rgb_htlc_anchors, optional_vec),
			(827175, asset_anchor, option),
		});

		let mut additional_features = ChannelTypeFeatures::empty();
		additional_features.set_anchors_nonzero_fee_htlc_tx_required();
		chain::package::verify_channel_type_features(&channel_type_features, Some(&additional_features))?;

		Ok(Self {
			commitment_number: commitment_number.0.unwrap(),
			to_broadcaster_value_sat: to_broadcaster_value_sat.0.unwrap(),
			to_countersignatory_value_sat: to_countersignatory_value_sat.0.unwrap(),
			to_broadcaster_delay,
			feerate_per_kw: feerate_per_kw.0.unwrap(),
			keys: keys.0.unwrap(),
			built: built.0.unwrap(),
			nondust_htlcs,
			channel_type_features: channel_type_features.unwrap_or(ChannelTypeFeatures::only_static_remote_key()),
			rgb_commitment,
			rgb_htlc_anchors: rgb_htlc_anchors.unwrap_or_default(),
			asset_anchor,
		})
	}
}

impl CommitmentTransaction {
	/// Constructs a new `CommitmentTransaction` from the list of HTLCs and the direct balances.
	///
	/// All HTLCs MUST be above the dust limit for the channel.
	/// The broadcaster and countersignatory amounts MUST be either 0 or above dust. If the amount
	/// is 0, the corresponding output will be omitted from the transaction.
	#[rustfmt::skip]
	pub fn new(commitment_number: u64, per_commitment_point: &PublicKey, to_broadcaster_value_sat: u64, to_countersignatory_value_sat: u64, feerate_per_kw: u32, nondust_htlcs: Vec<HTLCOutputInCommitment>, channel_parameters: &DirectedChannelTransactionParameters, rgb: Option<&dyn RgbCommitmentAnchor>, secp_ctx: &Secp256k1<secp256k1::All>) -> CommitmentTransaction {
		Self::new_anchored(commitment_number, per_commitment_point, to_broadcaster_value_sat, to_countersignatory_value_sat, feerate_per_kw, nondust_htlcs, channel_parameters, rgb, None, secp_ctx)
	}

	#[rustfmt::skip]
	pub(crate) fn new_anchored(commitment_number: u64, per_commitment_point: &PublicKey, to_broadcaster_value_sat: u64, to_countersignatory_value_sat: u64, feerate_per_kw: u32, mut nondust_htlcs: Vec<HTLCOutputInCommitment>, channel_parameters: &DirectedChannelTransactionParameters, rgb: Option<&dyn RgbCommitmentAnchor>, asset: Option<AssetCommitmentInput<'_>>, secp_ctx: &Secp256k1<secp256k1::All>) -> CommitmentTransaction {
		debug_assert_eq!(
			rgb.is_some(),
			channel_parameters.channel_type_features().supports_rgb_channel(),
			"an RGB channel needs an RGB anchor in every commitment, and no other channel may have one"
		);
		debug_assert_eq!(
			asset.is_some(),
			channel_parameters.channel_type_features().supports_asset_channel(),
			"an asset channel asks for an anchor in every commitment, and no other channel may"
		);
		let to_broadcaster_value_sat = Amount::from_sat(to_broadcaster_value_sat);
		let to_countersignatory_value_sat = Amount::from_sat(to_countersignatory_value_sat);
		let keys = TxCreationKeys::from_channel_static_keys(per_commitment_point, channel_parameters.broadcaster_pubkeys(), channel_parameters.countersignatory_pubkeys(), secp_ctx);

		// Build and sort the outputs of the transaction.
		// Also sort the HTLC output data in `nondust_htlcs` in the same order, and populate the
		// transaction output indices therein.
		let (mut outputs, rgb_commitment, balances) = Self::build_outputs_and_htlcs(&keys, to_broadcaster_value_sat, to_countersignatory_value_sat, &mut nondust_htlcs, channel_parameters, RgbAnchorRequest::Compute { anchor: rgb, commitment_number });

		let (obscured_commitment_transaction_number, txins) = Self::build_inputs(commitment_number, channel_parameters);
		let asset_anchor = asset.and_then(|asset| {
			let commitment = Self::make_transaction(obscured_commitment_transaction_number, txins.clone(), outputs.clone(), channel_parameters);
			asset.signer.asset_commitment_anchor(&AssetCommitmentRequest {
				commitment_number,
				asset_open: asset.asset_open,
				for_counterparty: !channel_parameters.holder_is_broadcaster,
				commitment: &commitment,
				balances: &balances,
				nondust_htlcs: &nondust_htlcs,
				broadcaster_asset_amount: asset.broadcaster_amount,
				countersignatory_asset_amount: asset.countersignatory_amount,
			})
		});
		outputs.extend(asset_anchor.as_deref().map(build_asset_anchor_output));
		let transaction = Self::make_transaction(obscured_commitment_transaction_number, txins, outputs, channel_parameters);
		let txid = transaction.compute_txid();

		let rgb_htlc_anchors = rgb
			.filter(|_| rgb_htlc_anchor_applies(channel_parameters.channel_type_features()))
			.map(|anchor| {
				nondust_htlcs
					.iter()
					.map(|htlc| {
						let bare = build_bare_htlc_transaction(
							&txid, feerate_per_kw, channel_parameters.contest_delay(), htlc,
							channel_parameters.channel_type_features(),
							&keys.broadcaster_delayed_payment_key, &keys.revocation_key,
						);
						anchor.htlc_anchor(commitment_number, &bare, htlc)
					})
					.collect::<Option<Vec<_>>>()
					.unwrap_or_default()
			})
			.unwrap_or_default();
		debug_assert_eq!(
			rgb_htlc_anchors.len(),
			if rgb.is_some() && rgb_htlc_anchor_applies(channel_parameters.channel_type_features()) {
				nondust_htlcs.len()
			} else {
				0
			},
			"every non-dust HTLC that carries an anchor needs its own"
		);

		CommitmentTransaction {
			commitment_number,
			to_broadcaster_value_sat,
			to_countersignatory_value_sat,
			to_broadcaster_delay: Some(channel_parameters.contest_delay()),
			feerate_per_kw,
			nondust_htlcs,
			channel_type_features: channel_parameters.channel_type_features().clone(),
			keys,
			built: BuiltCommitmentTransaction {
				transaction,
				txid
			},
			rgb_commitment,
			rgb_htlc_anchors,
			asset_anchor,
		}
	}

	/// Returns the asset anchor script if present.
	pub fn asset_anchor(&self) -> Option<&ScriptBuf> {
		self.asset_anchor.as_ref()
	}

	/// Returns the RGB anchor for this HTLC spend.
	pub fn rgb_htlc_anchor(&self, index: usize) -> Option<&[u8; 32]> {
		self.rgb_htlc_anchors.get(index)
	}

	/// Use non-zero fee anchors
	///
	/// This is not exported to bindings users due to move, and also not likely to be useful for binding users
	pub fn with_non_zero_fee_anchors(mut self) -> Self {
		self.channel_type_features.set_anchors_nonzero_fee_htlc_tx_required();
		self
	}

	// A helper function that checks if the HTLC to the left of the HTLC at i is greater than itself,
	//
	// It does so by reading both a vector of `TxOut` and a vector of `HTLCOutputInCommitment`.
	//
	// We use this function to both sort HTLCs, and to check that a set of HTLCs is sorted.
	//
	// `txouts` and `nondust_htlcs` MUST be of equal length, and of length >= 2.
	// For all `i < len`, the `TxOut` at `txouts[i]` MUST correspond to the HTLC at `nondust_htlcs[i]`.
	#[rustfmt::skip]
	fn is_left_greater(i: usize, txouts: &Vec<TxOut>, nondust_htlcs: &Vec<HTLCOutputInCommitment>) -> bool {
		txouts[i - 1].value.cmp(&txouts[i].value)
			.then(txouts[i - 1].script_pubkey.cmp(&txouts[i].script_pubkey))
			.then(nondust_htlcs[i - 1].cltv_expiry.cmp(&nondust_htlcs[i].cltv_expiry))
			// Note that due to hash collisions, we have to have a fallback comparison
			// here for fuzzing mode (otherwise at least chanmon_fail_consistency
			// may fail)!
			.then(nondust_htlcs[i - 1].payment_hash.cmp(&nondust_htlcs[i].payment_hash))
			.then(nondust_htlcs[i - 1].asset_amount.cmp(&nondust_htlcs[i].asset_amount))
			.is_gt()
	}

	#[rustfmt::skip]
	fn rebuild_transaction(&self, keys: &TxCreationKeys, channel_parameters: &DirectedChannelTransactionParameters) -> Result<BuiltCommitmentTransaction, ()> {
		let (obscured_commitment_transaction_number, txins) = Self::build_inputs(self.commitment_number, channel_parameters);

		// First rebuild the htlc outputs, note that `outputs` is now the same length as `self.nondust_htlcs`
		let mut outputs = Self::build_htlc_outputs(keys, &self.nondust_htlcs, channel_parameters.channel_type_features());

		let nondust_htlcs_value_sum_sat = self.nondust_htlcs.iter().map(|htlc| htlc.to_bitcoin_amount()).sum();

		// Check that the HTLC outputs are sorted by value, script pubkey, and cltv expiry.
		// Note that this only iterates if the length of `outputs` and `self.nondust_htlcs` is >= 2.
		if (1..outputs.len()).into_iter().any(|i| Self::is_left_greater(i, &outputs, &self.nondust_htlcs)) {
			return Err(())
		}

		let insert_non_htlc_output = |non_htlc_output: TxOut, _role: NonHtlcOutputRole| {
			let idx = match outputs.binary_search_by(|output| output.value.cmp(&non_htlc_output.value).then(output.script_pubkey.cmp(&non_htlc_output.script_pubkey))) {
				// For non-HTLC outputs, if they're copying our SPK we don't really care if we
				// close the channel due to mismatches - they're doing something dumb
				Ok(i) => i,
				Err(i) => i,
			};
			outputs.insert(idx, non_htlc_output);
		};

		Self::insert_non_htlc_outputs(
			keys,
			self.to_broadcaster_value_sat,
			self.to_countersignatory_value_sat,
			channel_parameters,
			nondust_htlcs_value_sum_sat,
			insert_non_htlc_output
		);

		if let Some(rgb_commitment) = self.rgb_commitment.as_ref() {
			outputs.push(build_rgb_opret_output(rgb_commitment));
		}
		outputs.extend(self.asset_anchor.as_deref().map(build_asset_anchor_output));

		let transaction = Self::make_transaction(obscured_commitment_transaction_number, txins, outputs, channel_parameters);
		let txid = transaction.compute_txid();
		let built_transaction = BuiltCommitmentTransaction {
			transaction,
			txid
		};
		Ok(built_transaction)
	}

	#[rustfmt::skip]
	fn make_transaction(obscured_commitment_transaction_number: u64, txins: Vec<TxIn>, outputs: Vec<TxOut>, channel_parameters: &DirectedChannelTransactionParameters) -> Transaction {
		let version = if channel_parameters.channel_type_features().supports_anchor_zero_fee_commitments() {
			Version::non_standard(3)
		} else {
			Version::TWO
		};
		Transaction {
			version,
			lock_time: LockTime::from_consensus(((0x20 as u32) << 8 * 3) | ((obscured_commitment_transaction_number & 0xffffffu64) as u32)),
			input: txins,
			output: outputs,
		}
	}

	#[rustfmt::skip]
	pub(crate) fn build_outputs_and_htlcs(
		keys: &TxCreationKeys,
		to_broadcaster_value_sat: Amount,
		to_countersignatory_value_sat: Amount,
		nondust_htlcs: &mut Vec<HTLCOutputInCommitment>,
		channel_parameters: &DirectedChannelTransactionParameters,
		rgb: RgbAnchorRequest<'_>,
	) -> (Vec<TxOut>, Option<[u8; 32]>, RgbBalanceOutputs) {
		// First build and sort the HTLC outputs.
		// Also sort the HTLC output data in `nondust_htlcs` in the same order.
		let mut outputs = Self::build_sorted_htlc_outputs(keys, nondust_htlcs, channel_parameters.channel_type_features());

		let nondust_htlcs_value_sum_sat = nondust_htlcs.iter().map(|htlc| htlc.to_bitcoin_amount()).sum();

		// Initialize the transaction output indices; we will update them below when we
		// add the non-htlc transaction outputs.
		nondust_htlcs
			.iter_mut()
			.enumerate()
			.for_each(|(i, htlc)| htlc.transaction_output_index = Some(i as u32));

		let mut balances = RgbBalanceOutputs { to_broadcaster: None, to_countersignatory: None };

		// Then insert the max-4 non-htlc outputs, ordered by value, then by script pubkey
		let insert_non_htlc_output = |non_htlc_output: TxOut, role: NonHtlcOutputRole| {
			let idx = match outputs.binary_search_by(|output| output.value.cmp(&non_htlc_output.value).then(output.script_pubkey.cmp(&non_htlc_output.script_pubkey))) {
				// For non-HTLC outputs, if they're copying our SPK we don't really care if we
				// close the channel due to mismatches - they're doing something dumb
				Ok(i) => i,
				Err(i) => i,
			};
			outputs.insert(idx, non_htlc_output);

			// Increment the transaction output indices of all the HTLCs that come after the output we
			// just inserted.
			nondust_htlcs
				.iter_mut()
				.rev()
				.map_while(|htlc| {
					// This unwrap is safe; we've initialized all the transaction output indices above
					let i = htlc.transaction_output_index.as_mut().unwrap();
					(*i >= idx as u32).then(|| i)
				})
				.for_each(|i| *i += 1);

			for placed in [&mut balances.to_broadcaster, &mut balances.to_countersignatory] {
				if let Some(i) = placed.as_mut() {
					if *i >= idx as u32 { *i += 1; }
				}
			}
			match role {
				NonHtlcOutputRole::ToBroadcaster => balances.to_broadcaster = Some(idx as u32),
				NonHtlcOutputRole::ToCountersignatory => balances.to_countersignatory = Some(idx as u32),
				NonHtlcOutputRole::Other => {},
			}
		};

		Self::insert_non_htlc_outputs(
			keys,
			to_broadcaster_value_sat,
			to_countersignatory_value_sat,
			channel_parameters,
			nondust_htlcs_value_sum_sat,
			insert_non_htlc_output
		);

		let rgb_commitment = match rgb {
			RgbAnchorRequest::Compute { anchor, commitment_number } => anchor.and_then(|a| {
				let (obscured, txins) = Self::build_inputs(commitment_number, channel_parameters);
				let commitment =
					Self::make_transaction(obscured, txins, outputs.clone(), channel_parameters);
				a.anchor(commitment_number, &commitment, &balances, nondust_htlcs)
			}),
			RgbAnchorRequest::Reproduce(commitment) => commitment,
		};
		if let Some(commitment) = rgb_commitment.as_ref() {
			outputs.push(build_rgb_opret_output(commitment));
		}

		(outputs, rgb_commitment, balances)
	}

	#[rustfmt::skip]
	fn insert_non_htlc_outputs<F>(
		keys: &TxCreationKeys,
		to_broadcaster_value_sat: Amount,
		to_countersignatory_value_sat: Amount,
		channel_parameters: &DirectedChannelTransactionParameters,
		nondust_htlcs_value_sum_sat: Amount,
		mut insert_non_htlc_output: F,
	) where
		F: FnMut(TxOut, NonHtlcOutputRole),
	{
		let countersignatory_payment_point = &channel_parameters.countersignatory_pubkeys().payment_point;
		let countersignatory_funding_key = &channel_parameters.countersignatory_pubkeys().funding_pubkey;
		let broadcaster_funding_key = &channel_parameters.broadcaster_pubkeys().funding_pubkey;
		let channel_type = channel_parameters.channel_type_features();
		let contest_delay = channel_parameters.contest_delay();
		let tx_has_htlc_outputs = nondust_htlcs_value_sum_sat != Amount::ZERO;

		if to_countersignatory_value_sat > Amount::ZERO {
			let script = if channel_type.supports_anchors_zero_fee_htlc_tx() {
				get_to_countersigner_keyed_anchor_redeemscript(countersignatory_payment_point).to_p2wsh()
			} else {
				ScriptBuf::new_p2wpkh(&Hash160::hash(&countersignatory_payment_point.serialize()).into())
			};
			insert_non_htlc_output(TxOut {
				script_pubkey: script,
				value: to_countersignatory_value_sat,
			}, NonHtlcOutputRole::ToCountersignatory);
		}

		if to_broadcaster_value_sat > Amount::ZERO {
			let redeem_script = get_revokeable_redeemscript(
				&keys.revocation_key,
				contest_delay,
				&keys.broadcaster_delayed_payment_key,
			);
			insert_non_htlc_output(TxOut {
				script_pubkey: redeem_script.to_p2wsh(),
				value: to_broadcaster_value_sat,
			}, NonHtlcOutputRole::ToBroadcaster);
		}

		if channel_type.supports_anchors_zero_fee_htlc_tx() {
			if to_broadcaster_value_sat > Amount::ZERO || tx_has_htlc_outputs {
				let anchor_script = get_keyed_anchor_redeemscript(broadcaster_funding_key);
				insert_non_htlc_output(TxOut {
					script_pubkey: anchor_script.to_p2wsh(),
					value: Amount::from_sat(ANCHOR_OUTPUT_VALUE_SATOSHI),
				}, NonHtlcOutputRole::Other);
			}

			if to_countersignatory_value_sat > Amount::ZERO || tx_has_htlc_outputs {
				let anchor_script = get_keyed_anchor_redeemscript(countersignatory_funding_key);
				insert_non_htlc_output(TxOut {
					script_pubkey: anchor_script.to_p2wsh(),
					value: Amount::from_sat(ANCHOR_OUTPUT_VALUE_SATOSHI),
				}, NonHtlcOutputRole::Other);
			}
		}

		if channel_type.supports_anchor_zero_fee_commitments() {
				let channel_value_satoshis = Amount::from_sat(channel_parameters.channel_value_satoshis());
				// These subtractions panic on underflow, but this should never happen
				let trimmed_sum_sat = channel_value_satoshis - nondust_htlcs_value_sum_sat - to_broadcaster_value_sat - to_countersignatory_value_sat;
				insert_non_htlc_output(TxOut {
					script_pubkey: shared_anchor_script_pubkey(),
					value: cmp::min(Amount::from_sat(P2A_MAX_VALUE), trimmed_sum_sat),
				}, NonHtlcOutputRole::Other);
		}
	}

	#[rustfmt::skip]
	fn build_htlc_outputs(keys: &TxCreationKeys, nondust_htlcs: &Vec<HTLCOutputInCommitment>, channel_type: &ChannelTypeFeatures) -> Vec<TxOut> {
		// Allocate memory for the 4 possible non-htlc outputs
		let mut txouts = Vec::with_capacity(nondust_htlcs.len() + 4);

		for htlc in nondust_htlcs {
			let script = get_htlc_redeemscript(htlc, channel_type, keys);
			let txout = TxOut {
				script_pubkey: script.to_p2wsh(),
				value: htlc.to_bitcoin_amount(),
			};
			txouts.push(txout);
		}

		txouts
	}

	#[rustfmt::skip]
	fn build_sorted_htlc_outputs(
		keys: &TxCreationKeys,
		nondust_htlcs: &mut Vec<HTLCOutputInCommitment>,
		channel_type: &ChannelTypeFeatures
	) -> Vec<TxOut> {
		// Note that `txouts` has the same length as `nondust_htlcs` here
		let mut txouts = Self::build_htlc_outputs(keys, nondust_htlcs, channel_type);

		// Sort the HTLC outputs by value, then by script pubkey, then by cltv expiration height.
		//
		// Also sort the HTLC output data in `nondust_htlcs` in the same order.
		//
		// This is insertion sort. In the worst case this is O(n^2) over 2 * 483 HTLCs in the
		// channel. We expect people to transition soon to zero-fee-commitment channels,
		// where n will be 2 * 114.
		//
		// These are small numbers, and channels today rarely reach this protocol-max, if ever,
		// so we accept the performance tradeoff.

		// Note that if we enter this loop, the length of `txouts` and `nondust_htlcs` is at least 2
		for i in 1..txouts.len() {
			let mut j = i;
			// While there is a value to the left of j,
			// and that value is greater than the value at j,
			// swap the two values.
			while j > 0 && Self::is_left_greater(j, &txouts, &nondust_htlcs) {
				txouts.swap(j - 1, j);
				nondust_htlcs.swap(j - 1, j);
				j -= 1;
			}
		}

		txouts
	}

	#[rustfmt::skip]
	fn build_inputs(commitment_number: u64, channel_parameters: &DirectedChannelTransactionParameters) -> (u64, Vec<TxIn>) {
		let broadcaster_pubkeys = channel_parameters.broadcaster_pubkeys();
		let countersignatory_pubkeys = channel_parameters.countersignatory_pubkeys();
		let commitment_transaction_number_obscure_factor = get_commitment_transaction_number_obscure_factor(
			&broadcaster_pubkeys.payment_point,
			&countersignatory_pubkeys.payment_point,
			channel_parameters.is_outbound(),
		);

		let obscured_commitment_transaction_number =
			commitment_transaction_number_obscure_factor ^ (INITIAL_COMMITMENT_NUMBER - commitment_number);

		let txins = {
			let ins: Vec<TxIn> = vec![TxIn {
				previous_output: channel_parameters.funding_outpoint(),
				script_sig: ScriptBuf::new(),
				sequence: Sequence(((0x80 as u32) << 8 * 3)
					| ((obscured_commitment_transaction_number >> 3 * 8) as u32)),
				witness: Witness::new(),
			}];
			ins
		};
		(obscured_commitment_transaction_number, txins)
	}

	/// The backwards-counting commitment number
	pub fn commitment_number(&self) -> u64 {
		self.commitment_number
	}

	/// The per commitment point used by the broadcaster.
	pub fn per_commitment_point(&self) -> PublicKey {
		self.keys.per_commitment_point
	}

	/// The value to be sent to the broadcaster
	pub fn to_broadcaster_value_sat(&self) -> u64 {
		self.to_broadcaster_value_sat.to_sat()
	}

	/// The value to be sent to the counterparty
	pub fn to_countersignatory_value_sat(&self) -> u64 {
		self.to_countersignatory_value_sat.to_sat()
	}

	/// The feerate paid per 1000-weight-unit we negotiated with our
	/// peer for this commitment transaction. Note that the actual
	/// feerate of the commitment transaction may be higher than the
	/// negotiated feerate.
	pub fn negotiated_feerate_per_kw(&self) -> u32 {
		self.feerate_per_kw
	}

	/// The non-dust HTLCs (direction, amt, height expiration, hash, transaction output index)
	/// which were included in this commitment transaction in output order.
	/// The transaction index is always populated.
	///
	/// This is not exported to bindings users as we cannot currently convert Vec references to/from C, though we should
	/// expose a less effecient version which creates a Vec of references in the future.
	pub fn nondust_htlcs(&self) -> &Vec<HTLCOutputInCommitment> {
		&self.nondust_htlcs
	}

	/// Trust our pre-built transaction and derived transaction creation public keys.
	///
	/// Applies a wrapper which allows access to these fields.
	///
	/// This should only be used if you fully trust the builder of this object.  It should not
	/// be used by an external signer - instead use the verify function.
	pub fn trust(&self) -> TrustedCommitmentTransaction<'_> {
		TrustedCommitmentTransaction { inner: self }
	}

	/// Verify our pre-built transaction and derived transaction creation public keys.
	///
	/// Applies a wrapper which allows access to these fields.
	///
	/// An external validating signer must call this method before signing
	/// or using the built transaction.
	#[rustfmt::skip]
	pub fn verify<T: secp256k1::Signing + secp256k1::Verification>(&self, channel_parameters: &DirectedChannelTransactionParameters, secp_ctx: &Secp256k1<T>) -> Result<TrustedCommitmentTransaction<'_>, ()> {
		// This is the only field of the key cache that we trust
		let per_commitment_point = &self.keys.per_commitment_point;
		let keys = TxCreationKeys::from_channel_static_keys(per_commitment_point, channel_parameters.broadcaster_pubkeys(), channel_parameters.countersignatory_pubkeys(), secp_ctx);
		if keys != self.keys {
			return Err(());
		}
		let tx = self.rebuild_transaction(&keys, channel_parameters)?;
		if self.built.transaction != tx.transaction || self.built.txid != tx.txid {
			return Err(());
		}
		Ok(TrustedCommitmentTransaction { inner: self })
	}
}

/// A wrapper on CommitmentTransaction indicating that the derived fields (the built bitcoin
/// transaction and the transaction creation keys) are trusted.
///
/// See trust() and verify() functions on CommitmentTransaction.
///
/// This structure implements Deref.
pub struct TrustedCommitmentTransaction<'a> {
	inner: &'a CommitmentTransaction,
}

impl<'a> Deref for TrustedCommitmentTransaction<'a> {
	type Target = CommitmentTransaction;

	#[rustfmt::skip]
	fn deref(&self) -> &Self::Target { self.inner }
}

impl<'a> TrustedCommitmentTransaction<'a> {
	/// The transaction ID of the built Bitcoin transaction
	pub fn txid(&self) -> Txid {
		self.inner.built.txid
	}

	/// The pre-built Bitcoin commitment transaction
	pub fn built_transaction(&self) -> &'a BuiltCommitmentTransaction {
		&self.inner.built
	}

	/// The pre-calculated transaction creation public keys.
	pub fn keys(&self) -> &'a TxCreationKeys {
		&self.inner.keys
	}

	/// Should anchors be used.
	pub fn channel_type_features(&self) -> &'a ChannelTypeFeatures {
		&self.inner.channel_type_features
	}

	/// Get a signature for each HTLC which was included in the commitment transaction (ie for
	/// which HTLCOutputInCommitment::transaction_output_index.is_some()).
	///
	/// The returned Vec has one entry for each HTLC, and in the same order.
	///
	/// This function is only valid in the holder commitment context, it always uses EcdsaSighashType::All.
	#[rustfmt::skip]
	pub fn get_htlc_sigs<T: secp256k1::Signing, ES: Deref>(
		&self, htlc_base_key: &SecretKey, channel_parameters: &DirectedChannelTransactionParameters,
		entropy_source: &ES, secp_ctx: &Secp256k1<T>,
	) -> Result<Vec<Signature>, ()> where ES::Target: EntropySource {
		let inner = self.inner;
		let keys = &inner.keys;
		let txid = inner.built.txid;
		let mut ret = Vec::with_capacity(inner.nondust_htlcs.len());
		let holder_htlc_key = derive_private_key(secp_ctx, &inner.keys.per_commitment_point, htlc_base_key);

		for (index, this_htlc) in inner.nondust_htlcs.iter().enumerate() {
			assert!(this_htlc.transaction_output_index.is_some());
			let htlc_tx = build_htlc_transaction(&txid, inner.feerate_per_kw, channel_parameters.contest_delay(), &this_htlc, &self.channel_type_features, &keys.broadcaster_delayed_payment_key, &keys.revocation_key, inner.rgb_htlc_anchor(index));

			let htlc_redeemscript = get_htlc_redeemscript_with_explicit_keys(&this_htlc, &self.channel_type_features, &keys.broadcaster_htlc_key, &keys.countersignatory_htlc_key, &keys.revocation_key);

			let sighash = hash_to_message!(&sighash::SighashCache::new(&htlc_tx).p2wsh_signature_hash(0, &htlc_redeemscript, this_htlc.to_bitcoin_amount(), EcdsaSighashType::All).unwrap()[..]);
			ret.push(sign_with_aux_rand(secp_ctx, &sighash, &holder_htlc_key, entropy_source));
		}
		Ok(ret)
	}

	/// Returns the index of the revokeable output, i.e. the `to_local` output sending funds to
	/// the broadcaster, in the built transaction, if any exists.
	///
	/// There are two cases where this may return `None`:
	/// - The balance of the revokeable output is below the dust limit (only found on commitments
	/// early in the channel's lifetime, i.e. before the channel reserve is met).
	/// - This commitment was created before LDK 0.0.117. In this case, the
	/// commitment transaction previously didn't contain enough information to locate the
	/// revokeable output.
	#[rustfmt::skip]
	pub fn revokeable_output_index(&self) -> Option<usize> {
		let revokeable_redeemscript = get_revokeable_redeemscript(
			&self.keys.revocation_key,
			self.to_broadcaster_delay?,
			&self.keys.broadcaster_delayed_payment_key,
		);
		let revokeable_p2wsh = revokeable_redeemscript.to_p2wsh();
		let outputs = &self.inner.built.transaction.output;
		outputs.iter().enumerate()
			.find(|(_, out)| out.script_pubkey == revokeable_p2wsh)
			.map(|(idx, _)| idx)
	}

	/// Helper method to build an unsigned justice transaction spending the revokeable
	/// `to_local` output to a destination script. Fee estimation accounts for the expected
	/// revocation witness data that will be added when signed.
	///
	/// This method will error if the given fee rate results in a fee greater than the value
	/// of the output being spent, or if there exists no revokeable `to_local` output on this
	/// commitment transaction. See [`Self::revokeable_output_index`] for more details.
	///
	/// The built transaction will allow fee bumping with RBF, and this method takes
	/// `feerate_per_kw` as an input such that multiple copies of a justice transaction at different
	/// fee rates may be built.
	#[rustfmt::skip]
	pub fn build_to_local_justice_tx(&self, feerate_per_kw: u64, destination_script: ScriptBuf)
	-> Result<Transaction, ()> {
		let output_idx = self.revokeable_output_index().ok_or(())?;
		let input = vec![TxIn {
			previous_output: OutPoint {
				txid: self.trust().txid(),
				vout: output_idx as u32,
			},
			script_sig: ScriptBuf::new(),
			sequence: Sequence::ENABLE_RBF_NO_LOCKTIME,
			witness: Witness::new(),
		}];
		let value = self.inner.built.transaction.output[output_idx].value;
		let output = vec![TxOut {
			script_pubkey: destination_script,
			value,
		}];
		let mut justice_tx = Transaction {
			version: Version::TWO,
			lock_time: LockTime::ZERO,
			input,
			output,
		};
		let weight = justice_tx.weight().to_wu() + WEIGHT_REVOKED_OUTPUT;
		let fee = Amount::from_sat(fee_for_weight(feerate_per_kw as u32, weight));
		justice_tx.output[0].value = value.checked_sub(fee).ok_or(())?;
		Ok(justice_tx)
	}
}

/// Commitment transaction numbers which appear in the transactions themselves are XOR'd with a
/// shared secret first. This prevents on-chain observers from discovering how many commitment
/// transactions occurred in a channel before it was closed.
///
/// This function gets the shared secret from relevant channel public keys and can be used to
/// "decrypt" the commitment transaction number given a commitment transaction on-chain.
pub fn get_commitment_transaction_number_obscure_factor(
	broadcaster_payment_basepoint: &PublicKey, countersignatory_payment_basepoint: &PublicKey,
	outbound_from_broadcaster: bool,
) -> u64 {
	let mut sha = Sha256::engine();

	if outbound_from_broadcaster {
		sha.input(&broadcaster_payment_basepoint.serialize());
		sha.input(&countersignatory_payment_basepoint.serialize());
	} else {
		sha.input(&countersignatory_payment_basepoint.serialize());
		sha.input(&broadcaster_payment_basepoint.serialize());
	}
	let res = Sha256::from_engine(sha).to_byte_array();

	((res[26] as u64) << 5 * 8)
		| ((res[27] as u64) << 4 * 8)
		| ((res[28] as u64) << 3 * 8)
		| ((res[29] as u64) << 2 * 8)
		| ((res[30] as u64) << 1 * 8)
		| ((res[31] as u64) << 0 * 8)
}

#[cfg(test)]
mod tests {
	use super::{ChannelPublicKeys, CounterpartyCommitmentSecrets};
	use crate::chain;
	use crate::ln::chan_utils::{
		get_htlc_redeemscript, get_keyed_anchor_redeemscript,
		get_to_countersigner_keyed_anchor_redeemscript, shared_anchor_script_pubkey,
		BuiltCommitmentTransaction, ChannelTransactionParameters, CommitmentTransaction,
		ClosingTransaction, CounterpartyChannelTransactionParameters, HTLCOutputInCommitment,
		RgbClosingAnchor, RgbClosingOutputs, RgbCommitmentAnchor, TrustedCommitmentTransaction,
		AssetClosingInput, AssetCommitmentInput, COMMITMENT_TX_RGB_OPRET_WEIGHT,
	};
	use crate::ln::rgb::RgbBalanceOutputs;
	use bitcoin::transaction::Transaction;
	use crate::sign::{ChannelSigner, SignerProvider};
	use crate::types::features::ChannelTypeFeatures;
	use crate::types::payment::PaymentHash;
	use crate::util::test_utils;
	use bitcoin::hashes::Hash;
	use bitcoin::hex::FromHex;
	use bitcoin::secp256k1::{self, PublicKey, Secp256k1, SecretKey};
	use bitcoin::PublicKey as BitcoinPublicKey;
	use bitcoin::{CompressedPublicKey, Network, ScriptBuf, Txid};

	#[allow(unused_imports)]
	use crate::prelude::*;

	struct RecordingAnchor {
		commitment: [u8; 32],
		seen: crate::sync::Mutex<Option<(Transaction, RgbBalanceOutputs)>>,
	}

	impl RecordingAnchor {
		fn new(commitment: [u8; 32]) -> Self {
			Self { commitment, seen: crate::sync::Mutex::new(None) }
		}
	}

	impl RgbCommitmentAnchor for RecordingAnchor {
		fn anchor(
			&self, _commitment_number: u64, commitment: &Transaction,
			balances: &RgbBalanceOutputs, _nondust_htlcs: &[HTLCOutputInCommitment],
		) -> Option<[u8; 32]> {
			*self.seen.lock().unwrap() = Some((commitment.clone(), *balances));
			Some(self.commitment)
		}

		fn htlc_anchor(
			&self, _commitment_number: u64, _htlc_transaction: &Transaction,
			_htlc: &HTLCOutputInCommitment,
		) -> Option<[u8; 32]> {
			Some(self.commitment)
		}
	}

	struct TestCommitmentTxBuilder {
		commitment_number: u64,
		per_commitment_point: PublicKey,
		feerate_per_kw: u32,
		channel_parameters: ChannelTransactionParameters,
		counterparty_pubkeys: ChannelPublicKeys,
		secp_ctx: Secp256k1<secp256k1::All>,
	}

	impl TestCommitmentTxBuilder {
		#[rustfmt::skip]
		fn new() -> Self {
			let secp_ctx = Secp256k1::new();
			let seed = [42; 32];
			let network = Network::Testnet;
			let keys_provider = test_utils::TestKeysInterface::new(&seed, network);
			let signer = keys_provider.derive_channel_signer(keys_provider.generate_channel_keys_id(false, 0));
			let counterparty_signer = keys_provider.derive_channel_signer(keys_provider.generate_channel_keys_id(true, 1));
			let per_commitment_secret = SecretKey::from_slice(&<Vec<u8>>::from_hex("1f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100").unwrap()[..]).unwrap();
			let per_commitment_point = PublicKey::from_secret_key(&secp_ctx, &per_commitment_secret);
			let holder_pubkeys = signer.pubkeys(&secp_ctx);
			let counterparty_pubkeys = counterparty_signer.pubkeys(&secp_ctx).clone();
			let channel_parameters = ChannelTransactionParameters {
				holder_pubkeys: holder_pubkeys.clone(),
				holder_selected_contest_delay: 0,
				is_outbound_from_holder: false,
				counterparty_parameters: Some(CounterpartyChannelTransactionParameters { pubkeys: counterparty_pubkeys.clone(), selected_contest_delay: 0 }),
				funding_outpoint: Some(chain::transaction::OutPoint { txid: Txid::all_zeros(), index: 0 }),
				splice_parent_funding_txid: None,
				channel_type_features: ChannelTypeFeatures::only_static_remote_key(),
				channel_value_satoshis: 4000,
			};

			Self {
				commitment_number: 0,
				per_commitment_point,
				feerate_per_kw: 1,
				channel_parameters,
				counterparty_pubkeys,
				secp_ctx,
			}
		}

		#[rustfmt::skip]
		fn build(&self, to_broadcaster_sats: u64, to_countersignatory_sats: u64, nondust_htlcs: Vec<HTLCOutputInCommitment>) -> CommitmentTransaction {
			CommitmentTransaction::new(
				self.commitment_number, &self.per_commitment_point, to_broadcaster_sats, to_countersignatory_sats, self.feerate_per_kw,
				nondust_htlcs, &self.channel_parameters.as_holder_broadcastable(), None, &self.secp_ctx
			)
		}

		#[rustfmt::skip]
		fn build_rgb(&self, to_broadcaster_sats: u64, to_countersignatory_sats: u64, nondust_htlcs: Vec<HTLCOutputInCommitment>, anchor: &dyn RgbCommitmentAnchor) -> CommitmentTransaction {
			CommitmentTransaction::new(
				self.commitment_number, &self.per_commitment_point, to_broadcaster_sats, to_countersignatory_sats, self.feerate_per_kw,
				nondust_htlcs, &self.channel_parameters.as_holder_broadcastable(), Some(anchor), &self.secp_ctx
			)
		}

		fn verify<'a>(
			&self, tx: &'a CommitmentTransaction,
		) -> Result<TrustedCommitmentTransaction<'a>, ()> {
			tx.verify(&self.channel_parameters.as_holder_broadcastable(), &self.secp_ctx)
		}
	}

	struct AnchoringSigner {
		commitment: [u8; 32],
		asked: crate::sync::Mutex<Option<Vec<crate::ln::rgb::RgbOutputAmount>>>,
	}

	impl ChannelSigner for AnchoringSigner {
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
			_preimages: Vec<crate::types::payment::PaymentPreimage>,
		) -> Result<(), ()> {
			unimplemented!()
		}
		fn validate_counterparty_revocation(
			&self, _idx: u64, _secret: &SecretKey,
		) -> Result<(), ()> {
			unimplemented!()
		}
		fn pubkeys(&self, _secp_ctx: &Secp256k1<secp256k1::All>) -> ChannelPublicKeys {
			unimplemented!()
		}
		fn new_funding_pubkey(
			&self, _txid: Txid, _secp_ctx: &Secp256k1<secp256k1::All>,
		) -> PublicKey {
			unimplemented!()
		}
		fn channel_keys_id(&self) -> [u8; 32] {
			[0; 32]
		}
		fn rgb_commitment_anchor(
			&self, request: &crate::ln::rgb::RgbCommitmentRequest<'_>,
		) -> Option<[u8; 32]> {
			*self.asked.lock().unwrap() = Some(request.outputs.to_vec());
			Some(self.commitment)
		}
	}

	#[test]
	fn a_channels_rgb_lands_on_the_outputs_that_hold_its_balances() {
		use crate::ln::rgb::RgbChannelState;
		use crate::ln::channel::ANCHOR_OUTPUT_VALUE_SATOSHI;
		use crate::sign::tx_builder::{RgbCommitmentInput, SpecTxBuilder, TxBuilder};
		use bitcoin::amount::Amount;

		const LOCAL_RGB: u64 = 700;
		const REMOTE_RGB: u64 = 300;
		const COMMITMENT: [u8; 32] = [0xab; 32];

		let mut builder = TestCommitmentTxBuilder::new();
		let mut channel_type = ChannelTypeFeatures::anchors_zero_htlc_fee_and_dependencies();
		channel_type.set_rgb_channel_required();
		builder.channel_parameters.channel_type_features = channel_type;
		builder.channel_parameters.channel_value_satoshis = 10_000;

		let signer = AnchoringSigner { commitment: COMMITMENT, asked: crate::sync::Mutex::new(None) };
		let logger = test_utils::TestLogger::new();
		let (tx, _stats) = SpecTxBuilder {}.build_commitment_transaction(
			true,
			builder.commitment_number,
			&builder.per_commitment_point,
			&builder.channel_parameters,
			&builder.secp_ctx,
			6_000_000,
			Vec::new(),
			builder.feerate_per_kw,
			330,
			Some(RgbCommitmentInput {
				state: RgbChannelState::new(LOCAL_RGB, REMOTE_RGB),
				signer: &signer,
			}),
			&&logger,
		);

		let outputs = &tx.built.transaction.output;
		let opret = outputs.last().expect("a commitment has outputs");
		assert!(opret.script_pubkey.is_op_return(), "the anchor is appended last");
		assert_eq!(&opret.script_pubkey.as_bytes()[2..], &COMMITMENT[..]);

		let asked = signer.asked.lock().unwrap().clone().expect("the signer was asked");
		assert_eq!(asked.len(), 2, "two balances, no HTLCs");
		assert_eq!(asked.iter().map(|o| o.amount).sum::<u64>(), LOCAL_RGB + REMOTE_RGB);
		for placed in &asked {
			let output = &outputs[placed.vout as usize];
			assert!(!output.script_pubkey.is_op_return(), "RGB never sits on the anchor output");
			assert_ne!(
				output.value,
				Amount::from_sat(ANCHOR_OUTPUT_VALUE_SATOSHI),
				"nor on a keyed anchor, which no one can spend to hold it"
			);
		}

		let ours = asked.iter().find(|o| o.amount == LOCAL_RGB).expect("our balance is allocated");
		let theirs =
			asked.iter().find(|o| o.amount == REMOTE_RGB).expect("theirs is allocated too");
		assert!(
			outputs[ours.vout as usize].value > outputs[theirs.vout as usize].value,
			"we hold 6,000,000 msat of a 10,000 sat channel, so our output is the larger one"
		);
	}

	struct RecordingClosingAnchor {
		commitment: Option<[u8; 32]>,
		seen: crate::sync::Mutex<Option<(Transaction, RgbClosingOutputs)>>,
	}

	impl RecordingClosingAnchor {
		fn new(commitment: Option<[u8; 32]>) -> Self {
			Self { commitment, seen: crate::sync::Mutex::new(None) }
		}
	}

	impl RgbClosingAnchor for RecordingClosingAnchor {
		fn anchor(
			&self, closing: &Transaction, outputs: &RgbClosingOutputs,
		) -> Option<[u8; 32]> {
			*self.seen.lock().unwrap() = Some((closing.clone(), *outputs));
			self.commitment
		}
	}

	fn a_closing_outpoint() -> bitcoin::OutPoint {
		bitcoin::OutPoint {
			txid: bitcoin::Txid::from_raw_hash(bitcoin::hashes::Hash::from_byte_array([0x3e; 32])),
			vout: 1,
		}
	}

	#[test]
	fn a_closing_transactions_rgb_opret_is_first_and_the_anchor_never_sees_it() {
		use bitcoin::amount::Amount;
		use bitcoin::constants::WITNESS_SCALE_FACTOR;

		const COMMITMENT: [u8; 32] = [0x71; 32];
		let holder = ScriptBuf::from_bytes([&[0x00u8, 0x14][..], &[0x11; 20][..]].concat());
		let counterparty = ScriptBuf::from_bytes([&[0x00u8, 0x14][..], &[0x22; 20][..]].concat());
		let anchor = RecordingClosingAnchor::new(Some(COMMITMENT));

		let closing = ClosingTransaction::new(
			30_000,
			70_000,
			holder.clone(),
			counterparty.clone(),
			a_closing_outpoint(),
			Some(&anchor),
		);

		let (seen, placed) = anchor.seen.lock().unwrap().clone().expect("the anchor was asked");
		assert_eq!(seen.output.len(), 2);
		assert!(seen.output.iter().all(|o| !o.script_pubkey.is_op_return()));

		let built = closing.trust().built_transaction().clone();
		assert_eq!(built.output.len(), 3);
		assert_eq!(placed.anchor, 0);
		assert_eq!(
			built.output[placed.to_holder.unwrap() as usize].value,
			Amount::from_sat(30_000)
		);
		assert_eq!(
			built.output[placed.to_counterparty.unwrap() as usize].value,
			Amount::from_sat(70_000)
		);

		let opret = built.output.first().unwrap();
		assert!(opret.script_pubkey.is_op_return());
		assert_eq!(opret.value, Amount::ZERO);
		assert_eq!(&opret.script_pubkey.as_bytes()[2..], &COMMITMENT[..]);
		assert!(built.output[1..].iter().all(|o| o.value > Amount::ZERO));
		assert!(built.output[1..].iter().all(|o| !o.script_pubkey.is_op_return()));
		assert_eq!(
			opret.size() as u64 * WITNESS_SCALE_FACTOR as u64,
			COMMITMENT_TX_RGB_OPRET_WEIGHT
		);

		assert_eq!(closing.rgb_commitment(), Some(COMMITMENT));
		closing.verify(a_closing_outpoint()).expect("the rebuild carries the same anchor");

		let bare = ClosingTransaction::new(
			30_000,
			70_000,
			holder,
			counterparty,
			a_closing_outpoint(),
			None,
		);
		assert_eq!(bare.rgb_commitment(), None);
		assert_eq!(bare.trust().built_transaction().output.len(), 2);
		assert_ne!(
			bare.trust().built_transaction().compute_txid(),
			built.compute_txid()
		);
	}

	#[test]
	fn the_two_sides_of_a_close_see_the_same_outputs_with_their_roles_swapped() {
		let a_script = ScriptBuf::from_bytes([&[0x00u8, 0x14][..], &[0x11; 20][..]].concat());
		let b_script = ScriptBuf::from_bytes([&[0x00u8, 0x14][..], &[0x22; 20][..]].concat());

		let from_a = RecordingClosingAnchor::new(Some([0x71; 32]));
		let a = ClosingTransaction::new(
			30_000,
			70_000,
			a_script.clone(),
			b_script.clone(),
			a_closing_outpoint(),
			Some(&from_a),
		);
		let from_b = RecordingClosingAnchor::new(Some([0x71; 32]));
		let b = ClosingTransaction::new(
			70_000,
			30_000,
			b_script,
			a_script,
			a_closing_outpoint(),
			Some(&from_b),
		);

		assert_eq!(
			a.trust().built_transaction().compute_txid(),
			b.trust().built_transaction().compute_txid()
		);

		let (_, a_placed) = from_a.seen.lock().unwrap().clone().unwrap();
		let (_, b_placed) = from_b.seen.lock().unwrap().clone().unwrap();
		assert_eq!(a_placed.to_holder, b_placed.to_counterparty);
		assert_eq!(a_placed.to_counterparty, b_placed.to_holder);
	}

	#[test]
	fn a_trimmed_balance_is_absent_rather_than_reported_at_index_zero() {
		use bitcoin::amount::Amount;

		let holder = ScriptBuf::from_bytes([&[0x00u8, 0x14][..], &[0x11; 20][..]].concat());
		let counterparty = ScriptBuf::from_bytes([&[0x00u8, 0x14][..], &[0x22; 20][..]].concat());
		let anchor = RecordingClosingAnchor::new(Some([0x71; 32]));
		let closing = ClosingTransaction::new(
			0,
			100_000,
			holder,
			counterparty,
			a_closing_outpoint(),
			Some(&anchor),
		);
		let (seen, placed) = anchor.seen.lock().unwrap().clone().unwrap();
		assert_eq!(seen.output.len(), 1);
		assert_eq!(placed.to_holder, None);
		assert_eq!(placed.to_counterparty, Some(1));
		let built = closing.trust().built_transaction();
		assert_eq!(built.output.len(), 2);
		assert_eq!(built.output[1].value, Amount::from_sat(100_000));
	}

	#[test]
	fn an_htlc_anchor_exists_only_where_its_sighash_would_sign_it() {
		use crate::ln::chan_utils::{
			htlc_success_tx_weight, htlc_timeout_tx_weight, rgb_htlc_anchor_applies,
			COMMITMENT_TX_RGB_OPRET_WEIGHT,
		};

		let mut legacy = ChannelTypeFeatures::only_static_remote_key();
		legacy.set_rgb_channel_required();
		assert!(rgb_htlc_anchor_applies(&legacy));

		let mut anchors = ChannelTypeFeatures::anchors_zero_htlc_fee_and_dependencies();
		anchors.set_rgb_channel_required();
		assert!(!rgb_htlc_anchor_applies(&anchors), "an unsigned anchor must not be built");

		assert!(!rgb_htlc_anchor_applies(&ChannelTypeFeatures::only_static_remote_key()));
		assert!(!rgb_htlc_anchor_applies(
			&ChannelTypeFeatures::anchors_zero_htlc_fee_and_dependencies()
		));

		let plain_legacy = ChannelTypeFeatures::only_static_remote_key();
		assert_eq!(
			htlc_success_tx_weight(&legacy),
			htlc_success_tx_weight(&plain_legacy) + COMMITMENT_TX_RGB_OPRET_WEIGHT
		);
		assert_eq!(
			htlc_timeout_tx_weight(&legacy),
			htlc_timeout_tx_weight(&plain_legacy) + COMMITMENT_TX_RGB_OPRET_WEIGHT
		);
		let plain_anchors = ChannelTypeFeatures::anchors_zero_htlc_fee_and_dependencies();
		assert_eq!(htlc_success_tx_weight(&anchors), htlc_success_tx_weight(&plain_anchors));
		assert_eq!(htlc_timeout_tx_weight(&anchors), htlc_timeout_tx_weight(&plain_anchors));
	}

	#[test]
	fn rgb_opret_is_last_and_weighs_172() {
		use crate::ln::chan_utils::{commitment_tx_base_weight, COMMITMENT_TX_RGB_OPRET_WEIGHT};
		use bitcoin::amount::Amount;
		use bitcoin::constants::WITNESS_SCALE_FACTOR;

		const COMMITMENT: [u8; 32] = [0xab; 32];
		let mut builder = TestCommitmentTxBuilder::new();
		let mut channel_type = ChannelTypeFeatures::anchors_zero_htlc_fee_and_dependencies();
		channel_type.set_rgb_channel_required();
		builder.channel_parameters.channel_type_features = channel_type.clone();

		let anchor = RecordingAnchor::new(COMMITMENT);
		let tx = builder.build_rgb(1000, 2000, Vec::new(), &anchor);

		let (seen, balances) = anchor.seen.lock().unwrap().clone().expect("the anchor was asked");
		assert_eq!(seen.output.len(), 4);
		assert!(seen.output.iter().all(|o| !o.script_pubkey.is_op_return()));
		let built = &tx.built.transaction;
		assert_eq!(seen.input, built.input);
		assert_eq!(seen.lock_time, built.lock_time);
		assert_eq!(seen.version, built.version);

		let to_countersignatory = balances.to_countersignatory.expect("2000 sat is above dust");
		let to_broadcaster = balances.to_broadcaster.expect("1000 sat is above dust");
		assert_eq!(seen.output[to_countersignatory as usize].value, Amount::from_sat(2000));
		assert_eq!(seen.output[to_broadcaster as usize].value, Amount::from_sat(1000));

		let outputs = &tx.built.transaction.output;

		assert_eq!(outputs.len(), 5);
		let opret = outputs.last().unwrap();
		assert!(opret.script_pubkey.is_op_return());
		assert_eq!(opret.value, Amount::ZERO);
		assert_eq!(&opret.script_pubkey.as_bytes()[2..], &COMMITMENT[..]);

		assert!(outputs[..outputs.len() - 1].iter().all(|o| o.value > Amount::ZERO));

		assert_eq!(opret.size() as u64 * WITNESS_SCALE_FACTOR as u64, COMMITMENT_TX_RGB_OPRET_WEIGHT);
		let btc_type = ChannelTypeFeatures::anchors_zero_htlc_fee_and_dependencies();
		assert_eq!(
			commitment_tx_base_weight(&channel_type),
			commitment_tx_base_weight(&btc_type) + COMMITMENT_TX_RGB_OPRET_WEIGHT
		);

		builder.verify(&tx).unwrap();

		let other = builder.build_rgb(1000, 2000, Vec::new(), &RecordingAnchor::new([0xcd; 32]));
		assert_ne!(tx.trust().txid(), other.trust().txid());
		assert_ne!(tx, other);
	}

	fn asset_anchor_script() -> ScriptBuf {
		ScriptBuf::from_bytes(vec![0x6a, 0x5d, 0x05, 0x14, 0x01, 0x16, 0x02, 0x00])
	}

	const ASSET_OPEN: crate::ln::msgs::AssetChannelOpen = crate::ln::msgs::AssetChannelOpen {
		protocol: crate::ln::msgs::ASSET_PROTOCOL_RUNES,
		asset_id: [0; 12],
		funding_asset_amount: 0,
		carrier_sat: 354,
	};

	fn asset_channel_type() -> ChannelTypeFeatures {
		let mut channel_type = ChannelTypeFeatures::anchors_zero_fee_commitments();
		channel_type.set_asset_channel_required();
		channel_type
	}

	type SeenCommitment = (Transaction, RgbBalanceOutputs, Vec<HTLCOutputInCommitment>);

	struct AssetSigner {
		anchor: Option<ScriptBuf>,
		commitment: crate::sync::Mutex<Option<SeenCommitment>>,
		closing: crate::sync::Mutex<Option<(Transaction, RgbClosingOutputs)>>,
	}

	impl AssetSigner {
		fn new(anchor: Option<ScriptBuf>) -> Self {
			Self {
				anchor,
				commitment: crate::sync::Mutex::new(None),
				closing: crate::sync::Mutex::new(None),
			}
		}
	}

	impl ChannelSigner for AssetSigner {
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
			_preimages: Vec<crate::types::payment::PaymentPreimage>,
		) -> Result<(), ()> {
			unimplemented!()
		}
		fn validate_counterparty_revocation(
			&self, _idx: u64, _secret: &SecretKey,
		) -> Result<(), ()> {
			unimplemented!()
		}
		fn pubkeys(&self, _secp_ctx: &Secp256k1<secp256k1::All>) -> ChannelPublicKeys {
			unimplemented!()
		}
		fn new_funding_pubkey(
			&self, _txid: Txid, _secp_ctx: &Secp256k1<secp256k1::All>,
		) -> PublicKey {
			unimplemented!()
		}
		fn channel_keys_id(&self) -> [u8; 32] {
			[0; 32]
		}
		fn asset_commitment_anchor(
			&self, request: &crate::ln::chan_utils::AssetCommitmentRequest<'_>,
		) -> Option<ScriptBuf> {
			*self.commitment.lock().unwrap() = Some((
				request.commitment.clone(),
				*request.balances,
				request.nondust_htlcs.to_vec(),
			));
			self.anchor.clone()
		}
		fn asset_closing_anchor(
			&self, request: &crate::ln::chan_utils::AssetClosingRequest<'_>,
		) -> Option<ScriptBuf> {
			*self.closing.lock().unwrap() = Some((request.closing.clone(), *request.outputs));
			self.anchor.clone()
		}
	}

	impl TestCommitmentTxBuilder {
		#[rustfmt::skip]
		fn build_asset(&self, to_broadcaster_sats: u64, to_countersignatory_sats: u64, nondust_htlcs: Vec<HTLCOutputInCommitment>, signer: &dyn ChannelSigner) -> CommitmentTransaction {
			CommitmentTransaction::new_anchored(
				self.commitment_number, &self.per_commitment_point, to_broadcaster_sats, to_countersignatory_sats, self.feerate_per_kw,
				nondust_htlcs, &self.channel_parameters.as_holder_broadcastable(), None, Some(AssetCommitmentInput { signer, asset_open: &ASSET_OPEN, broadcaster_amount: 0, countersignatory_amount: 0 }), &self.secp_ctx
			)
		}
	}

	fn asset_builder() -> TestCommitmentTxBuilder {
		let mut builder = TestCommitmentTxBuilder::new();
		builder.channel_parameters.channel_type_features = asset_channel_type();
		builder.feerate_per_kw = 0;
		builder
	}

	fn asset_htlc(asset_amount: u64) -> HTLCOutputInCommitment {
		HTLCOutputInCommitment {
			offered: true,
			amount_msat: 546_000,
			cltv_expiry: 100,
			payment_hash: PaymentHash([3; 32]),
			transaction_output_index: None,
			rgb_amount: None,
			asset_amount: Some(asset_amount),
		}
	}

	#[test]
	fn an_asset_channels_anchor_is_last_and_reproduced() {
		use crate::ln::chan_utils::commitment_tx_base_weight;
		use crate::util::ser::{Readable, Writeable};
		use bitcoin::amount::Amount;

		let builder = asset_builder();
		let signer = AssetSigner::new(Some(asset_anchor_script()));
		let tx = builder.build_asset(1000, 2000, vec![asset_htlc(70)], &signer);
		let outputs = &tx.built.transaction.output;

		assert_eq!(outputs.len(), 5);
		assert_eq!(outputs[0].script_pubkey, shared_anchor_script_pubkey());
		let anchor = outputs.last().unwrap();
		assert_eq!(anchor.script_pubkey, asset_anchor_script());
		assert_eq!(anchor.value, Amount::ZERO);
		assert_eq!(tx.asset_anchor(), Some(&asset_anchor_script()));

		let (seen, balances, htlcs) =
			signer.commitment.lock().unwrap().clone().expect("the signer was asked");
		assert_eq!(seen.output[..], outputs[..outputs.len() - 1]);
		assert_eq!(seen.input, tx.built.transaction.input);
		assert_eq!(seen.lock_time, tx.built.transaction.lock_time);
		assert_eq!(seen.version, tx.built.transaction.version);
		let to_broadcaster = balances.to_broadcaster.expect("1000 sat is above dust");
		let to_countersignatory = balances.to_countersignatory.expect("2000 sat is above dust");
		assert_eq!(seen.output[to_broadcaster as usize].value, Amount::from_sat(1000));
		assert_eq!(seen.output[to_countersignatory as usize].value, Amount::from_sat(2000));
		assert_eq!(htlcs.len(), 1);
		assert_eq!(htlcs[0].transaction_output_index, Some(1));
		assert_eq!(htlcs[0].asset_amount, Some(70));

		assert_eq!(tx.rgb_htlc_anchor(0), None);
		assert_eq!(
			commitment_tx_base_weight(&asset_channel_type()),
			commitment_tx_base_weight(&ChannelTypeFeatures::anchors_zero_fee_commitments())
		);

		*signer.commitment.lock().unwrap() = None;
		builder.verify(&tx).unwrap();
		assert!(signer.commitment.lock().unwrap().is_none(), "a rebuild reproduces");

		let read = CommitmentTransaction::read(&mut crate::io::Cursor::new(tx.encode())).unwrap();
		assert_eq!(read, tx);
		builder.verify(&read).unwrap();
	}

	#[test]
	fn equal_asset_htlcs_are_ordered_by_asset_amount() {
		let builder = asset_builder();
		let signer = AssetSigner::new(Some(asset_anchor_script()));
		let forward = builder.build_asset(1000, 1000, vec![asset_htlc(9), asset_htlc(4)], &signer);
		let backward = builder.build_asset(1000, 1000, vec![asset_htlc(4), asset_htlc(9)], &signer);
		assert_eq!(forward.trust().txid(), backward.trust().txid());
		assert_eq!(forward, backward);
		let amounts: Vec<_> =
			forward.nondust_htlcs().iter().map(|htlc| htlc.asset_amount).collect();
		assert_eq!(amounts, vec![Some(4), Some(9)]);
		let indices: Vec<_> =
			forward.nondust_htlcs().iter().map(|htlc| htlc.transaction_output_index).collect();
		assert!(indices[0] < indices[1]);

		builder.verify(&forward).unwrap();
		let mut swapped = forward.clone();
		swapped.nondust_htlcs[0].asset_amount = Some(9);
		swapped.nondust_htlcs[1].asset_amount = Some(4);
		assert!(builder.verify(&swapped).is_err());
	}

	#[test]
	fn an_asset_channels_close_is_anchored_last_and_pays_for_its_script() {
		use crate::ln::chan_utils::build_asset_anchor_output;
		use bitcoin::amount::Amount;

		let funding_outpoint = bitcoin::OutPoint { txid: Txid::all_zeros(), vout: 0 };
		let holder_script = ScriptBuf::new_p2wpkh(&bitcoin::WPubkeyHash::all_zeros());
		let counterparty_script =
			ScriptBuf::new_p2wpkh(&bitcoin::WPubkeyHash::from_byte_array([1; 20]));
		let signer = AssetSigner::new(Some(asset_anchor_script()));
		let closing = ClosingTransaction::new_anchored(
			1000,
			2000,
			holder_script.clone(),
			counterparty_script.clone(),
			funding_outpoint,
			None,
			Some(AssetClosingInput {
				signer: &signer,
				asset_open: &ASSET_OPEN,
				holder_amount: 0,
				counterparty_amount: 0,
			}),
		);
		let built = closing.trust().built_transaction().clone();

		assert_eq!(built.output.len(), 3);
		let anchor = built.output.last().unwrap();
		assert_eq!(anchor.script_pubkey, asset_anchor_script());
		assert_eq!(anchor.value, Amount::ZERO);
		assert_eq!(closing.asset_anchor(), Some(&asset_anchor_script()));
		assert_eq!(closing.rgb_commitment(), None);

		let (seen, placed) = signer.closing.lock().unwrap().clone().expect("the signer was asked");
		assert_eq!(seen.output[..], built.output[..2]);
		assert_eq!(placed.anchor, 2);
		assert_eq!(built.output[placed.to_holder.unwrap() as usize].script_pubkey, holder_script);
		assert_eq!(
			built.output[placed.to_counterparty.unwrap() as usize].script_pubkey,
			counterparty_script
		);

		assert!(closing.verify(funding_outpoint).is_ok());

		let bare = ClosingTransaction::new(
			1000,
			2000,
			holder_script,
			counterparty_script,
			funding_outpoint,
			None,
		);
		let added = built.weight().to_wu() - bare.trust().built_transaction().weight().to_wu();
		assert_eq!(added, build_asset_anchor_output(&asset_anchor_script()).size() as u64 * 4);
		assert_eq!(added, (8 + 1 + asset_anchor_script().len() as u64) * 4);
	}

	#[test]
	fn an_asset_channel_refuses_what_its_signer_cannot_anchor() {
		use crate::ln::chan_utils::HolderCommitmentTransaction;
		use crate::sign::ecdsa::EcdsaChannelSigner;

		let builder = asset_builder();
		let refusing = AssetSigner::new(None);
		let unanchored = builder.build_asset(1000, 2000, Vec::new(), &refusing);
		assert!(refusing.commitment.lock().unwrap().is_some(), "the signer was asked");
		assert_eq!(unanchored.asset_anchor(), None);
		assert_eq!(unanchored.built.transaction.output.len(), 3, "P2A and the two balances");

		let keys = crate::sign::KeysManager::new(&[42; 32], 42, 42, true);
		let signer = keys.derive_channel_signer(keys.generate_channel_keys_id(false, 0));
		let secp_ctx = &builder.secp_ctx;
		let params = &builder.channel_parameters;
		assert!(signer
			.sign_counterparty_commitment(params, &unanchored, Vec::new(), Vec::new(), secp_ctx)
			.is_err());
		let dummy_sig = crate::crypto::utils::sign(
			secp_ctx,
			&secp256k1::Message::from_digest([42; 32]),
			&SecretKey::from_slice(&[42; 32]).unwrap(),
		);
		let funding_key = params.holder_pubkeys.funding_pubkey;
		let holder = HolderCommitmentTransaction::new(
			unanchored,
			dummy_sig,
			Vec::new(),
			&funding_key,
			&funding_key,
		);
		assert!(signer.sign_holder_commitment(params, &holder, secp_ctx).is_err());

		let anchoring = AssetSigner::new(Some(asset_anchor_script()));
		let anchored = builder.build_asset(1000, 2000, Vec::new(), &anchoring);
		assert!(signer
			.sign_counterparty_commitment(params, &anchored, Vec::new(), Vec::new(), secp_ctx)
			.is_ok());

		let closing = ClosingTransaction::new_anchored(
			1000,
			2000,
			ScriptBuf::new(),
			ScriptBuf::new(),
			bitcoin::OutPoint::null(),
			None,
			Some(AssetClosingInput {
				signer: &refusing,
				asset_open: &ASSET_OPEN,
				holder_amount: 0,
				counterparty_amount: 0,
			}),
		);
		assert!(refusing.closing.lock().unwrap().is_some(), "the signer was asked");
		assert_eq!(closing.asset_anchor(), None);
	}

	fn htlc_fixture(
		channel_type: ChannelTypeFeatures, holder_broadcasts: bool,
	) -> (TestCommitmentTxBuilder, crate::sign::InMemorySigner, CommitmentTransaction) {
		let keys = crate::sign::KeysManager::new(&[42; 32], 42, 42, true);
		let signer = keys.derive_channel_signer(keys.generate_channel_keys_id(false, 0));
		let mut builder = TestCommitmentTxBuilder::new();
		builder.feerate_per_kw = 0;
		let params = &mut builder.channel_parameters;
		params.channel_type_features = channel_type.clone();
		params.holder_pubkeys = signer.pubkeys(&builder.secp_ctx);
		params.holder_selected_contest_delay = 144;
		params.counterparty_parameters.as_mut().unwrap().selected_contest_delay = 144;
		params.channel_value_satoshis = 10_000;

		let asset_amount = channel_type.supports_asset_channel().then_some(70);
		let htlc = |offered: bool, amount_msat: u64| HTLCOutputInCommitment {
			offered,
			amount_msat,
			cltv_expiry: 500,
			payment_hash: PaymentHash([3; 32]),
			transaction_output_index: None,
			rgb_amount: None,
			asset_amount,
		};
		let anchoring = AssetSigner::new(Some(asset_anchor_script()));
		let asset = channel_type.supports_asset_channel().then(|| AssetCommitmentInput {
			signer: &anchoring,
			asset_open: &ASSET_OPEN,
			broadcaster_amount: 0,
			countersignatory_amount: 0,
		});
		let tx = {
			let params = &builder.channel_parameters;
			let directed = if holder_broadcasts {
				params.as_holder_broadcastable()
			} else {
				params.as_counterparty_broadcastable()
			};
			CommitmentTransaction::new_anchored(
				0,
				&builder.per_commitment_point,
				1000,
				2000,
				0,
				vec![htlc(true, 2_000_000), htlc(false, 3_000_000)],
				&directed,
				None,
				asset,
				&builder.secp_ctx,
			)
		};
		(builder, signer, tx)
	}

	fn htlc_tx_of(
		tx: &CommitmentTransaction, htlc: &HTLCOutputInCommitment,
		channel_type: &ChannelTypeFeatures,
	) -> (Transaction, ScriptBuf) {
		use crate::ln::chan_utils::build_htlc_transaction;

		let trusted = tx.trust();
		let keys = trusted.keys();
		let htlc_tx = build_htlc_transaction(
			&trusted.txid(),
			0,
			144,
			htlc,
			channel_type,
			&keys.broadcaster_delayed_payment_key,
			&keys.revocation_key,
			None,
		);
		(htlc_tx, get_htlc_redeemscript(htlc, channel_type, keys))
	}

	fn htlc_sighash(
		htlc_tx: &Transaction, htlc: &HTLCOutputInCommitment, script: &ScriptBuf,
		sighash_type: bitcoin::sighash::EcdsaSighashType,
	) -> secp256k1::Message {
		let sighash = bitcoin::sighash::SighashCache::new(htlc_tx)
			.p2wsh_signature_hash(0, script, htlc.to_bitcoin_amount(), sighash_type)
			.unwrap();
		secp256k1::Message::from_digest(sighash.to_byte_array())
	}

	#[test]
	fn an_asset_channels_htlc_transactions_are_v3_zero_fee_and_end_in_a_p2a() {
		use crate::ln::chan_utils::get_revokeable_redeemscript;
		use bitcoin::amount::Amount;
		use bitcoin::transaction::Version;

		let channel_type = asset_channel_type();
		for holder_broadcasts in [true, false] {
			let (_, _, tx) = htlc_fixture(channel_type.clone(), holder_broadcasts);
			let trusted = tx.trust();
			let keys = trusted.keys();
			assert!(tx.nondust_htlcs().iter().any(|htlc| htlc.offered), "an HTLC-timeout");
			assert!(tx.nondust_htlcs().iter().any(|htlc| !htlc.offered), "an HTLC-success");
			for htlc in tx.nondust_htlcs() {
				let (htlc_tx, _) = htlc_tx_of(&tx, htlc, &channel_type);
				assert_eq!(htlc_tx.version, Version::non_standard(3));
				let lock_time = if htlc.offered { htlc.cltv_expiry } else { 0 };
				assert_eq!(htlc_tx.lock_time.to_consensus_u32(), lock_time);
				assert_eq!(htlc_tx.input.len(), 1);
				let vout = htlc.transaction_output_index.unwrap();
				assert_eq!(
					htlc_tx.input[0].previous_output,
					bitcoin::OutPoint { txid: trusted.txid(), vout }
				);

				let payout = get_revokeable_redeemscript(
					&keys.revocation_key,
					144,
					&keys.broadcaster_delayed_payment_key,
				);
				assert_eq!(htlc_tx.output.len(), 2);
				assert_eq!(htlc_tx.output[0].script_pubkey, payout.to_p2wsh());
				assert_eq!(htlc_tx.output[0].value, htlc.to_bitcoin_amount());
				assert_eq!(htlc_tx.output[1].script_pubkey, shared_anchor_script_pubkey());
				assert_eq!(htlc_tx.output[1].value, Amount::ZERO);

				assert!(htlc_tx.output.iter().all(|output| !output.script_pubkey.is_op_return()));
			}
		}
	}

	#[test]
	fn an_asset_channels_htlc_signatures_are_sighash_all() {
		use crate::ln::chan_utils::{build_htlc_input_witness, htlc_tx_sighash_type};
		use crate::sign::ecdsa::EcdsaChannelSigner;
		use bitcoin::sighash::EcdsaSighashType;

		let channel_type = asset_channel_type();
		assert_eq!(htlc_tx_sighash_type(&channel_type), EcdsaSighashType::All);

		let (builder, signer, tx) = htlc_fixture(channel_type.clone(), false);
		let secp_ctx = &builder.secp_ctx;
		let params = &builder.channel_parameters;
		let (_, htlc_sigs) = signer
			.sign_counterparty_commitment(params, &tx, Vec::new(), Vec::new(), secp_ctx)
			.unwrap();
		assert_eq!(htlc_sigs.len(), 2);
		let signer_key = tx.trust().keys().countersignatory_htlc_key.to_public_key();
		for (htlc, sig) in tx.nondust_htlcs().iter().zip(htlc_sigs.iter()) {
			let (htlc_tx, script) = htlc_tx_of(&tx, htlc, &channel_type);
			let all = htlc_sighash(&htlc_tx, htlc, &script, EcdsaSighashType::All);
			assert!(secp_ctx.verify_ecdsa(&all, sig, &signer_key).is_ok());
			let single =
				htlc_sighash(&htlc_tx, htlc, &script, EcdsaSighashType::SinglePlusAnyoneCanPay);
			assert!(secp_ctx.verify_ecdsa(&single, sig, &signer_key).is_err());

			let witness = build_htlc_input_witness(sig, sig, &None, &script, &channel_type);
			assert_eq!(witness.nth(1).unwrap().last(), Some(&(EcdsaSighashType::All as u8)));
			assert_eq!(witness.nth(2).unwrap().last(), Some(&(EcdsaSighashType::All as u8)));
		}
	}

	#[test]
	fn an_asset_channel_refuses_single_acp_and_a_redirected_second_stage() {
		use crate::crypto::utils::sign;
		use crate::ln::chan_utils::{derive_private_key, htlc_tx_sighash_type};
		use crate::sign::ecdsa::EcdsaChannelSigner;
		use crate::sign::{ChannelDerivationParameters, HTLCDescriptor};
		use bitcoin::amount::Amount;
		use bitcoin::sighash::EcdsaSighashType;
		use bitcoin::TxOut;

		let channel_type = asset_channel_type();
		let (builder, signer, tx) = htlc_fixture(channel_type.clone(), false);
		let secp_ctx = &builder.secp_ctx;
		let keys = tx.trust().keys();
		let htlc_key =
			derive_private_key(secp_ctx, &keys.per_commitment_point, &signer.htlc_base_key);
		let htlc_pubkey = keys.countersignatory_htlc_key.to_public_key();
		assert_eq!(PublicKey::from_secret_key(secp_ctx, &htlc_key), htlc_pubkey);
		let htlc = &tx.nondust_htlcs()[0];
		let (htlc_tx, script) = htlc_tx_of(&tx, htlc, &channel_type);
		let accepted = |htlc_tx: &Transaction, sig: &secp256k1::ecdsa::Signature| {
			let sighash = htlc_sighash(htlc_tx, htlc, &script, htlc_tx_sighash_type(&channel_type));
			secp_ctx.verify_ecdsa(&sighash, sig, &htlc_pubkey).is_ok()
		};
		let single_acp = EcdsaSighashType::SinglePlusAnyoneCanPay;

		let single = sign(secp_ctx, &htlc_sighash(&htlc_tx, htlc, &script, single_acp), &htlc_key);
		assert!(!accepted(&htlc_tx, &single));
		let all = sign(
			secp_ctx,
			&htlc_sighash(&htlc_tx, htlc, &script, EcdsaSighashType::All),
			&htlc_key,
		);
		assert!(accepted(&htlc_tx, &all));

		let mut redirected = htlc_tx.clone();
		redirected.output.push(TxOut { script_pubkey: asset_anchor_script(), value: Amount::ZERO });
		assert!(!accepted(&redirected, &all));
		let still_single = htlc_sighash(&redirected, htlc, &script, single_acp);
		assert!(secp_ctx.verify_ecdsa(&still_single, &single, &htlc_pubkey).is_ok());

		let (builder, signer, tx) = htlc_fixture(channel_type.clone(), true);
		let secp_ctx = &builder.secp_ctx;
		let trusted = tx.trust();
		let htlc = &tx.nondust_htlcs()[0];
		let (htlc_tx, _) = htlc_tx_of(&tx, htlc, &channel_type);
		let descriptor = HTLCDescriptor {
			channel_derivation_parameters: ChannelDerivationParameters {
				value_satoshis: builder.channel_parameters.channel_value_satoshis,
				keys_id: signer.channel_keys_id(),
				transaction_parameters: builder.channel_parameters.clone(),
			},
			commitment_txid: trusted.txid(),
			per_commitment_number: trusted.commitment_number(),
			per_commitment_point: trusted.per_commitment_point(),
			feerate_per_kw: 0,
			htlc: htlc.clone(),
			preimage: None,
			counterparty_sig: all,
			rgb_htlc_anchor: None,
		};
		let signs = |htlc_tx: &Transaction, input: usize| {
			signer.sign_holder_htlc_transaction(htlc_tx, input, &descriptor, secp_ctx).is_ok()
		};
		assert!(signs(&htlc_tx, 0));
		let mut redirected = htlc_tx.clone();
		redirected.output.push(TxOut { script_pubkey: asset_anchor_script(), value: Amount::ZERO });
		assert!(!signs(&redirected, 0));
		let mut without_p2a = htlc_tx.clone();
		without_p2a.output.pop();
		assert!(!signs(&without_p2a, 0));
		let mut paying_a_fee = htlc_tx.clone();
		paying_a_fee.output[0].value = paying_a_fee.output[0].value - Amount::from_sat(100);
		assert!(!signs(&paying_a_fee, 0));
		let mut aggregated = htlc_tx.clone();
		aggregated.input.insert(0, htlc_tx.input[0].clone());
		assert!(!signs(&aggregated, 1));
	}

	#[test]
	fn a_zero_fee_commitment_channel_keeps_single_acp_htlc_transactions() {
		use crate::ln::chan_utils::{build_htlc_input_witness, htlc_tx_sighash_type};
		use crate::sign::ecdsa::EcdsaChannelSigner;
		use bitcoin::sighash::EcdsaSighashType;
		use bitcoin::transaction::Version;

		let single_acp = EcdsaSighashType::SinglePlusAnyoneCanPay;
		let channel_type = ChannelTypeFeatures::anchors_zero_fee_commitments();
		assert_eq!(htlc_tx_sighash_type(&channel_type), single_acp);
		let anchors = ChannelTypeFeatures::anchors_zero_htlc_fee_and_dependencies();
		assert_eq!(htlc_tx_sighash_type(&anchors), single_acp);
		let legacy = ChannelTypeFeatures::only_static_remote_key();
		assert_eq!(htlc_tx_sighash_type(&legacy), EcdsaSighashType::All);
		let mut rgb = anchors.clone();
		rgb.set_rgb_channel_required();
		assert_eq!(htlc_tx_sighash_type(&rgb), single_acp);

		let (builder, signer, tx) = htlc_fixture(channel_type.clone(), false);
		let secp_ctx = &builder.secp_ctx;
		let params = &builder.channel_parameters;
		let (_, htlc_sigs) = signer
			.sign_counterparty_commitment(params, &tx, Vec::new(), Vec::new(), secp_ctx)
			.unwrap();
		let signer_key = tx.trust().keys().countersignatory_htlc_key.to_public_key();
		for (htlc, sig) in tx.nondust_htlcs().iter().zip(htlc_sigs.iter()) {
			let (htlc_tx, script) = htlc_tx_of(&tx, htlc, &channel_type);
			assert_eq!(htlc_tx.version, Version::non_standard(3));
			assert_eq!(htlc_tx.output.len(), 1, "the payout alone, no P2A");
			assert_eq!(htlc_tx.output[0].value, htlc.to_bitcoin_amount());
			let single = htlc_sighash(&htlc_tx, htlc, &script, single_acp);
			assert!(secp_ctx.verify_ecdsa(&single, sig, &signer_key).is_ok());
			let all = htlc_sighash(&htlc_tx, htlc, &script, EcdsaSighashType::All);
			assert!(secp_ctx.verify_ecdsa(&all, sig, &signer_key).is_err());
			let witness = build_htlc_input_witness(sig, sig, &None, &script, &channel_type);
			assert_eq!(witness.nth(1).unwrap().last(), Some(&(single_acp as u8)));
		}
	}

	#[test]
	#[rustfmt::skip]
	fn test_anchors() {
		let mut builder = TestCommitmentTxBuilder::new();

		// Generate broadcaster and counterparty outputs
		let tx = builder.build(1000, 2000, Vec::new());
		assert_eq!(tx.built.transaction.output.len(), 2);
		assert_eq!(tx.built.transaction.output[1].script_pubkey, bitcoin::address::Address::p2wpkh(&CompressedPublicKey(builder.counterparty_pubkeys.payment_point), Network::Testnet).script_pubkey());

		// Generate broadcaster and counterparty outputs as well as two anchors
		builder.channel_parameters.channel_type_features = ChannelTypeFeatures::anchors_zero_htlc_fee_and_dependencies();
		let tx = builder.build(1000, 2000, Vec::new());
		assert_eq!(tx.built.transaction.output.len(), 4);
		assert_eq!(tx.built.transaction.output[3].script_pubkey, get_to_countersigner_keyed_anchor_redeemscript(&builder.counterparty_pubkeys.payment_point).to_p2wsh());
		assert_eq!(tx.built.transaction.output[0].script_pubkey, get_keyed_anchor_redeemscript(&builder.channel_parameters.holder_pubkeys.funding_pubkey).to_p2wsh());
		assert_eq!(tx.built.transaction.output[0].value.to_sat(), 330);
		assert_eq!(tx.built.transaction.output[1].script_pubkey, get_keyed_anchor_redeemscript(&builder.counterparty_pubkeys.funding_pubkey).to_p2wsh());
		assert_eq!(tx.built.transaction.output[1].value.to_sat(), 330);

		// Generate broadcaster output and anchor
		let tx = builder.build(3000, 0, Vec::new());
		assert_eq!(tx.built.transaction.output.len(), 2);
		assert_eq!(tx.built.transaction.output[0].script_pubkey, get_keyed_anchor_redeemscript(&builder.channel_parameters.holder_pubkeys.funding_pubkey).to_p2wsh());
		assert_eq!(tx.built.transaction.output[0].value.to_sat(), 330);

		// Generate counterparty output and anchor
		let tx = builder.build(0, 3000, Vec::new());
		assert_eq!(tx.built.transaction.output.len(), 2);
		assert_eq!(tx.built.transaction.output[0].script_pubkey, get_keyed_anchor_redeemscript(&builder.counterparty_pubkeys.funding_pubkey).to_p2wsh());
		assert_eq!(tx.built.transaction.output[0].value.to_sat(), 330);

		// Generate broadcaster and counterparty outputs as well as a single anchor
		builder.channel_parameters.channel_type_features = ChannelTypeFeatures::anchors_zero_fee_commitments();
		let tx = builder.build(1000, 2000, Vec::new());
		assert_eq!(tx.built.transaction.output.len(), 3);
		assert_eq!(tx.built.transaction.output[2].script_pubkey, bitcoin::address::Address::p2wpkh(&CompressedPublicKey(builder.counterparty_pubkeys.payment_point), Network::Testnet).script_pubkey());
		assert_eq!(tx.built.transaction.output[0].script_pubkey, shared_anchor_script_pubkey());
		assert_eq!(tx.built.transaction.output[0].value.to_sat(), 240); // remember total channel value is 4000sat

		// Generate broadcaster output and anchor
		let tx = builder.build(3000, 0, Vec::new());
		assert_eq!(tx.built.transaction.output.len(), 2);
		assert_eq!(tx.built.transaction.output[0].script_pubkey, shared_anchor_script_pubkey());
		assert_eq!(tx.built.transaction.output[0].value.to_sat(), 240); // remember total channel value is 4000sat

		// Generate counterparty output and anchor
		let tx = builder.build(0, 3000, Vec::new());
		assert_eq!(tx.built.transaction.output.len(), 2);
		assert_eq!(tx.built.transaction.output[0].script_pubkey, shared_anchor_script_pubkey());
		assert_eq!(tx.built.transaction.output[0].value.to_sat(), 240); // remember total channel value is 4000sat

		let received_htlc = HTLCOutputInCommitment {
			offered: false,
			amount_msat: 400000,
			cltv_expiry: 100,
			payment_hash: PaymentHash([42; 32]),
			transaction_output_index: None,
			rgb_amount: None,
			asset_amount: None,
		};

		let offered_htlc = HTLCOutputInCommitment {
			offered: true,
			amount_msat: 600000,
			cltv_expiry: 100,
			payment_hash: PaymentHash([43; 32]),
			transaction_output_index: None,
			rgb_amount: None,
			asset_amount: None,
		};

		// Generate broadcaster output and received and offered HTLC outputs, w/o anchors
		builder.channel_parameters.channel_type_features = ChannelTypeFeatures::only_static_remote_key();
		let tx = builder.build(3000, 0, vec![received_htlc.clone(), offered_htlc.clone()]);
		let keys = tx.trust().keys();
		assert_eq!(tx.built.transaction.output.len(), 3);
		assert_eq!(tx.built.transaction.output[0].script_pubkey, get_htlc_redeemscript(&received_htlc, &ChannelTypeFeatures::only_static_remote_key(), &keys).to_p2wsh());
		assert_eq!(tx.built.transaction.output[1].script_pubkey, get_htlc_redeemscript(&offered_htlc, &ChannelTypeFeatures::only_static_remote_key(), &keys).to_p2wsh());
		assert_eq!(get_htlc_redeemscript(&received_htlc, &ChannelTypeFeatures::only_static_remote_key(), &keys).to_p2wsh().to_hex_string(),
				   "0020e43a7c068553003fe68fcae424fb7b28ec5ce48cd8b6744b3945631389bad2fb");
		assert_eq!(get_htlc_redeemscript(&offered_htlc, &ChannelTypeFeatures::only_static_remote_key(), &keys).to_p2wsh().to_hex_string(),
				   "0020215d61bba56b19e9eadb6107f5a85d7f99c40f65992443f69229c290165bc00d");

		// Generate broadcaster output and received and offered HTLC outputs, with keyed anchors
		builder.channel_parameters.channel_type_features = ChannelTypeFeatures::anchors_zero_htlc_fee_and_dependencies();
		let tx = builder.build(3000, 0, vec![received_htlc.clone(), offered_htlc.clone()]);
		assert_eq!(tx.built.transaction.output.len(), 5);
		assert_eq!(tx.built.transaction.output[0].script_pubkey, get_keyed_anchor_redeemscript(&builder.channel_parameters.holder_pubkeys.funding_pubkey).to_p2wsh());
		assert_eq!(tx.built.transaction.output[0].value.to_sat(), 330);
		assert_eq!(tx.built.transaction.output[1].script_pubkey, get_keyed_anchor_redeemscript(&builder.counterparty_pubkeys.funding_pubkey).to_p2wsh());
		assert_eq!(tx.built.transaction.output[1].value.to_sat(), 330);
		assert_eq!(tx.built.transaction.output[2].script_pubkey, get_htlc_redeemscript(&received_htlc, &ChannelTypeFeatures::anchors_zero_htlc_fee_and_dependencies(), &keys).to_p2wsh());
		assert_eq!(tx.built.transaction.output[3].script_pubkey, get_htlc_redeemscript(&offered_htlc, &ChannelTypeFeatures::anchors_zero_htlc_fee_and_dependencies(), &keys).to_p2wsh());
		assert_eq!(get_htlc_redeemscript(&received_htlc, &ChannelTypeFeatures::anchors_zero_htlc_fee_and_dependencies(), &keys).to_p2wsh().to_hex_string(),
				   "0020b70d0649c72b38756885c7a30908d912a7898dd5d79457a7280b8e9a20f3f2bc");
		assert_eq!(get_htlc_redeemscript(&offered_htlc, &ChannelTypeFeatures::anchors_zero_htlc_fee_and_dependencies(), &keys).to_p2wsh().to_hex_string(),
				   "002087a3faeb1950a469c0e2db4a79b093a41b9526e5a6fc6ef5cb949bde3be379c7");

		// Generate broadcaster output and received and offered HTLC outputs, with P2A anchors
		builder.channel_parameters.channel_type_features = ChannelTypeFeatures::anchors_zero_fee_commitments();
		let tx = builder.build(3000, 0, vec![received_htlc.clone(), offered_htlc.clone()]);
		assert_eq!(tx.built.transaction.output.len(), 4);
		assert_eq!(tx.built.transaction.output[0].script_pubkey, shared_anchor_script_pubkey());
		assert_eq!(tx.built.transaction.output[0].value.to_sat(), 0);
		assert_eq!(tx.built.transaction.output[1].script_pubkey, get_htlc_redeemscript(&received_htlc, &ChannelTypeFeatures::anchors_zero_fee_commitments(), &keys).to_p2wsh());
		assert_eq!(tx.built.transaction.output[2].script_pubkey, get_htlc_redeemscript(&offered_htlc, &ChannelTypeFeatures::anchors_zero_fee_commitments(), &keys).to_p2wsh());
		assert_eq!(get_htlc_redeemscript(&received_htlc, &ChannelTypeFeatures::anchors_zero_fee_commitments(), &keys).to_p2wsh().to_hex_string(),
				   "0020e43a7c068553003fe68fcae424fb7b28ec5ce48cd8b6744b3945631389bad2fb");
		assert_eq!(get_htlc_redeemscript(&offered_htlc, &ChannelTypeFeatures::anchors_zero_fee_commitments(), &keys).to_p2wsh().to_hex_string(),
				   "0020215d61bba56b19e9eadb6107f5a85d7f99c40f65992443f69229c290165bc00d");
	}

	#[test]
	fn test_finding_revokeable_output_index() {
		let builder = TestCommitmentTxBuilder::new();

		// Revokeable output present
		let tx = builder.build(1000, 2000, Vec::new());
		assert_eq!(tx.built.transaction.output.len(), 2);
		assert_eq!(tx.trust().revokeable_output_index(), Some(0));

		// Revokeable output present (but to_broadcaster_delay missing)
		let tx = CommitmentTransaction { to_broadcaster_delay: None, ..tx };
		assert_eq!(tx.built.transaction.output.len(), 2);
		assert_eq!(tx.trust().revokeable_output_index(), None);

		// Revokeable output not present (our balance is dust)
		let tx = builder.build(0, 2000, Vec::new());
		assert_eq!(tx.built.transaction.output.len(), 1);
		assert_eq!(tx.trust().revokeable_output_index(), None);
	}

	#[test]
	#[rustfmt::skip]
	fn test_building_to_local_justice_tx() {
		let builder = TestCommitmentTxBuilder::new();

		// Revokeable output not present (our balance is dust)
		let tx = builder.build(0, 2000, Vec::new());
		assert_eq!(tx.built.transaction.output.len(), 1);
		assert!(tx.trust().build_to_local_justice_tx(253, ScriptBuf::new()).is_err());

		// Revokeable output present
		let tx = builder.build(1000, 2000, Vec::new());
		assert_eq!(tx.built.transaction.output.len(), 2);

		// Too high feerate
		assert!(tx.trust().build_to_local_justice_tx(100_000, ScriptBuf::new()).is_err());

		// Generate a random public key for destination script
		let secret_key = SecretKey::from_slice(
			&<Vec<u8>>::from_hex("1f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100")
			.unwrap()[..]).unwrap();
		let pubkey_hash = BitcoinPublicKey::new(
			PublicKey::from_secret_key(&Secp256k1::new(), &secret_key)).wpubkey_hash().unwrap();
		let destination_script = ScriptBuf::new_p2wpkh(&pubkey_hash);

		let justice_tx = tx.trust().build_to_local_justice_tx(253, destination_script.clone()).unwrap();
		assert_eq!(justice_tx.input.len(), 1);
		assert_eq!(justice_tx.input[0].previous_output.txid, tx.built.transaction.compute_txid());
		assert_eq!(justice_tx.input[0].previous_output.vout, tx.trust().revokeable_output_index().unwrap() as u32);
		assert!(justice_tx.input[0].sequence.is_rbf());

		assert_eq!(justice_tx.output.len(), 1);
		assert!(justice_tx.output[0].value.to_sat() < 1000);
		assert_eq!(justice_tx.output[0].script_pubkey, destination_script);
	}

	#[test]
	fn test_per_commitment_storage() {
		// Test vectors from BOLT 3:
		let mut secrets: Vec<[u8; 32]> = Vec::new();
		let mut monitor;

		#[rustfmt::skip]
		macro_rules! test_secrets {
			() => {
				let mut idx = 281474976710655;
				for secret in secrets.iter() {
					assert_eq!(monitor.get_secret(idx).unwrap(), *secret);
					idx -= 1;
				}
				assert_eq!(monitor.get_min_seen_secret(), idx + 1);
				assert!(monitor.get_secret(idx).is_none());
			};
		}

		{
			// insert_secret correct sequence
			monitor = CounterpartyCommitmentSecrets::new();
			secrets.clear();

			let hex = "7cc854b54e3e0dcdb010d7a3fee464a9687be6e8db3be6854c475621e007a5dc";
			secrets.push([0; 32]);
			secrets.last_mut().unwrap()[0..32].clone_from_slice(&<Vec<u8>>::from_hex(hex).unwrap());
			monitor.provide_secret(281474976710655, secrets.last().unwrap().clone()).unwrap();
			test_secrets!();

			let hex = "c7518c8ae4660ed02894df8976fa1a3659c1a8b4b5bec0c4b872abeba4cb8964";
			secrets.push([0; 32]);
			secrets.last_mut().unwrap()[0..32].clone_from_slice(&<Vec<u8>>::from_hex(hex).unwrap());
			monitor.provide_secret(281474976710654, secrets.last().unwrap().clone()).unwrap();
			test_secrets!();

			let hex = "2273e227a5b7449b6e70f1fb4652864038b1cbf9cd7c043a7d6456b7fc275ad8";
			secrets.push([0; 32]);
			secrets.last_mut().unwrap()[0..32].clone_from_slice(&<Vec<u8>>::from_hex(hex).unwrap());
			monitor.provide_secret(281474976710653, secrets.last().unwrap().clone()).unwrap();
			test_secrets!();

			let hex = "27cddaa5624534cb6cb9d7da077cf2b22ab21e9b506fd4998a51d54502e99116";
			secrets.push([0; 32]);
			secrets.last_mut().unwrap()[0..32].clone_from_slice(&<Vec<u8>>::from_hex(hex).unwrap());
			monitor.provide_secret(281474976710652, secrets.last().unwrap().clone()).unwrap();
			test_secrets!();

			let hex = "c65716add7aa98ba7acb236352d665cab17345fe45b55fb879ff80e6bd0c41dd";
			secrets.push([0; 32]);
			secrets.last_mut().unwrap()[0..32].clone_from_slice(&<Vec<u8>>::from_hex(hex).unwrap());
			monitor.provide_secret(281474976710651, secrets.last().unwrap().clone()).unwrap();
			test_secrets!();

			let hex = "969660042a28f32d9be17344e09374b379962d03db1574df5a8a5a47e19ce3f2";
			secrets.push([0; 32]);
			secrets.last_mut().unwrap()[0..32].clone_from_slice(&<Vec<u8>>::from_hex(hex).unwrap());
			monitor.provide_secret(281474976710650, secrets.last().unwrap().clone()).unwrap();
			test_secrets!();

			let hex = "a5a64476122ca0925fb344bdc1854c1c0a59fc614298e50a33e331980a220f32";
			secrets.push([0; 32]);
			secrets.last_mut().unwrap()[0..32].clone_from_slice(&<Vec<u8>>::from_hex(hex).unwrap());
			monitor.provide_secret(281474976710649, secrets.last().unwrap().clone()).unwrap();
			test_secrets!();

			let hex = "05cde6323d949933f7f7b78776bcc1ea6d9b31447732e3802e1f7ac44b650e17";
			secrets.push([0; 32]);
			secrets.last_mut().unwrap()[0..32].clone_from_slice(&<Vec<u8>>::from_hex(hex).unwrap());
			monitor.provide_secret(281474976710648, secrets.last().unwrap().clone()).unwrap();
			test_secrets!();
		}

		{
			// insert_secret #1 incorrect
			monitor = CounterpartyCommitmentSecrets::new();
			secrets.clear();

			let hex = "02a40c85b6f28da08dfdbe0926c53fab2de6d28c10301f8f7c4073d5e42e3148";
			secrets.push([0; 32]);
			secrets.last_mut().unwrap()[0..32].clone_from_slice(&<Vec<u8>>::from_hex(hex).unwrap());
			monitor.provide_secret(281474976710655, secrets.last().unwrap().clone()).unwrap();
			test_secrets!();

			let hex = "c7518c8ae4660ed02894df8976fa1a3659c1a8b4b5bec0c4b872abeba4cb8964";
			secrets.push([0; 32]);
			secrets.last_mut().unwrap()[0..32].clone_from_slice(&<Vec<u8>>::from_hex(hex).unwrap());
			assert!(monitor
				.provide_secret(281474976710654, secrets.last().unwrap().clone())
				.is_err());
		}

		{
			// insert_secret #2 incorrect (#1 derived from incorrect)
			monitor = CounterpartyCommitmentSecrets::new();
			secrets.clear();

			let hex = "02a40c85b6f28da08dfdbe0926c53fab2de6d28c10301f8f7c4073d5e42e3148";
			secrets.push([0; 32]);
			secrets.last_mut().unwrap()[0..32].clone_from_slice(&<Vec<u8>>::from_hex(hex).unwrap());
			monitor.provide_secret(281474976710655, secrets.last().unwrap().clone()).unwrap();
			test_secrets!();

			let hex = "dddc3a8d14fddf2b68fa8c7fbad2748274937479dd0f8930d5ebb4ab6bd866a3";
			secrets.push([0; 32]);
			secrets.last_mut().unwrap()[0..32].clone_from_slice(&<Vec<u8>>::from_hex(hex).unwrap());
			monitor.provide_secret(281474976710654, secrets.last().unwrap().clone()).unwrap();
			test_secrets!();

			let hex = "2273e227a5b7449b6e70f1fb4652864038b1cbf9cd7c043a7d6456b7fc275ad8";
			secrets.push([0; 32]);
			secrets.last_mut().unwrap()[0..32].clone_from_slice(&<Vec<u8>>::from_hex(hex).unwrap());
			monitor.provide_secret(281474976710653, secrets.last().unwrap().clone()).unwrap();
			test_secrets!();

			let hex = "27cddaa5624534cb6cb9d7da077cf2b22ab21e9b506fd4998a51d54502e99116";
			secrets.push([0; 32]);
			secrets.last_mut().unwrap()[0..32].clone_from_slice(&<Vec<u8>>::from_hex(hex).unwrap());
			assert!(monitor
				.provide_secret(281474976710652, secrets.last().unwrap().clone())
				.is_err());
		}

		{
			// insert_secret #3 incorrect
			monitor = CounterpartyCommitmentSecrets::new();
			secrets.clear();

			let hex = "7cc854b54e3e0dcdb010d7a3fee464a9687be6e8db3be6854c475621e007a5dc";
			secrets.push([0; 32]);
			secrets.last_mut().unwrap()[0..32].clone_from_slice(&<Vec<u8>>::from_hex(hex).unwrap());
			monitor.provide_secret(281474976710655, secrets.last().unwrap().clone()).unwrap();
			test_secrets!();

			let hex = "c7518c8ae4660ed02894df8976fa1a3659c1a8b4b5bec0c4b872abeba4cb8964";
			secrets.push([0; 32]);
			secrets.last_mut().unwrap()[0..32].clone_from_slice(&<Vec<u8>>::from_hex(hex).unwrap());
			monitor.provide_secret(281474976710654, secrets.last().unwrap().clone()).unwrap();
			test_secrets!();

			let hex = "c51a18b13e8527e579ec56365482c62f180b7d5760b46e9477dae59e87ed423a";
			secrets.push([0; 32]);
			secrets.last_mut().unwrap()[0..32].clone_from_slice(&<Vec<u8>>::from_hex(hex).unwrap());
			monitor.provide_secret(281474976710653, secrets.last().unwrap().clone()).unwrap();
			test_secrets!();

			let hex = "27cddaa5624534cb6cb9d7da077cf2b22ab21e9b506fd4998a51d54502e99116";
			secrets.push([0; 32]);
			secrets.last_mut().unwrap()[0..32].clone_from_slice(&<Vec<u8>>::from_hex(hex).unwrap());
			assert!(monitor
				.provide_secret(281474976710652, secrets.last().unwrap().clone())
				.is_err());
		}

		{
			// insert_secret #4 incorrect (1,2,3 derived from incorrect)
			monitor = CounterpartyCommitmentSecrets::new();
			secrets.clear();

			let hex = "02a40c85b6f28da08dfdbe0926c53fab2de6d28c10301f8f7c4073d5e42e3148";
			secrets.push([0; 32]);
			secrets.last_mut().unwrap()[0..32].clone_from_slice(&<Vec<u8>>::from_hex(hex).unwrap());
			monitor.provide_secret(281474976710655, secrets.last().unwrap().clone()).unwrap();
			test_secrets!();

			let hex = "dddc3a8d14fddf2b68fa8c7fbad2748274937479dd0f8930d5ebb4ab6bd866a3";
			secrets.push([0; 32]);
			secrets.last_mut().unwrap()[0..32].clone_from_slice(&<Vec<u8>>::from_hex(hex).unwrap());
			monitor.provide_secret(281474976710654, secrets.last().unwrap().clone()).unwrap();
			test_secrets!();

			let hex = "c51a18b13e8527e579ec56365482c62f180b7d5760b46e9477dae59e87ed423a";
			secrets.push([0; 32]);
			secrets.last_mut().unwrap()[0..32].clone_from_slice(&<Vec<u8>>::from_hex(hex).unwrap());
			monitor.provide_secret(281474976710653, secrets.last().unwrap().clone()).unwrap();
			test_secrets!();

			let hex = "ba65d7b0ef55a3ba300d4e87af29868f394f8f138d78a7011669c79b37b936f4";
			secrets.push([0; 32]);
			secrets.last_mut().unwrap()[0..32].clone_from_slice(&<Vec<u8>>::from_hex(hex).unwrap());
			monitor.provide_secret(281474976710652, secrets.last().unwrap().clone()).unwrap();
			test_secrets!();

			let hex = "c65716add7aa98ba7acb236352d665cab17345fe45b55fb879ff80e6bd0c41dd";
			secrets.push([0; 32]);
			secrets.last_mut().unwrap()[0..32].clone_from_slice(&<Vec<u8>>::from_hex(hex).unwrap());
			monitor.provide_secret(281474976710651, secrets.last().unwrap().clone()).unwrap();
			test_secrets!();

			let hex = "969660042a28f32d9be17344e09374b379962d03db1574df5a8a5a47e19ce3f2";
			secrets.push([0; 32]);
			secrets.last_mut().unwrap()[0..32].clone_from_slice(&<Vec<u8>>::from_hex(hex).unwrap());
			monitor.provide_secret(281474976710650, secrets.last().unwrap().clone()).unwrap();
			test_secrets!();

			let hex = "a5a64476122ca0925fb344bdc1854c1c0a59fc614298e50a33e331980a220f32";
			secrets.push([0; 32]);
			secrets.last_mut().unwrap()[0..32].clone_from_slice(&<Vec<u8>>::from_hex(hex).unwrap());
			monitor.provide_secret(281474976710649, secrets.last().unwrap().clone()).unwrap();
			test_secrets!();

			let hex = "05cde6323d949933f7f7b78776bcc1ea6d9b31447732e3802e1f7ac44b650e17";
			secrets.push([0; 32]);
			secrets.last_mut().unwrap()[0..32].clone_from_slice(&<Vec<u8>>::from_hex(hex).unwrap());
			assert!(monitor
				.provide_secret(281474976710648, secrets.last().unwrap().clone())
				.is_err());
		}

		{
			// insert_secret #5 incorrect
			monitor = CounterpartyCommitmentSecrets::new();
			secrets.clear();

			let hex = "7cc854b54e3e0dcdb010d7a3fee464a9687be6e8db3be6854c475621e007a5dc";
			secrets.push([0; 32]);
			secrets.last_mut().unwrap()[0..32].clone_from_slice(&<Vec<u8>>::from_hex(hex).unwrap());
			monitor.provide_secret(281474976710655, secrets.last().unwrap().clone()).unwrap();
			test_secrets!();

			let hex = "c7518c8ae4660ed02894df8976fa1a3659c1a8b4b5bec0c4b872abeba4cb8964";
			secrets.push([0; 32]);
			secrets.last_mut().unwrap()[0..32].clone_from_slice(&<Vec<u8>>::from_hex(hex).unwrap());
			monitor.provide_secret(281474976710654, secrets.last().unwrap().clone()).unwrap();
			test_secrets!();

			let hex = "2273e227a5b7449b6e70f1fb4652864038b1cbf9cd7c043a7d6456b7fc275ad8";
			secrets.push([0; 32]);
			secrets.last_mut().unwrap()[0..32].clone_from_slice(&<Vec<u8>>::from_hex(hex).unwrap());
			monitor.provide_secret(281474976710653, secrets.last().unwrap().clone()).unwrap();
			test_secrets!();

			let hex = "27cddaa5624534cb6cb9d7da077cf2b22ab21e9b506fd4998a51d54502e99116";
			secrets.push([0; 32]);
			secrets.last_mut().unwrap()[0..32].clone_from_slice(&<Vec<u8>>::from_hex(hex).unwrap());
			monitor.provide_secret(281474976710652, secrets.last().unwrap().clone()).unwrap();
			test_secrets!();

			let hex = "631373ad5f9ef654bb3dade742d09504c567edd24320d2fcd68e3cc47e2ff6a6";
			secrets.push([0; 32]);
			secrets.last_mut().unwrap()[0..32].clone_from_slice(&<Vec<u8>>::from_hex(hex).unwrap());
			monitor.provide_secret(281474976710651, secrets.last().unwrap().clone()).unwrap();
			test_secrets!();

			let hex = "969660042a28f32d9be17344e09374b379962d03db1574df5a8a5a47e19ce3f2";
			secrets.push([0; 32]);
			secrets.last_mut().unwrap()[0..32].clone_from_slice(&<Vec<u8>>::from_hex(hex).unwrap());
			assert!(monitor
				.provide_secret(281474976710650, secrets.last().unwrap().clone())
				.is_err());
		}

		{
			// insert_secret #6 incorrect (5 derived from incorrect)
			monitor = CounterpartyCommitmentSecrets::new();
			secrets.clear();

			let hex = "7cc854b54e3e0dcdb010d7a3fee464a9687be6e8db3be6854c475621e007a5dc";
			secrets.push([0; 32]);
			secrets.last_mut().unwrap()[0..32].clone_from_slice(&<Vec<u8>>::from_hex(hex).unwrap());
			monitor.provide_secret(281474976710655, secrets.last().unwrap().clone()).unwrap();
			test_secrets!();

			let hex = "c7518c8ae4660ed02894df8976fa1a3659c1a8b4b5bec0c4b872abeba4cb8964";
			secrets.push([0; 32]);
			secrets.last_mut().unwrap()[0..32].clone_from_slice(&<Vec<u8>>::from_hex(hex).unwrap());
			monitor.provide_secret(281474976710654, secrets.last().unwrap().clone()).unwrap();
			test_secrets!();

			let hex = "2273e227a5b7449b6e70f1fb4652864038b1cbf9cd7c043a7d6456b7fc275ad8";
			secrets.push([0; 32]);
			secrets.last_mut().unwrap()[0..32].clone_from_slice(&<Vec<u8>>::from_hex(hex).unwrap());
			monitor.provide_secret(281474976710653, secrets.last().unwrap().clone()).unwrap();
			test_secrets!();

			let hex = "27cddaa5624534cb6cb9d7da077cf2b22ab21e9b506fd4998a51d54502e99116";
			secrets.push([0; 32]);
			secrets.last_mut().unwrap()[0..32].clone_from_slice(&<Vec<u8>>::from_hex(hex).unwrap());
			monitor.provide_secret(281474976710652, secrets.last().unwrap().clone()).unwrap();
			test_secrets!();

			let hex = "631373ad5f9ef654bb3dade742d09504c567edd24320d2fcd68e3cc47e2ff6a6";
			secrets.push([0; 32]);
			secrets.last_mut().unwrap()[0..32].clone_from_slice(&<Vec<u8>>::from_hex(hex).unwrap());
			monitor.provide_secret(281474976710651, secrets.last().unwrap().clone()).unwrap();
			test_secrets!();

			let hex = "b7e76a83668bde38b373970155c868a653304308f9896692f904a23731224bb1";
			secrets.push([0; 32]);
			secrets.last_mut().unwrap()[0..32].clone_from_slice(&<Vec<u8>>::from_hex(hex).unwrap());
			monitor.provide_secret(281474976710650, secrets.last().unwrap().clone()).unwrap();
			test_secrets!();

			let hex = "a5a64476122ca0925fb344bdc1854c1c0a59fc614298e50a33e331980a220f32";
			secrets.push([0; 32]);
			secrets.last_mut().unwrap()[0..32].clone_from_slice(&<Vec<u8>>::from_hex(hex).unwrap());
			monitor.provide_secret(281474976710649, secrets.last().unwrap().clone()).unwrap();
			test_secrets!();

			let hex = "05cde6323d949933f7f7b78776bcc1ea6d9b31447732e3802e1f7ac44b650e17";
			secrets.push([0; 32]);
			secrets.last_mut().unwrap()[0..32].clone_from_slice(&<Vec<u8>>::from_hex(hex).unwrap());
			assert!(monitor
				.provide_secret(281474976710648, secrets.last().unwrap().clone())
				.is_err());
		}

		{
			// insert_secret #7 incorrect
			monitor = CounterpartyCommitmentSecrets::new();
			secrets.clear();

			let hex = "7cc854b54e3e0dcdb010d7a3fee464a9687be6e8db3be6854c475621e007a5dc";
			secrets.push([0; 32]);
			secrets.last_mut().unwrap()[0..32].clone_from_slice(&<Vec<u8>>::from_hex(hex).unwrap());
			monitor.provide_secret(281474976710655, secrets.last().unwrap().clone()).unwrap();
			test_secrets!();

			let hex = "c7518c8ae4660ed02894df8976fa1a3659c1a8b4b5bec0c4b872abeba4cb8964";
			secrets.push([0; 32]);
			secrets.last_mut().unwrap()[0..32].clone_from_slice(&<Vec<u8>>::from_hex(hex).unwrap());
			monitor.provide_secret(281474976710654, secrets.last().unwrap().clone()).unwrap();
			test_secrets!();

			let hex = "2273e227a5b7449b6e70f1fb4652864038b1cbf9cd7c043a7d6456b7fc275ad8";
			secrets.push([0; 32]);
			secrets.last_mut().unwrap()[0..32].clone_from_slice(&<Vec<u8>>::from_hex(hex).unwrap());
			monitor.provide_secret(281474976710653, secrets.last().unwrap().clone()).unwrap();
			test_secrets!();

			let hex = "27cddaa5624534cb6cb9d7da077cf2b22ab21e9b506fd4998a51d54502e99116";
			secrets.push([0; 32]);
			secrets.last_mut().unwrap()[0..32].clone_from_slice(&<Vec<u8>>::from_hex(hex).unwrap());
			monitor.provide_secret(281474976710652, secrets.last().unwrap().clone()).unwrap();
			test_secrets!();

			let hex = "c65716add7aa98ba7acb236352d665cab17345fe45b55fb879ff80e6bd0c41dd";
			secrets.push([0; 32]);
			secrets.last_mut().unwrap()[0..32].clone_from_slice(&<Vec<u8>>::from_hex(hex).unwrap());
			monitor.provide_secret(281474976710651, secrets.last().unwrap().clone()).unwrap();
			test_secrets!();

			let hex = "969660042a28f32d9be17344e09374b379962d03db1574df5a8a5a47e19ce3f2";
			secrets.push([0; 32]);
			secrets.last_mut().unwrap()[0..32].clone_from_slice(&<Vec<u8>>::from_hex(hex).unwrap());
			monitor.provide_secret(281474976710650, secrets.last().unwrap().clone()).unwrap();
			test_secrets!();

			let hex = "e7971de736e01da8ed58b94c2fc216cb1dca9e326f3a96e7194fe8ea8af6c0a3";
			secrets.push([0; 32]);
			secrets.last_mut().unwrap()[0..32].clone_from_slice(&<Vec<u8>>::from_hex(hex).unwrap());
			monitor.provide_secret(281474976710649, secrets.last().unwrap().clone()).unwrap();
			test_secrets!();

			let hex = "05cde6323d949933f7f7b78776bcc1ea6d9b31447732e3802e1f7ac44b650e17";
			secrets.push([0; 32]);
			secrets.last_mut().unwrap()[0..32].clone_from_slice(&<Vec<u8>>::from_hex(hex).unwrap());
			assert!(monitor
				.provide_secret(281474976710648, secrets.last().unwrap().clone())
				.is_err());
		}

		{
			// insert_secret #8 incorrect
			monitor = CounterpartyCommitmentSecrets::new();
			secrets.clear();

			let hex = "7cc854b54e3e0dcdb010d7a3fee464a9687be6e8db3be6854c475621e007a5dc";
			secrets.push([0; 32]);
			secrets.last_mut().unwrap()[0..32].clone_from_slice(&<Vec<u8>>::from_hex(hex).unwrap());
			monitor.provide_secret(281474976710655, secrets.last().unwrap().clone()).unwrap();
			test_secrets!();

			let hex = "c7518c8ae4660ed02894df8976fa1a3659c1a8b4b5bec0c4b872abeba4cb8964";
			secrets.push([0; 32]);
			secrets.last_mut().unwrap()[0..32].clone_from_slice(&<Vec<u8>>::from_hex(hex).unwrap());
			monitor.provide_secret(281474976710654, secrets.last().unwrap().clone()).unwrap();
			test_secrets!();

			let hex = "2273e227a5b7449b6e70f1fb4652864038b1cbf9cd7c043a7d6456b7fc275ad8";
			secrets.push([0; 32]);
			secrets.last_mut().unwrap()[0..32].clone_from_slice(&<Vec<u8>>::from_hex(hex).unwrap());
			monitor.provide_secret(281474976710653, secrets.last().unwrap().clone()).unwrap();
			test_secrets!();

			let hex = "27cddaa5624534cb6cb9d7da077cf2b22ab21e9b506fd4998a51d54502e99116";
			secrets.push([0; 32]);
			secrets.last_mut().unwrap()[0..32].clone_from_slice(&<Vec<u8>>::from_hex(hex).unwrap());
			monitor.provide_secret(281474976710652, secrets.last().unwrap().clone()).unwrap();
			test_secrets!();

			let hex = "c65716add7aa98ba7acb236352d665cab17345fe45b55fb879ff80e6bd0c41dd";
			secrets.push([0; 32]);
			secrets.last_mut().unwrap()[0..32].clone_from_slice(&<Vec<u8>>::from_hex(hex).unwrap());
			monitor.provide_secret(281474976710651, secrets.last().unwrap().clone()).unwrap();
			test_secrets!();

			let hex = "969660042a28f32d9be17344e09374b379962d03db1574df5a8a5a47e19ce3f2";
			secrets.push([0; 32]);
			secrets.last_mut().unwrap()[0..32].clone_from_slice(&<Vec<u8>>::from_hex(hex).unwrap());
			monitor.provide_secret(281474976710650, secrets.last().unwrap().clone()).unwrap();
			test_secrets!();

			let hex = "a5a64476122ca0925fb344bdc1854c1c0a59fc614298e50a33e331980a220f32";
			secrets.push([0; 32]);
			secrets.last_mut().unwrap()[0..32].clone_from_slice(&<Vec<u8>>::from_hex(hex).unwrap());
			monitor.provide_secret(281474976710649, secrets.last().unwrap().clone()).unwrap();
			test_secrets!();

			let hex = "a7efbc61aac46d34f77778bac22c8a20c6a46ca460addc49009bda875ec88fa4";
			secrets.push([0; 32]);
			secrets.last_mut().unwrap()[0..32].clone_from_slice(&<Vec<u8>>::from_hex(hex).unwrap());
			assert!(monitor
				.provide_secret(281474976710648, secrets.last().unwrap().clone())
				.is_err());
		}
	}

	#[test]
	fn test_verify_sorted_htlcs() {
		// Assert that `CommitmentTransaction::verify` checks that the HTLCs are sorted

		#[rustfmt::skip]
		macro_rules! swap_htlcs {
			($small_htlc: expr, $big_htlc: expr) => {
				let builder = TestCommitmentTxBuilder::new();

				let nondust_htlcs = vec![$small_htlc.clone(), $big_htlc.clone()];
				let mut commit_tx = builder.build(0, 0, nondust_htlcs.clone());
				// Everything should be OK up to this point
				builder.verify(&commit_tx).unwrap();
				// Sanity check that `small_htlc` was actually smaller than `big_htlc`
				assert_eq!(commit_tx.nondust_htlcs, nondust_htlcs);

				// Swap the HTLCs in the `nondust_htlcs` vector
				commit_tx.nondust_htlcs.swap(0, 1);

				// Also swap the HTLCs in the outputs of the cached transaction
				let mut transaction = commit_tx.built.transaction.clone();
				// The transaction should just have 2 HTLC outputs
				assert_eq!(transaction.output.len(), 2);
				transaction.output.swap(0, 1);
				let txid = transaction.compute_txid();
				let built = BuiltCommitmentTransaction {
					transaction,
					txid,
				};
				commit_tx.built = built;

				// Yes the HTLCs in `nondust_htlcs` are in the same order as in the cached transaction,
				// but they are not sorted!
				assert!(builder.verify(&commit_tx).is_err());
			}
		}

		// script_pubkey: Script(OP_0 OP_PUSHBYTES_32 1b202f6bdf42cd8ba08e263868b5bd0cf5a7f95c227c27e1935984a8f6130fa3)
		let small_htlc = HTLCOutputInCommitment {
			offered: true,
			amount_msat: 10_000,
			cltv_expiry: 123,
			payment_hash: PaymentHash([0xbb; 32]),
			transaction_output_index: Some(0),
			rgb_amount: None,
			asset_amount: None,
		};

		// Check amount sorting
		let mut big_htlc = small_htlc.clone();
		big_htlc.amount_msat = 20_000;
		big_htlc.transaction_output_index = Some(1);

		swap_htlcs!(small_htlc.clone(), big_htlc);

		// Check script pubkey sorting
		let mut big_htlc = small_htlc.clone();
		// script_pubkey: Script(OP_0 OP_PUSHBYTES_32 b929ab63800ff4e350d2e2ad320b44d643829f135f60ad6a4f01e39fff228810)
		big_htlc.payment_hash = PaymentHash([0xaa; 32]);
		big_htlc.transaction_output_index = Some(1);

		swap_htlcs!(small_htlc.clone(), big_htlc);

		// Check CLTV sorting.
		// We want identical `TxOut`'s, so make sure the HTLCs are offered HTLCs with same amounts and payment hashes.
		let mut big_htlc = small_htlc.clone();
		big_htlc.cltv_expiry = 124;
		big_htlc.transaction_output_index = Some(1);

		swap_htlcs!(small_htlc, big_htlc);
	}
}
