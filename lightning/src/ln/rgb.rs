
use crate::prelude::*;
use bitcoin::transaction::Transaction;

#[derive(Clone, Debug, PartialEq, Eq)]
/// RGB distribution across commitment outputs.
pub struct RgbCommitmentAllocation {
	/// RGB on the broadcaster's balance output.
	pub to_broadcaster: u64,
	/// RGB on the countersignatory's balance output.
	pub to_countersignatory: u64,
	/// RGB per non-dust HTLC in output order.
	pub htlcs: Vec<u64>,
}

impl RgbCommitmentAllocation {
	/// Returns the sum of all output amounts.
	pub fn total(&self) -> u64 {
		self.to_broadcaster
			.saturating_add(self.to_countersignatory)
			.saturating_add(self.htlcs.iter().copied().sum())
	}
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
/// A non-dust HTLC used in RGB allocation.
pub struct RgbHtlc {
	/// Whether the broadcaster offered this HTLC.
	pub offered: bool,
	/// RGB amount.
	pub amount: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
/// HTLC state used to compute the balance offset.
pub enum RgbHtlcStage {
	/// Still committed.
	InFlight,
	/// Settled before the base balances have caught up.
	FulfilledAwaitingBalanceUpdate,
	/// Failed without transferring RGB.
	Failed,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
/// An HTLC's contribution to the balance offset.
pub struct RgbHtlcOffset {
	/// Whether the local node pays.
	pub outbound: bool,
	/// RGB amount.
	pub amount: u64,
	/// Current HTLC state.
	pub stage: RgbHtlcStage,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
/// Reason a commitment allocation failed.
pub enum RgbAllocationError {
	/// The offset would make a balance negative.
	OffsetOutOfRange,
	/// HTLC amounts exceed the available balance.
	HtlcsExceedBalance,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
/// Local view of a channel's RGB balances.
pub struct RgbChannelState {
	/// Local base balance.
	pub local_amount: u64,
	/// Peer base balance.
	pub remote_amount: u64,
	/// Signed adjustment to the local balance.
	pub local_offset: i64,
}

impl RgbChannelState {
	/// Creates a channel state from base balances.
	pub fn new(local_amount: u64, remote_amount: u64) -> Self {
		Self { local_amount, remote_amount, local_offset: 0 }
	}

	/// Returns the total RGB held by the channel.
	pub fn total(&self) -> u64 {
		self.local_amount.saturating_add(self.remote_amount)
	}

	/// Computes the local adjustment for unsettled balance updates.
	pub fn offset_for(htlcs: &[RgbHtlcOffset]) -> i64 {
		htlcs
			.iter()
			.filter(|h| h.stage == RgbHtlcStage::FulfilledAwaitingBalanceUpdate)
			.map(|h| if h.outbound { -(h.amount as i64) } else { h.amount as i64 })
			.sum()
	}

	/// Returns adjusted local and peer balances.
	pub fn after_offset(&self) -> Result<(u64, u64), RgbAllocationError> {
		let local = (self.local_amount as i128) + (self.local_offset as i128);
		let remote = (self.remote_amount as i128) - (self.local_offset as i128);
		if local < 0 || remote < 0 {
			return Err(RgbAllocationError::OffsetOutOfRange);
		}
		debug_assert_eq!(local + remote, self.total() as i128);
		Ok((local as u64, remote as u64))
	}

	/// Allocates RGB across a commitment's outputs.
	pub fn allocate(
		&self, for_counterparty: bool, nondust_htlcs: &[RgbHtlc],
	) -> Result<RgbCommitmentAllocation, RgbAllocationError> {
		let (local, remote) = self.after_offset()?;
		let (mut to_broadcaster, mut to_countersignatory) =
			if for_counterparty { (remote, local) } else { (local, remote) };

		let mut htlcs = Vec::with_capacity(nondust_htlcs.len());
		for htlc in nondust_htlcs {
			let side =
				if htlc.offered { &mut to_broadcaster } else { &mut to_countersignatory };
			*side = side.checked_sub(htlc.amount).ok_or(RgbAllocationError::HtlcsExceedBalance)?;
			htlcs.push(htlc.amount);
		}

		let allocation = RgbCommitmentAllocation { to_broadcaster, to_countersignatory, htlcs };
		debug_assert_eq!(allocation.total(), self.total());
		Ok(allocation)
	}
}

#[cfg(test)]
mod tests {
	use super::*;

	const TOTAL: u64 = 50_000_000_000;
	const PAYMENT: u64 = 123_456_789;
	const BASE_LOCAL: u64 = 49_310_000_000;
	const BASE_REMOTE: u64 = 690_000_000;

	#[test]
	fn a_settled_payment_moves_the_base_and_conserves_the_total() {
		let payer = settle_rgb_base((BASE_LOCAL, BASE_REMOTE), -(PAYMENT as i64));
		assert_eq!(payer, (BASE_LOCAL - PAYMENT, BASE_REMOTE + PAYMENT));
		assert_eq!(payer.0 + payer.1, TOTAL);

		let payee = settle_rgb_base((BASE_REMOTE, BASE_LOCAL), PAYMENT as i64);
		assert_eq!(payee, (payer.1, payer.0));
		assert_eq!(payee.0 + payee.1, TOTAL);
	}

	#[test]
	fn nothing_settled_moves_nothing() {
		assert_eq!(settle_rgb_base((BASE_LOCAL, BASE_REMOTE), 0), (BASE_LOCAL, BASE_REMOTE));
	}

	#[test]
	fn a_move_larger_than_the_balance_conserves_rather_than_wraps() {
		let clamped = settle_rgb_base((10, TOTAL - 10), -(1_000i64));
		assert_eq!(clamped.0, 0);
        assert_eq!(clamped.1, TOTAL - 10 + 1_000);
	}

	#[test]
	fn in_flight_htlc_takes_its_rgb_onto_its_own_output() {
		let state = RgbChannelState::new(BASE_LOCAL, BASE_REMOTE);
		let htlcs = [RgbHtlc { offered: true, amount: PAYMENT }];

		let a = state.allocate(false, &htlcs).unwrap();
		assert_eq!(a.to_broadcaster, BASE_LOCAL - PAYMENT);
		assert_eq!(a.to_countersignatory, BASE_REMOTE);
		assert_eq!(a.htlcs, vec![PAYMENT]);
		assert_eq!(a.total(), TOTAL);
	}

	#[test]
	fn the_two_sides_mirror_to_the_same_allocation() {
		let a_view = RgbChannelState::new(BASE_LOCAL, BASE_REMOTE);
		let b_view = RgbChannelState::new(BASE_REMOTE, BASE_LOCAL);

		let from_a = a_view.allocate(true, &[RgbHtlc { offered: false, amount: PAYMENT }]).unwrap();
		let from_b = b_view.allocate(false, &[RgbHtlc { offered: false, amount: PAYMENT }]).unwrap();

		assert_eq!(from_a, from_b);
		assert_eq!(from_a.to_broadcaster, BASE_REMOTE);
		assert_eq!(from_a.to_countersignatory, BASE_LOCAL - PAYMENT);
		assert_eq!(from_a.total(), TOTAL);
	}

	#[test]
	fn the_offset_bridges_the_removal_window() {
		let in_flight = RgbChannelState::new(BASE_LOCAL, BASE_REMOTE)
			.allocate(false, &[RgbHtlc { offered: true, amount: PAYMENT }])
			.unwrap();

		let removing = RgbChannelState {
			local_amount: BASE_LOCAL,
			remote_amount: BASE_REMOTE,
			local_offset: -(PAYMENT as i64),
		};
		let after = removing.allocate(false, &[]).unwrap();

		assert_eq!(after.to_broadcaster, in_flight.to_broadcaster);
		assert_eq!(after.to_broadcaster, 49_186_543_211);
		assert_eq!(after.to_countersignatory, 813_456_789);
		assert_eq!(after.total(), TOTAL);

		let settled = RgbChannelState::new(49_186_543_211, 813_456_789);
		assert_eq!(settled.allocate(false, &[]).unwrap(), after);
	}

	#[test]
	fn the_offset_is_mirrored_by_for_counterparty() {
		let a = RgbChannelState {
			local_amount: BASE_LOCAL,
			remote_amount: BASE_REMOTE,
			local_offset: -(PAYMENT as i64),
		};
		let b = RgbChannelState {
			local_amount: BASE_REMOTE,
			remote_amount: BASE_LOCAL,
			local_offset: PAYMENT as i64,
		};
		assert_eq!(a.allocate(true, &[]).unwrap(), b.allocate(false, &[]).unwrap());
	}

	#[test]
	fn a_failed_htlc_moves_nothing() {
		let htlcs = [RgbHtlcOffset {
			outbound: true,
			amount: 777_000_000,
			stage: RgbHtlcStage::Failed,
		}];
		assert_eq!(RgbChannelState::offset_for(&htlcs), 0);

		let state = RgbChannelState::new(BASE_LOCAL, BASE_REMOTE);
		assert_eq!(state.allocate(false, &[]).unwrap().to_broadcaster, BASE_LOCAL);
	}

	#[test]
	fn only_a_removal_in_progress_contributes_to_the_offset() {
		let stages = [
			(RgbHtlcStage::InFlight, 0),
			(RgbHtlcStage::FulfilledAwaitingBalanceUpdate, -(PAYMENT as i64)),
			(RgbHtlcStage::Failed, 0),
		];
		for (stage, expected) in stages {
			let h = [RgbHtlcOffset { outbound: true, amount: PAYMENT, stage }];
			assert_eq!(RgbChannelState::offset_for(&h), expected, "{:?}", stage);
		}
		let inbound = [RgbHtlcOffset {
			outbound: false,
			amount: PAYMENT,
			stage: RgbHtlcStage::FulfilledAwaitingBalanceUpdate,
		}];
		assert_eq!(RgbChannelState::offset_for(&inbound), PAYMENT as i64);
	}

	#[test]
	fn simultaneous_payments_in_both_directions_net_out() {
		let htlcs = [
			RgbHtlcOffset {
				outbound: true,
				amount: 300,
				stage: RgbHtlcStage::FulfilledAwaitingBalanceUpdate,
			},
			RgbHtlcOffset {
				outbound: false,
				amount: 100,
				stage: RgbHtlcStage::FulfilledAwaitingBalanceUpdate,
			},
		];
		assert_eq!(RgbChannelState::offset_for(&htlcs), -200);
	}

	#[test]
	fn several_htlcs_come_off_the_side_that_offered_them() {
		let state = RgbChannelState::new(1_000, 500);
		let a = state
			.allocate(
				false,
				&[
					RgbHtlc { offered: true, amount: 100 },
					RgbHtlc { offered: false, amount: 50 },
					RgbHtlc { offered: true, amount: 200 },
				],
			)
			.unwrap();
		assert_eq!(a.to_broadcaster, 700);
		assert_eq!(a.to_countersignatory, 450);
		assert_eq!(a.htlcs, vec![100, 50, 200]);
		assert_eq!(a.total(), 1_500);
	}

	#[test]
	fn a_trimmed_htlc_leaves_its_rgb_on_the_payer() {
		let state = RgbChannelState::new(BASE_LOCAL, BASE_REMOTE);
		let a = state.allocate(false, &[]).unwrap();
		assert_eq!(a.to_broadcaster, BASE_LOCAL);
		assert_eq!(a.htlcs, Vec::<u64>::new());
		assert_eq!(a.total(), TOTAL);
	}

	#[test]
	fn an_inconsistent_view_is_an_error_not_a_wrap() {
		let state = RgbChannelState::new(100, 100);
		assert_eq!(
			state.allocate(false, &[RgbHtlc { offered: true, amount: 101 }]),
			Err(RgbAllocationError::HtlcsExceedBalance)
		);

		let bad_offset =
			RgbChannelState { local_amount: 100, remote_amount: 100, local_offset: -101 };
		assert_eq!(bad_offset.after_offset(), Err(RgbAllocationError::OffsetOutOfRange));

		let bad_offset =
			RgbChannelState { local_amount: 100, remote_amount: 100, local_offset: 101 };
		assert_eq!(bad_offset.after_offset(), Err(RgbAllocationError::OffsetOutOfRange));
	}

	#[test]
	fn allocation_conserves_the_total_whatever_the_state() {
		for offset in [-500i64, -1, 0, 1, 500] {
			for offered in [true, false] {
				let state = RgbChannelState {
					local_amount: 10_000,
					remote_amount: 10_000,
					local_offset: offset,
				};
				for for_counterparty in [false, true] {
					let a = state
						.allocate(for_counterparty, &[RgbHtlc { offered, amount: 250 }])
						.unwrap();
					assert_eq!(a.total(), 20_000);
				}
			}
		}
	}
}

pub(crate) fn settle_rgb_base(base: (u64, u64), moved: i64) -> (u64, u64) {
	let (local, remote) = base;
	let amount = moved.unsigned_abs();
	if moved >= 0 {
		(local.saturating_add(amount), remote.saturating_sub(amount))
	} else {
		(local.saturating_sub(amount), remote.saturating_add(amount))
	}
}

/// Funding data for determining initial RGB balances.
pub struct RgbChannelOpening<'a> {
	/// Opaque bLIP-0070 context.
	pub rgb_context_data: &'a [u8],
	/// Funding seal outpoint.
	pub funding_outpoint: bitcoin::OutPoint,
	/// Whether the local node opened this channel.
	pub is_outbound: bool,
}

/// Inputs for an RGB commitment anchor.
pub struct RgbCommitmentRequest<'a> {
	/// Descending commitment number.
	pub commitment_number: u64,
	/// Whether the commitment belongs to the peer.
	pub for_counterparty: bool,
	/// Unsigned commitment before anchoring.
	pub commitment: &'a Transaction,
	/// RGB allocation by output index.
	pub outputs: &'a [RgbOutputAmount],
}

/// Inputs for a cooperative RGB close.
pub struct RgbClosingRequest<'a> {
	/// Unsigned closing transaction before anchoring.
	pub closing: &'a Transaction,
	/// Final OP_RETURN index.
	pub anchor_vout: u32,
	/// RGB allocation by output index.
	pub outputs: &'a [RgbOutputAmount],
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
/// An output's RGB allocation.
pub struct RgbOutputAmount {
	/// Transaction output index.
	pub vout: u32,
	/// Amount in contract base units.
	pub amount: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
/// Position of each commitment balance output.
pub struct RgbBalanceOutputs {
	/// Broadcaster output index.
	pub to_broadcaster: Option<u32>,
	/// Countersignatory output index.
	pub to_countersignatory: Option<u32>,
}

/// Inputs for an RGB HTLC anchor.
pub struct RgbHtlcRequest<'a> {
	/// Parent commitment number.
	pub commitment_number: u64,
	/// Whether the parent commitment belongs to the peer.
	pub for_counterparty: bool,
	/// HTLC transaction before anchoring.
	pub htlc_transaction: &'a Transaction,
	/// Final OP_RETURN index.
	pub anchor_vout: u32,
	/// RGB amount assigned to output zero.
	pub amount: Option<u64>,
}

/// Computes RGB commitments for on-chain transactions.
pub trait RgbAnchor {
	/// Returns the RGB anchor for a commitment.
	fn rgb_commitment_anchor(&self, request: &RgbCommitmentRequest<'_>) -> Option<[u8; 32]>;

	/// Returns the RGB anchor for an HTLC spend.
	fn rgb_htlc_anchor(&self, request: &RgbHtlcRequest<'_>) -> Option<[u8; 32]>;
}
