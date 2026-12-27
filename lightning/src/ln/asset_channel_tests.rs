

use crate::chain::chaininterface::LowerBoundedFeeEstimator;
use crate::chain::channelmonitor::ANTI_REORG_DELAY;
use crate::events::bump_transaction::BumpTransactionEvent;
use crate::events::{ClosureReason, Event, HTLCHandlingFailureType};
use crate::ln::chan_utils::shared_anchor_script_pubkey;
use crate::ln::channelmanager::{PaymentId, RecipientOnionFields};
use crate::ln::functional_test_utils::*;
use crate::ln::msgs::{
	AssetChannelOpen, BaseMessageHandler, ChannelMessageHandler, MessageSendEvent,
};
use crate::ln::types::ChannelId;
use crate::types::payment::{PaymentHash, PaymentPreimage};
use crate::util::config::UserConfig;
use crate::util::ser::Writeable;
use crate::util::test_channel_signer::read_test_asset_anchor;

use bitcoin::transaction::Version;
use bitcoin::{Amount, Transaction};

use crate::prelude::*;

const CARRIER_SAT: u64 = 354;
const FUNDING_ASSET: u64 = 1_000_000;
const CHANNEL_SAT: u64 = 100_000;
const PUSH_MSAT: u64 = 10_000_000;

fn asset_config(funder: bool) -> UserConfig {
	let mut config = test_default_channel_config();
	config.channel_handshake_config.negotiate_anchor_zero_fee_commitments = true;
	config.manually_accept_inbound_channels = true;
	config.advertise_asset_channel = true;
	config.asset_open =
		funder.then(|| AssetChannelOpen::runes(840_000, 3, FUNDING_ASSET, CARRIER_SAT));
	config.channel_config.forwarding_fee_base_msat = 0;
	config.channel_config.forwarding_fee_proportional_millionths = 0;
	config
}

fn open_asset_channel<'a, 'b: 'c, 'c>(
	nodes: &Vec<Node<'a, 'b, 'c>>, a: usize, b: usize,
) -> (ChannelId, Transaction) {
	let (_, _, chan_id, funding_tx) =
		create_announced_chan_between_nodes_with_value(nodes, a, b, CHANNEL_SAT, PUSH_MSAT);
	let funder_id = nodes[a].node.get_our_node_id();
	nodes[b].node.confirm_asset_funding(&funder_id, &chan_id).unwrap();
	(chan_id, funding_tx)
}

fn asset_shares(tx: &Transaction) -> Vec<(u64, u64)> {
	let anchor = tx.output.last().unwrap();
	assert_eq!(anchor.value, Amount::ZERO);
	let mut shares: Vec<_> = read_test_asset_anchor(&anchor.script_pubkey)
		.into_iter()
		.map(|(output, amount)| (tx.output[output as usize].value.to_sat(), amount))
		.collect();
	shares.sort();
	shares
}

fn holder_shares(node: &Node, channel_id: ChannelId) -> Vec<(u64, u64)> {
	let txn = get_local_commitment_txn!(node, channel_id);
	asset_shares(&txn[0])
}

fn asset_balance(node: &Node, channel_id: ChannelId) -> (u64, usize) {
	let details = node.node.asset_channels();
	let channel = details.iter().find(|channel| channel.channel_id == channel_id).unwrap();
	(channel.local_asset_amount, channel.pending_htlcs.len())
}

fn send_asset_payment<'a, 'b, 'c>(
	payer: &Node<'a, 'b, 'c>, payee: &Node<'a, 'b, 'c>, asset_amount: u64,
) -> (PaymentPreimage, PaymentHash) {
	let (mut route, payment_hash, payment_preimage, payment_secret) =
		get_route_and_payment_hash!(payer, payee, CARRIER_SAT * 1000);
	route.paths[0].hops[0].asset_amount = Some(asset_amount);
	send_along_route_with_secret(
		payer,
		route,
		&[&[payee]],
		CARRIER_SAT * 1000,
		payment_hash,
		payment_secret,
	);
	(payment_preimage, payment_hash)
}

#[test]
fn an_asset_payment_moves_the_asset_and_returns_its_carrier() {
	let chanmon_cfgs = create_chanmon_cfgs(2);
	let node_cfgs = create_node_cfgs(2, &chanmon_cfgs);
	let configs = [Some(asset_config(true)), Some(asset_config(false))];
	let node_chanmgrs = create_node_chanmgrs(2, &node_cfgs, &configs);
	let nodes = create_network(2, &node_cfgs, &node_chanmgrs);
	let _ = provide_anchor_reserves(&nodes);

	let node_a_id = nodes[0].node.get_our_node_id();
	let node_b_id = nodes[1].node.get_our_node_id();
	let (chan_id, funding_tx) = open_asset_channel(&nodes, 0, 1);
	let funder_sat = CHANNEL_SAT - PUSH_MSAT / 1000;
	let acceptor_sat = PUSH_MSAT / 1000;

	let opened = vec![(funder_sat, FUNDING_ASSET)];
	for node in nodes.iter() {
		assert_eq!(holder_shares(node, chan_id), opened);
	}
	assert_eq!(asset_balance(&nodes[0], chan_id), (FUNDING_ASSET, 0));
	assert_eq!(asset_balance(&nodes[1], chan_id), (0, 0));

	let (_, failed_hash) = send_asset_payment(&nodes[0], &nodes[1], 300);
	let in_flight = vec![(CARRIER_SAT, 300), (funder_sat - CARRIER_SAT, FUNDING_ASSET - 300)];
	for node in nodes.iter() {
		assert_eq!(holder_shares(node, chan_id), in_flight);
	}
	assert_eq!(asset_balance(&nodes[0], chan_id), (FUNDING_ASSET, 1));
	assert_eq!(asset_balance(&nodes[1], chan_id), (0, 1));

	fail_payment(&nodes[0], &[&nodes[1]], failed_hash);
	for node in nodes.iter() {
		assert_eq!(holder_shares(node, chan_id), opened);
	}
	assert_eq!(asset_balance(&nodes[0], chan_id), (FUNDING_ASSET, 0));
	assert_eq!(asset_balance(&nodes[1], chan_id), (0, 0));

	let (preimage, _) = send_asset_payment(&nodes[0], &nodes[1], 400);
	claim_payment(&nodes[0], &[&nodes[1]], preimage);
	let paid = vec![(acceptor_sat, 400), (funder_sat, FUNDING_ASSET - 400)];
	for node in nodes.iter() {
		assert_eq!(holder_shares(node, chan_id), paid);
	}
	assert_eq!(asset_balance(&nodes[0], chan_id), (FUNDING_ASSET - 400, 0));
	assert_eq!(asset_balance(&nodes[1], chan_id), (400, 0));

	let closing_tx = close_channel(&nodes[0], &nodes[1], &chan_id, funding_tx, true).2;
	let closed = asset_shares(&closing_tx);
	assert_eq!(closed.len(), 2);
	assert_eq!(closed[0], (acceptor_sat, 400));
	assert_eq!(closed[1].1, FUNDING_ASSET - 400);
	assert!(closed[1].0 < funder_sat);
	let reason_a = ClosureReason::CounterpartyInitiatedCooperativeClosure;
	check_closed_event!(nodes[0], 1, reason_a, [node_b_id], CHANNEL_SAT);
	let reason_b = ClosureReason::LocallyInitiatedCooperativeClosure;
	check_closed_event!(nodes[1], 1, reason_b, [node_a_id], CHANNEL_SAT);
}

#[test]
fn an_asset_htlc_is_not_forwarded() {
	let chanmon_cfgs = create_chanmon_cfgs(3);
	let node_cfgs = create_node_cfgs(3, &chanmon_cfgs);
	let configs = [Some(asset_config(true)), Some(asset_config(false)), Some(asset_config(false))];
	let node_chanmgrs = create_node_chanmgrs(3, &node_cfgs, &configs);
	let nodes = create_network(3, &node_cfgs, &node_chanmgrs);
	let _ = provide_anchor_reserves(&nodes);

	let node_a_id = nodes[0].node.get_our_node_id();
	let node_b_id = nodes[1].node.get_our_node_id();
	let node_c_id = nodes[2].node.get_our_node_id();
	let (asset_chan_id, _) = open_asset_channel(&nodes, 0, 1);
	let (_, _, btc_chan_id, _) =
		create_announced_chan_between_nodes_with_value(&nodes, 1, 2, CHANNEL_SAT, PUSH_MSAT);

	let (mut route, payment_hash, _, payment_secret) =
		get_route_and_payment_hash!(nodes[0], nodes[2], CARRIER_SAT * 1000);
	assert_eq!(route.paths[0].hops.len(), 2);
	route.paths[0].hops[0].asset_amount = Some(300);
	let onion = RecipientOnionFields::secret_only(payment_secret);
	let id = PaymentId(payment_hash.0);
	nodes[0].node.send_payment_with_route(route, payment_hash, onion, id).unwrap();
	check_added_monitors!(nodes[0], 1);

	let mut events = nodes[0].node.get_and_clear_pending_msg_events();
	assert_eq!(events.len(), 1);
	if let MessageSendEvent::UpdateHTLCs { updates, .. } = events.pop().unwrap() {
		assert_eq!(updates.update_add_htlcs[0].asset_amount, Some(300));
		nodes[1].node.handle_update_add_htlc(node_a_id, &updates.update_add_htlcs[0]);
		check_added_monitors(&nodes[1], 0);
		commitment_signed_dance!(nodes[1], nodes[0], &updates.commitment_signed, false);
	} else {
		panic!("Unexpected event");
	}

	expect_and_process_pending_htlcs(&nodes[1], false);
	let events = nodes[1].node.get_and_clear_pending_events();
	let fail =
		HTLCHandlingFailureType::Forward { node_id: Some(node_c_id), channel_id: btc_chan_id };
	expect_htlc_failure_conditions(events, &[fail]);
	check_added_monitors(&nodes[1], 1);

	let mut events = nodes[1].node.get_and_clear_pending_msg_events();
	assert_eq!(events.len(), 1);
	if let MessageSendEvent::UpdateHTLCs { updates, .. } = events.pop().unwrap() {
		nodes[0].node.handle_update_fail_htlc(node_b_id, &updates.update_fail_htlcs[0]);
		check_added_monitors(&nodes[0], 0);
		commitment_signed_dance!(nodes[0], nodes[1], &updates.commitment_signed, false);
	} else {
		panic!("Unexpected event");
	}
	expect_payment_failed!(nodes[0], payment_hash, false);

	assert!(nodes[2].node.get_and_clear_pending_msg_events().is_empty());
	let opened = vec![(CHANNEL_SAT - PUSH_MSAT / 1000, FUNDING_ASSET)];
	for node in nodes[..2].iter() {
		assert_eq!(holder_shares(node, asset_chan_id), opened);
	}
	assert_eq!(asset_balance(&nodes[0], asset_chan_id), (FUNDING_ASSET, 0));
	assert_eq!(asset_balance(&nodes[1], asset_chan_id), (0, 0));
}

#[test]
fn an_acceptor_takes_no_asset_before_it_has_verified_the_funding() {
	let chanmon_cfgs = create_chanmon_cfgs(2);
	let node_cfgs = create_node_cfgs(2, &chanmon_cfgs);
	let configs = [Some(asset_config(true)), Some(asset_config(false))];
	let persister;
	let new_chain_monitor;
	let node_chanmgrs = create_node_chanmgrs(2, &node_cfgs, &configs);
	let node_b_reloaded;
	let mut nodes = create_network(2, &node_cfgs, &node_chanmgrs);
	let _ = provide_anchor_reserves(&nodes);

	let node_a_id = nodes[0].node.get_our_node_id();
	let node_b_id = nodes[1].node.get_our_node_id();
	let (_, _, chan_id, funding_tx) =
		create_announced_chan_between_nodes_with_value(&nodes, 0, 1, CHANNEL_SAT, PUSH_MSAT);
	let details = |node: &Node| {
		node.node
			.asset_channels()
			.into_iter()
			.find(|channel| channel.channel_id == chan_id)
			.unwrap()
	};
	for (node, verified) in [(&nodes[0], true), (&nodes[1], false)] {
		let channel = details(node);
		assert_eq!(channel.funding_txo.unwrap().txid, funding_tx.compute_txid());
		assert_eq!(channel.funding_verified, verified);
	}

	let (mut route, payment_hash, _, payment_secret) =
		get_route_and_payment_hash!(nodes[0], nodes[1], CARRIER_SAT * 1000);
	route.paths[0].hops[0].asset_amount = Some(300);
	let onion = RecipientOnionFields::secret_only(payment_secret);
	let id = PaymentId(payment_hash.0);
	nodes[0].node.send_payment_with_route(route, payment_hash, onion, id).unwrap();
	check_added_monitors!(nodes[0], 1);
	let updates = get_htlc_update_msgs!(nodes[0], node_b_id);
	nodes[1].node.handle_update_add_htlc(node_a_id, &updates.update_add_htlcs[0]);
	check_added_monitors(&nodes[1], 0);
	commitment_signed_dance!(nodes[1], nodes[0], &updates.commitment_signed, false);

	expect_and_process_pending_htlcs(&nodes[1], false);
	let events = nodes[1].node.get_and_clear_pending_events();
	expect_htlc_failure_conditions(events, &[HTLCHandlingFailureType::Receive { payment_hash }]);
	check_added_monitors(&nodes[1], 1);
	let updates = get_htlc_update_msgs!(nodes[1], node_a_id);
	nodes[0].node.handle_update_fail_htlc(node_b_id, &updates.update_fail_htlcs[0]);
	check_added_monitors(&nodes[0], 0);
	commitment_signed_dance!(nodes[0], nodes[1], &updates.commitment_signed, false);
	expect_payment_failed!(nodes[0], payment_hash, false);
	let opened = vec![(CHANNEL_SAT - PUSH_MSAT / 1000, FUNDING_ASSET)];
	for node in nodes.iter() {
		assert_eq!(holder_shares(node, chan_id), opened);
	}
	assert_eq!(asset_balance(&nodes[1], chan_id), (0, 0));

	nodes[1].node.confirm_asset_funding(&node_a_id, &chan_id).unwrap();
	nodes[0].node.peer_disconnected(node_b_id);
	let monitor = get_monitor!(nodes[1], chan_id).encode();
	let manager = nodes[1].node.encode();
	reload_node!(
		nodes[1],
		asset_config(false),
		&manager,
		&[&monitor],
		persister,
		new_chain_monitor,
		node_b_reloaded
	);
	assert!(details(&nodes[1]).funding_verified);
	reconnect_nodes(ReconnectArgs::new(&nodes[0], &nodes[1]));

	let (preimage, _) = send_asset_payment(&nodes[0], &nodes[1], 300);
	claim_payment(&nodes[0], &[&nodes[1]], preimage);
	assert_eq!(asset_balance(&nodes[0], chan_id), (FUNDING_ASSET - 300, 0));
	assert_eq!(asset_balance(&nodes[1], chan_id), (300, 0));
}

fn relay_signed_asset_claim(
	node: &Node, spent: &Transaction, value_sat: u64, wallet_tx: &Transaction,
) -> Transaction {
	assert!(node.tx_broadcaster.txn_broadcast().is_empty(), "never broadcast alone");
	let events = node.chain_monitor.chain_monitor.get_and_clear_pending_events();
	assert_eq!(events.len(), 1, "{events:?}");
	let claim_tx = match &events[0] {
		Event::BumpTransaction(bump @ BumpTransactionEvent::SignedAssetClaim { claim_tx, .. }) => {
			node.bump_tx_handler.handle_event(bump);
			claim_tx.clone()
		},
		event => panic!("expected a signed asset claim, not {event:?}"),
	};
	check_spends!(claim_tx, spent);
	assert_eq!(claim_tx.version, Version::non_standard(3));
	assert_eq!(claim_tx.output.len(), 2);
	assert_eq!(claim_tx.output[0].value, Amount::from_sat(value_sat), "no fee");
	assert_eq!(claim_tx.output[1].value, Amount::ZERO);
	assert_eq!(claim_tx.output[1].script_pubkey, shared_anchor_script_pubkey());

	let txn = node.tx_broadcaster.txn_broadcast();
	assert_eq!(txn.len(), 2);
	assert_eq!(txn[0], claim_tx);
	check_spends!(txn[1], claim_tx, wallet_tx);
	claim_tx
}

#[test]
fn an_asset_htlc_on_the_counterpartys_commitment_is_claimed_with_a_p2a_child() {
	let chanmon_cfgs = create_chanmon_cfgs(2);
	let node_cfgs = create_node_cfgs(2, &chanmon_cfgs);
	let configs = [Some(asset_config(true)), Some(asset_config(false))];
	let node_chanmgrs = create_node_chanmgrs(2, &node_cfgs, &configs);
	let nodes = create_network(2, &node_cfgs, &node_chanmgrs);
	let wallet_tx = provide_anchor_reserves(&nodes);

	let node_a_id = nodes[0].node.get_our_node_id();
	let node_b_id = nodes[1].node.get_our_node_id();
	let (chan_id, funding_tx) = open_asset_channel(&nodes, 0, 1);

	let (mut route, payment_hash, preimage, payment_secret) =
		get_route_and_payment_hash!(nodes[0], nodes[1], CARRIER_SAT * 1000);
	route.paths[0].hops[0].asset_amount = Some(300);
	let onion = RecipientOnionFields::secret_only(payment_secret);
	let id = PaymentId(payment_hash.0);
	nodes[0].node.send_payment_with_route(route, payment_hash, onion, id).unwrap();
	check_added_monitors!(nodes[0], 1);
	let updates = get_htlc_update_msgs!(nodes[0], node_b_id);
	nodes[1].node.handle_update_add_htlc(node_a_id, &updates.update_add_htlcs[0]);
	commitment_signed_dance!(nodes[1], nodes[0], updates.commitment_signed, false);
	expect_and_process_pending_htlcs(&nodes[1], false);
	expect_payment_claimable!(nodes[1], payment_hash, payment_secret, CARRIER_SAT * 1000);
	nodes[1].node.claim_funds(preimage);
	get_htlc_update_msgs!(nodes[1], node_a_id);
	check_added_monitors!(nodes[1], 1);
	expect_payment_claimed!(nodes[1], payment_hash, CARRIER_SAT * 1000);

	let message = "Channel force-closed".to_owned();
	nodes[0]
		.node
		.force_close_broadcasting_latest_txn(&chan_id, &node_b_id, message.clone())
		.unwrap();
	check_added_monitors!(nodes[0], 1);
	check_closed_broadcast!(nodes[0], true);
	let reason = ClosureReason::HolderForceClosed { broadcasted_latest_txn: Some(true), message };
	check_closed_event!(nodes[0], 1, reason, [node_b_id], CHANNEL_SAT);
	handle_bump_close_event(&nodes[0]);
	let txn = nodes[0].tx_broadcaster.unique_txn_broadcast();
	assert_eq!(txn.len(), 2);
	let commitment_tx = txn[0].clone();
	check_spends!(commitment_tx, funding_tx);
	assert!(asset_shares(&commitment_tx).contains(&(CARRIER_SAT, 300)));

	mine_transaction(&nodes[1], &commitment_tx);
	check_closed_broadcast!(nodes[1], true);
	check_added_monitors!(nodes[1], 1);
	check_closed_event!(
		nodes[1],
		1,
		ClosureReason::CommitmentTxConfirmed,
		[node_a_id],
		CHANNEL_SAT
	);
	relay_signed_asset_claim(&nodes[1], &commitment_tx, CARRIER_SAT, &wallet_tx);
}

#[test]
fn an_asset_htlc_timeout_is_dropped_once_the_counterparty_claims_the_htlc() {
	let chanmon_cfgs = create_chanmon_cfgs(2);
	let node_cfgs = create_node_cfgs(2, &chanmon_cfgs);
	let configs = [Some(asset_config(true)), Some(asset_config(false))];
	let node_chanmgrs = create_node_chanmgrs(2, &node_cfgs, &configs);
	let nodes = create_network(2, &node_cfgs, &node_chanmgrs);
	let wallet_tx = provide_anchor_reserves(&nodes);

	let node_a_id = nodes[0].node.get_our_node_id();
	let node_b_id = nodes[1].node.get_our_node_id();
	let (chan_id, funding_tx) = open_asset_channel(&nodes, 0, 1);

	let (preimage, payment_hash) = send_asset_payment(&nodes[0], &nodes[1], 300);
	nodes[1].node.claim_funds(preimage);
	get_htlc_update_msgs!(nodes[1], node_a_id);
	check_added_monitors!(nodes[1], 1);
	expect_payment_claimed!(nodes[1], payment_hash, CARRIER_SAT * 1000);

	let message = "Channel force-closed".to_owned();
	nodes[0]
		.node
		.force_close_broadcasting_latest_txn(&chan_id, &node_b_id, message.clone())
		.unwrap();
	check_added_monitors!(nodes[0], 1);
	check_closed_broadcast!(nodes[0], true);
	let reason = ClosureReason::HolderForceClosed { broadcasted_latest_txn: Some(true), message };
	check_closed_event!(nodes[0], 1, reason, [node_b_id], CHANNEL_SAT);
	handle_bump_close_event(&nodes[0]);
	let commitment_tx = nodes[0].tx_broadcaster.unique_txn_broadcast()[0].clone();
	check_spends!(commitment_tx, funding_tx);
	mine_transaction(&nodes[0], &commitment_tx);
	assert!(signed_asset_claims(&nodes[0]).is_empty(), "the HTLC-timeout waits on the expiry");
	nodes[0].tx_broadcaster.txn_broadcast();

	mine_transaction(&nodes[1], &commitment_tx);
	check_closed_broadcast!(nodes[1], true);
	check_added_monitors!(nodes[1], 1);
	let reason = ClosureReason::CommitmentTxConfirmed;
	check_closed_event!(nodes[1], 1, reason, [node_a_id], CHANNEL_SAT);
	let claim_tx = relay_signed_asset_claim(&nodes[1], &commitment_tx, CARRIER_SAT, &wallet_tx);
	mine_transaction(&nodes[0], &claim_tx);
	expect_payment_sent(&nodes[0], preimage, None, true, true);

	connect_blocks(&nodes[0], TEST_FINAL_CLTV + ANTI_REORG_DELAY);
	assert!(signed_asset_claims(&nodes[0]).is_empty());
	assert!(nodes[0].tx_broadcaster.txn_broadcast().is_empty());
}

#[test]
fn a_replayed_preimage_does_not_reclaim_a_resolved_asset_htlc() {
	let chanmon_cfgs = create_chanmon_cfgs(2);
	let node_cfgs = create_node_cfgs(2, &chanmon_cfgs);
	let configs = [Some(asset_config(true)), Some(asset_config(false))];
	let node_chanmgrs = create_node_chanmgrs(2, &node_cfgs, &configs);
	let nodes = create_network(2, &node_cfgs, &node_chanmgrs);
	let wallet_tx = provide_anchor_reserves(&nodes);

	let node_a_id = nodes[0].node.get_our_node_id();
	let node_b_id = nodes[1].node.get_our_node_id();
	let (chan_id, funding_tx) = open_asset_channel(&nodes, 0, 1);

	let (preimage, payment_hash) = send_asset_payment(&nodes[0], &nodes[1], 300);
	nodes[1].node.claim_funds(preimage);
	get_htlc_update_msgs!(nodes[1], node_a_id);
	check_added_monitors!(nodes[1], 1);
	expect_payment_claimed!(nodes[1], payment_hash, CARRIER_SAT * 1000);

	let message = "Channel force-closed".to_owned();
	nodes[0]
		.node
		.force_close_broadcasting_latest_txn(&chan_id, &node_b_id, message.clone())
		.unwrap();
	check_added_monitors!(nodes[0], 1);
	check_closed_broadcast!(nodes[0], true);
	let reason = ClosureReason::HolderForceClosed { broadcasted_latest_txn: Some(true), message };
	check_closed_event!(nodes[0], 1, reason, [node_b_id], CHANNEL_SAT);
	handle_bump_close_event(&nodes[0]);
	let commitment_tx = nodes[0].tx_broadcaster.unique_txn_broadcast()[0].clone();
	check_spends!(commitment_tx, funding_tx);
	mine_transaction(&nodes[0], &commitment_tx);
	assert!(signed_asset_claims(&nodes[0]).is_empty(), "the HTLC-timeout waits on the expiry");
	nodes[0].tx_broadcaster.txn_broadcast();

	mine_transaction(&nodes[1], &commitment_tx);
	check_closed_broadcast!(nodes[1], true);
	check_added_monitors!(nodes[1], 1);
	let reason = ClosureReason::CommitmentTxConfirmed;
	check_closed_event!(nodes[1], 1, reason, [node_a_id], CHANNEL_SAT);
	let claim_tx = relay_signed_asset_claim(&nodes[1], &commitment_tx, CARRIER_SAT, &wallet_tx);
	mine_transaction(&nodes[0], &claim_tx);
	expect_payment_sent(&nodes[0], preimage, None, true, true);
	mine_transaction(&nodes[1], &claim_tx);
	for node in nodes.iter() {
		connect_blocks(node, ANTI_REORG_DELAY);
		signed_asset_claims(node);
		node.tx_broadcaster.txn_broadcast();
	}

	for node in nodes.iter() {
		get_monitor!(node, chan_id).provide_payment_preimage_unsafe_legacy(
			&payment_hash,
			&preimage,
			&node.tx_broadcaster,
			&LowerBoundedFeeEstimator::new(node.fee_estimator),
			&node.logger,
		);
	}
	for node in nodes.iter() {
		connect_blocks(node, TEST_FINAL_CLTV);
		assert!(signed_asset_claims(node).is_empty());
		assert!(node.tx_broadcaster.txn_broadcast().is_empty());
	}
}

#[test]
fn a_replayed_preimage_does_not_reclaim_an_asset_htlc_whose_success_awaits_its_csv() {
	let chanmon_cfgs = create_chanmon_cfgs(2);
	let node_cfgs = create_node_cfgs(2, &chanmon_cfgs);
	let configs = [Some(asset_config(true)), Some(asset_config(false))];
	let node_chanmgrs = create_node_chanmgrs(2, &node_cfgs, &configs);
	let nodes = create_network(2, &node_cfgs, &node_chanmgrs);
	let _ = provide_anchor_reserves(&nodes);

	let node_a_id = nodes[0].node.get_our_node_id();
	let (chan_id, funding_tx) = open_asset_channel(&nodes, 0, 1);

	let (preimage, payment_hash) = send_asset_payment(&nodes[0], &nodes[1], 300);
	nodes[1].node.claim_funds(preimage);
	get_htlc_update_msgs!(nodes[1], node_a_id);
	check_added_monitors!(nodes[1], 1);
	expect_payment_claimed!(nodes[1], payment_hash, CARRIER_SAT * 1000);

	let message = "Channel force-closed".to_owned();
	nodes[1]
		.node
		.force_close_broadcasting_latest_txn(&chan_id, &node_a_id, message.clone())
		.unwrap();
	check_added_monitors!(nodes[1], 1);
	check_closed_broadcast!(nodes[1], true);
	let reason = ClosureReason::HolderForceClosed { broadcasted_latest_txn: Some(true), message };
	check_closed_event!(nodes[1], 1, reason, [node_a_id], CHANNEL_SAT);
	handle_bump_close_event(&nodes[1]);
	let commitment_tx = nodes[1].tx_broadcaster.unique_txn_broadcast()[0].clone();
	check_spends!(commitment_tx, funding_tx);
	mine_transaction(&nodes[1], &commitment_tx);
	let success_tx = signed_asset_claims(&nodes[1]).pop().expect("the HTLC-success");
	check_spends!(success_tx, commitment_tx);
	nodes[1].tx_broadcaster.txn_broadcast();
	mine_transaction(&nodes[1], &success_tx);
	connect_blocks(&nodes[1], ANTI_REORG_DELAY);
	signed_asset_claims(&nodes[1]);
	nodes[1].tx_broadcaster.txn_broadcast();

	get_monitor!(nodes[1], chan_id).provide_payment_preimage_unsafe_legacy(
		&payment_hash,
		&preimage,
		&nodes[1].tx_broadcaster,
		&LowerBoundedFeeEstimator::new(nodes[1].fee_estimator),
		&nodes[1].logger,
	);
	connect_blocks(&nodes[1], 3);
	assert!(signed_asset_claims(&nodes[1]).is_empty());
	assert!(nodes[1].tx_broadcaster.txn_broadcast().is_empty());
}

#[test]
fn a_revoked_asset_commitment_is_punished_with_a_p2a_child() {
	let chanmon_cfgs = create_chanmon_cfgs(2);
	let node_cfgs = create_node_cfgs(2, &chanmon_cfgs);
	let configs = [Some(asset_config(true)), Some(asset_config(false))];
	let node_chanmgrs = create_node_chanmgrs(2, &node_cfgs, &configs);
	let nodes = create_network(2, &node_cfgs, &node_chanmgrs);
	let wallet_tx = provide_anchor_reserves(&nodes);

	let node_a_id = nodes[0].node.get_our_node_id();
	let (chan_id, _) = open_asset_channel(&nodes, 0, 1);

	let revoked_tx = get_local_commitment_txn!(nodes[0], chan_id)[0].clone();
	let (preimage, _) = send_asset_payment(&nodes[0], &nodes[1], 400);
	claim_payment(&nodes[0], &[&nodes[1]], preimage);

	let funder_sat = CHANNEL_SAT - PUSH_MSAT / 1000;
	assert_eq!(asset_shares(&revoked_tx), vec![(funder_sat, FUNDING_ASSET)]);
	mine_transaction(&nodes[1], &revoked_tx);
	check_closed_broadcast!(nodes[1], true);
	check_added_monitors!(nodes[1], 1);
	check_closed_event!(
		nodes[1],
		1,
		ClosureReason::CommitmentTxConfirmed,
		[node_a_id],
		CHANNEL_SAT
	);
	relay_signed_asset_claim(&nodes[1], &revoked_tx, funder_sat, &wallet_tx);
}

fn signed_asset_claims(node: &Node) -> Vec<Transaction> {
	let events = node.chain_monitor.chain_monitor.get_and_clear_pending_events();
	events
		.into_iter()
		.filter_map(|event| match event {
			Event::BumpTransaction(BumpTransactionEvent::SignedAssetClaim { claim_tx, .. }) => {
				Some(claim_tx)
			},
			_ => None,
		})
		.collect()
}

#[test]
fn a_tower_holds_the_claims_the_node_would_make_of_a_revoked_asset_commitment() {
	let mut chanmon_cfgs = create_chanmon_cfgs(2);
	chanmon_cfgs[1].keys_manager.disable_revocation_policy_check = true;
	let node_cfgs = create_node_cfgs(2, &chanmon_cfgs);
	let configs = [Some(asset_config(true)), Some(asset_config(false))];
	let persister;
	let new_chain_monitor;
	let node_chanmgrs = create_node_chanmgrs(2, &node_cfgs, &configs);
	let node_b_reloaded;
	let mut nodes = create_network(2, &node_cfgs, &node_chanmgrs);
	let _ = provide_anchor_reserves(&nodes);

	let node_a_id = nodes[0].node.get_our_node_id();
	let node_b_id = nodes[1].node.get_our_node_id();
	let (chan_id, _) = open_asset_channel(&nodes, 0, 1);
	let stale_manager = nodes[1].node.encode();

	let (preimage, payment_hash) = send_asset_payment(&nodes[0], &nodes[1], 300);
	let stale_monitor = get_monitor!(nodes[1], chan_id).encode();
	claim_payment(&nodes[0], &[&nodes[1]], preimage);

	reload_node!(
		nodes[1],
		asset_config(false),
		&stale_manager,
		&[&stale_monitor],
		persister,
		new_chain_monitor,
		node_b_reloaded
	);
	get_monitor!(nodes[1], chan_id).provide_payment_preimage_unsafe_legacy(
		&payment_hash,
		&preimage,
		&node_cfgs[1].tx_broadcaster,
		&LowerBoundedFeeEstimator::new(node_cfgs[1].fee_estimator),
		&nodes[1].logger,
	);
	let reason = ClosureReason::OutdatedChannelManager;
	check_closed_event!(&nodes[1], 1, reason, [node_a_id], CHANNEL_SAT);
	check_added_monitors(&nodes[1], 1);
	handle_bump_close_event(&nodes[1]);
	let txn = nodes[1].tx_broadcaster.txn_broadcast();
	assert_eq!(txn.len(), 2);
	let (revoked_tx, anchor_tx) = (txn[0].clone(), txn[1].clone());
	let revoked_txid = revoked_tx.compute_txid();

	let claims = {
		let monitor = get_monitor!(nodes[0], chan_id);
		let updates = nodes[0].chain_monitor.monitor_updates.lock().unwrap();
		let commitments: Vec<_> = updates[&chan_id]
			.iter()
			.flat_map(|update| monitor.counterparty_commitment_txs_from_update(update))
			.collect();
		let latest = commitments.last().unwrap();
		assert!(monitor.sign_asset_justice_claims(latest).is_err(), "not revoked yet");
		let revoked = commitments.iter().find(|tx| tx.trust().txid() == revoked_txid).unwrap();
		monitor.sign_asset_justice_claims(revoked).unwrap()
	};
	assert_eq!(claims.len(), 3, "to_local, the HTLC output and its second stage");
	for claim in &claims {
		assert_eq!(claim.version, Version::non_standard(3));
		assert_eq!(claim.input.len(), 1);
		assert_eq!(claim.output.len(), 2);
		assert_eq!(claim.output[1].value, Amount::ZERO);
		assert_eq!(claim.output[1].script_pubkey, shared_anchor_script_pubkey());
	}
	check_spends!(claims[0], revoked_tx);
	check_spends!(claims[1], revoked_tx);
	assert_eq!(claims[0].output[0].value, Amount::from_sat(PUSH_MSAT / 1000));
	assert_eq!(claims[1].output[0].value, Amount::from_sat(CARRIER_SAT));
	assert_eq!(claims[2].output[0].value, Amount::from_sat(CARRIER_SAT));
	let second_stage_txid = claims[2].input[0].previous_output.txid;
	assert_ne!(second_stage_txid, revoked_txid);

	for node in &nodes {
		mine_transactions(node, &[&revoked_tx, &anchor_tx]);
	}

	check_closed_broadcast!(nodes[0], true);
	check_added_monitors!(nodes[0], 1);
	let reason = ClosureReason::CommitmentTxConfirmed;
	check_closed_event!(nodes[0], 1, reason, [node_b_id], CHANNEL_SAT);
	let mut own: Vec<_> =
		signed_asset_claims(&nodes[0]).iter().map(|tx| tx.compute_txid()).collect();
	let mut towers: Vec<_> = claims[..2].iter().map(|tx| tx.compute_txid()).collect();
	own.sort();
	towers.sort();
	assert_eq!(own, towers);

	let second_stages = signed_asset_claims(&nodes[1]);
	assert_eq!(second_stages.len(), 1);
	assert_eq!(second_stages[0].compute_txid(), second_stage_txid);
	check_spends!(claims[2], second_stages[0]);
}

#[test]
fn a_cooperative_close_with_the_acceptor_at_exactly_one_carrier() {
	let chanmon_cfgs = create_chanmon_cfgs(2);
	let node_cfgs = create_node_cfgs(2, &chanmon_cfgs);
	let configs = [Some(asset_config(true)), Some(asset_config(false))];
	let node_chanmgrs = create_node_chanmgrs(2, &node_cfgs, &configs);
	let nodes = create_network(2, &node_cfgs, &node_chanmgrs);
	let _ = provide_anchor_reserves(&nodes);

	let node_a_id = nodes[0].node.get_our_node_id();
	let node_b_id = nodes[1].node.get_our_node_id();
	let (_, _, chan_id, funding_tx) = create_announced_chan_between_nodes_with_value(
		&nodes,
		0,
		1,
		CHANNEL_SAT,
		CARRIER_SAT * 1000,
	);
	nodes[1].node.confirm_asset_funding(&node_a_id, &chan_id).unwrap();

	let (preimage, _) = send_asset_payment(&nodes[0], &nodes[1], 15);
	claim_payment(&nodes[0], &[&nodes[1]], preimage);
	let paid = vec![(CARRIER_SAT, 15), (CHANNEL_SAT - CARRIER_SAT, FUNDING_ASSET - 15)];
	for node in nodes.iter() {
		assert_eq!(holder_shares(node, chan_id), paid);
	}

	let closing_tx = close_channel(&nodes[0], &nodes[1], &chan_id, funding_tx, true).2;
	let closed = asset_shares(&closing_tx);
	assert_eq!(closed.len(), 2);
	assert_eq!(closed[0], (CARRIER_SAT, 15));
	assert_eq!(closed[1].1, FUNDING_ASSET - 15);
	assert!(closed[1].0 < CHANNEL_SAT - CARRIER_SAT);
	let reason_a = ClosureReason::CounterpartyInitiatedCooperativeClosure;
	check_closed_event!(nodes[0], 1, reason_a, [node_b_id], CHANNEL_SAT);
	let reason_b = ClosureReason::LocallyInitiatedCooperativeClosure;
	check_closed_event!(nodes[1], 1, reason_b, [node_a_id], CHANNEL_SAT);
}
