use crate::ln::functional_test_utils::*;

#[test]
fn both_peers_read_the_same_settled_balance() {
	let chanmon_cfgs = create_chanmon_cfgs(2);
	let node_cfgs = create_node_cfgs(2, &chanmon_cfgs);
	let node_chanmgrs = create_node_chanmgrs(2, &node_cfgs, &[None, None]);
	let nodes = create_network(2, &node_cfgs, &node_chanmgrs);
	let chan_id = create_announced_chan_between_nodes(&nodes, 0, 1).2;
	let (id_0, id_1) = (nodes[0].node.get_our_node_id(), nodes[1].node.get_our_node_id());
	let read = |both: bool| {
		let a = nodes[0].node.settled_balance_msat(&id_1, &chan_id);
		let b = nodes[1].node.settled_balance_msat(&id_0, &chan_id);
		if both {
			assert_eq!(a, b.map(|(ours, theirs)| (theirs, ours)));
		}
		(a, b)
	};

	let (before, _) = read(true);
	let (ours, theirs) = before.unwrap();
	assert_eq!(ours + theirs, 100_000_000);

	let (preimage, ..) = route_payment(&nodes[0], &[&nodes[1]], 1_000_000);
	assert_eq!(read(false), (None, None));

	claim_payment(&nodes[0], &[&nodes[1]], preimage);
	let (after, _) = read(true);
	assert_eq!(after, Some((ours - 1_000_000, theirs + 1_000_000)));
}
