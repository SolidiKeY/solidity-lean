// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/DataStructures/LinkedList.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract LinkedListWorkload is LinkedList {
    function scenario(uint256 _node, uint256 _new) public {
        insertAfter(_node, _new);
    }

    function run() external {
        scenario(0, 1);
    }
}
