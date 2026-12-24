// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/SolkeyGames/SendEther.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/SolkeyGames.json. No execution or reachability claim.
contract SendEtherState is SendEther {
    address payable to;

    function scenario() public payable {
        sendViaTransfer(to);
    }

    function run() external payable {
        scenario();
    }
}
