// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/SolkeyBench/SendingEther.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/SolkeyBench.json. No execution or reachability claim.
contract SendingEtherState is SendEther {
    address payable to;

    function scenario() public payable {
        sendViaTransfer(to);
    }

    function run() external payable {
        scenario();
    }
}
