// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/Swc/HashForEther.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/Swc.json. No execution or reachability claim.
contract HashForEtherState is HashForEther {
    function scenario() public {
        withdrawWinnings();
    }

    function run() external {
        scenario();
    }
}
