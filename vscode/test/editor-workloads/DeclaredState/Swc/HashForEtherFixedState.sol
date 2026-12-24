// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/Swc/HashForEtherFixed.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/Swc.json. No execution or reachability claim.
contract HashForEtherFixedState is HashForEther {
    function scenario() public {
        withdrawWinnings();
    }

    function run() external {
        scenario();
    }
}
