// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/SolkeyOz/OZReentrancyGuard.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/SolkeyOz.json. No execution or reachability claim.
contract OZReentrancyGuardState is OZReentrancyGuard {
    function scenario() public {
        guardedCheckEntered();
    }

    function run() external {
        scenario();
    }
}
