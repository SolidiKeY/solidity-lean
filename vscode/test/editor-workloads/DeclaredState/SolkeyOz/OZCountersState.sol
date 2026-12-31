// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/SolkeyOz/OZCounters.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/SolkeyOz.json. No execution or reachability claim.
contract OZCountersState is OZCounters {
    function scenario() public {
        increment();
    }

    function run() external {
        scenario();
    }
}
