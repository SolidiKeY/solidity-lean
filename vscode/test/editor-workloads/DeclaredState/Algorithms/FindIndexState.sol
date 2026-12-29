// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/Algorithms/FindIndex.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/Algorithms.json. No execution or reachability claim.
contract FindIndexState is FindIndex {
    int256[] values;

    function scenario() public {
        firstNegative(values);
    }

    function run() external {
        scenario();
    }
}
