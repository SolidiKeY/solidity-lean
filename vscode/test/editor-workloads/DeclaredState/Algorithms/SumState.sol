// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/Algorithms/Sum.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/Algorithms.json. No execution or reachability claim.
contract SumState is Sum {
    uint256[] values;

    function scenario() public {
        sum(values);
    }

    function run() external {
        scenario();
    }
}
