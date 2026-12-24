// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/Algorithms/LinearSearch.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/Algorithms.json. No execution or reachability claim.
contract LinearSearchState is LinearSearch {
    uint256[] values;
    uint256 wanted;

    function scenario() public {
        find(values, wanted);
    }

    function run() external {
        scenario();
    }
}
