// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/Algorithms/Reverse.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/Algorithms.json. No execution or reachability claim.
contract ReverseState is Reverse {
    function scenario() public {
        reverse();
    }

    function run() external {
        scenario();
    }
}
