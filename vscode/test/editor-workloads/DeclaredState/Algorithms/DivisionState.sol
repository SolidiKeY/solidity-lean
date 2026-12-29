// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/Algorithms/Division.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/Algorithms.json. No execution or reachability claim.
contract DivisionState is Division {
    uint256 dividend;
    uint256 divisor;

    function scenario() public {
        divide(dividend, divisor);
    }

    function run() external {
        scenario();
    }
}
