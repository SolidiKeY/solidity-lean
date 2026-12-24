// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/Algorithms/FastExponentiation.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/Algorithms.json. No execution or reachability claim.
contract FastExponentiationState is FastExponentiation {
    uint256 factor;
    uint256 times;

    function scenario() public {
        power(factor, times);
    }

    function run() external {
        scenario();
    }
}
