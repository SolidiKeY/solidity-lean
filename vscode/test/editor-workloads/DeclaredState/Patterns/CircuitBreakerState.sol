// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/Patterns/CircuitBreaker.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/Patterns.json. No execution or reachability claim.
contract CircuitBreakerState is CircuitBreaker {
    function scenario() public {
        toggleContractActive();
    }

    function run() external {
        scenario();
    }
}
