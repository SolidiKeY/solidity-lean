// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/Patterns/RateLimiter.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract RateLimiterWorkload is RateLimiter(1, 1) {
    function scenario(uint amount) public {
        withdraw(amount);
    }

    function run() external {
        scenario(1);
    }
}
