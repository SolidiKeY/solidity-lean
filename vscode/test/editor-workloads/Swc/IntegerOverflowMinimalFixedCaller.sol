// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/Swc/IntegerOverflowMinimalFixed.sol";

// Preparatory source workload: direct scalar forwarding into the imported
// original operation. No initial state, execution or historical identity claim.
contract IntegerOverflowMinimalFixedWorkload is IntegerOverflowMinimal {
    function scenario(uint256 a, uint256 b) public {
        sub(a, b);
    }

    function run() external {
        scenario(4, 1);
    }
}
