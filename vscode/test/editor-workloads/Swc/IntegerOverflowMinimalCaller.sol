// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/Swc/IntegerOverflowMinimal.sol";

// Preparatory source workload: direct scalar forwarding into the imported
// original operation. No initial state, execution or historical identity claim.
contract IntegerOverflowMinimalWorkload is IntegerOverflowMinimal {
    function scenario(uint256 amount) public {
        run(amount);
    }

    function run() external {
        scenario(1);
    }
}
