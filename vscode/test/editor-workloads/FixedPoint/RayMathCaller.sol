// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/FixedPoint/RayMath.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract RayMathWorkload is RayMath {
    function scenario(uint256 a, uint256 b) public pure {
        rayMul(a, b);
    }

    function run() external pure {
        scenario(1, 1);
    }
}
