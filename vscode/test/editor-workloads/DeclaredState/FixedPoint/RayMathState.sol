// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/FixedPoint/RayMath.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/FixedPoint.json. No execution or reachability claim.
contract RayMathState is RayMath {
    uint256 left;
    uint256 right;

    function scenario() public {
        rayMul(left, right);
    }

    function run() external {
        scenario();
    }
}
