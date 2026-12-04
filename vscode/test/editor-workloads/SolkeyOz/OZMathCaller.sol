// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/SolkeyOz/OZMath.sol";

// Preparatory source workload: direct scalar forwarding into the imported
// original operation. No initial state, execution or historical identity claim.
contract OZMathWorkload is OZMath {
    function scenario(uint256 a, uint256 b) public {
        average(a, b);
    }

    function run() external {
        scenario(4, 6);
    }
}
