// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/FixedPoint/WadMath.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract WadMathWorkload is WadMath {
    function scenario(uint256 x, uint256 y, uint256 d) public pure {
        mulDivDown(x, y, d);
    }

    function run() external pure {
        scenario(6, 4, 3);
    }
}
