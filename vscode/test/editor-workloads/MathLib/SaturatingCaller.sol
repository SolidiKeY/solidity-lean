// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/MathLib/Saturating.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract SaturatingWorkload is Saturating {
    function scenario(uint256 a, uint256 b) public pure {
        saturatingAdd(a, b);
    }

    function run() external pure {
        scenario(1, 2);
    }
}
