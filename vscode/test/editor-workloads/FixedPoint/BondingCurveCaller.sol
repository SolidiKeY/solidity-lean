// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/FixedPoint/BondingCurve.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract BondingCurveWorkload is BondingCurve {
    function scenario(uint256 tokenSupply) public view {
        getPoolBalance(tokenSupply);
    }

    function run() external view {
        scenario(2);
    }
}
