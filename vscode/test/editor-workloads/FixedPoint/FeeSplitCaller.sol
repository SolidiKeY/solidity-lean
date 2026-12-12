// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/FixedPoint/FeeSplit.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract FeeSplitWorkload is FeeSplit {
    function scenario(uint256 totalReceived, uint256 shares, uint256 totalShares, uint256 alreadyReleased) public pure {
        pendingPayment(totalReceived, shares, totalShares, alreadyReleased);
    }

    function run() external pure {
        scenario(100, 1, 2, 10);
    }
}
