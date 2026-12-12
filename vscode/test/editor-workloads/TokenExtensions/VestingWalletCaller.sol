// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/TokenExtensions/VestingWallet.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract VestingWalletWorkload is VestingWallet(address(1), 1, 1) {
    function scenario(uint256 totalAllocation, uint256 timestamp) public {
        _vestingSchedule(totalAllocation, timestamp);
    }

    function run() external {
        scenario(1, 1);
    }
}
