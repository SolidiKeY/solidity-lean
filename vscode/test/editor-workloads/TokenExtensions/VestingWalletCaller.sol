// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/TokenExtensions/VestingWallet.sol";

// Preparatory source workload: direct scalar forwarding into the imported
// original operation. No initial state, execution or historical identity claim.
contract VestingWalletWorkload is VestingWallet {
    constructor(address beneficiary, uint256 start, uint256 duration)
        VestingWallet(beneficiary, start, duration) {}

    function scenario(uint256 allocation, uint256 timestamp) public {
        _vestingSchedule(allocation, timestamp);
    }

    function run() external {
        scenario(100, 1);
    }
}
