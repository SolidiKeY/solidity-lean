// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/Defi/VestingWallet.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract VestingWalletWorkload is VestingWallet(address(1), 1, 1) {
    function scenario(uint64 timestamp) public view {
        vestedAmount(timestamp);
    }

    function run() external view {
        scenario(1);
    }
}
