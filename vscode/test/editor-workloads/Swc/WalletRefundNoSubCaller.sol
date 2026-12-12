// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/Swc/WalletRefundNoSub.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract WalletRefundNoSubWorkload is Wallet {
    function scenario(uint256 amount) public {
        withdraw(amount);
    }

    function run() external {
        scenario(1);
    }
}
