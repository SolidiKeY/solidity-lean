// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/TokenExtensions/FeeOnTransfer.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract FeeOnTransferWorkload is TransferFeeToken(1, 1) {
    function scenario(address dst, uint256 wad) public {
        transfer(dst, wad);
    }

    function run() external {
        scenario(address(1), 1);
    }
}
