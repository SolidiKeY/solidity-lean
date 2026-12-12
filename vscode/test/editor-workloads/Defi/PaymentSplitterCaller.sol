// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/Defi/PaymentSplitter.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract PaymentSplitterWorkload is PaymentSplitter(new address[](2), new uint256[](2)) {
    function scenario(address payable account) public {
        release(account);
    }

    function run() external {
        scenario(payable(address(1)));
    }
}
