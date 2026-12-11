// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/Defi/RefundEscrow.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract RefundEscrowWorkload is RefundEscrow(address(1)) {
    function scenario(address payee) public {
        deposit(payee);
    }

    function run() external {
        scenario(address(1));
    }
}
