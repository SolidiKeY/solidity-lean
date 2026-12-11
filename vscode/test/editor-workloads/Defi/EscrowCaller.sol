// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/Defi/Escrow.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract EscrowWorkload is Escrow {
    function scenario(address payee) public view {
        depositsOf(payee);
    }

    function run() external view {
        scenario(address(1));
    }
}
