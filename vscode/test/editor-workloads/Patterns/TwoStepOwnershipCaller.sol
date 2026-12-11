// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/Patterns/TwoStepOwnership.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract TwoStepOwnershipWorkload is Unitroller {
    function scenario(address newPendingAdmin) public {
        _setPendingAdmin(newPendingAdmin);
    }

    function run() external {
        scenario(address(1));
    }
}
