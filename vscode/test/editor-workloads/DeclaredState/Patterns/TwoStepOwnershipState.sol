// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/Patterns/TwoStepOwnership.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/Patterns.json. No execution or reachability claim.
contract TwoStepOwnershipState is Unitroller {
    function scenario() public {
        _setPendingAdmin(address(4099));
    }

    function run() external {
        scenario();
    }
}
