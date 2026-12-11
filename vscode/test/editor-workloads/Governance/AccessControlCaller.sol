// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/Governance/AccessControl.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract AccessControlWorkload is AccessControl {
    function scenario(uint256 role, address account) public view {
        hasRole(role, account);
    }

    function run() external view {
        scenario(1, address(1));
    }
}
