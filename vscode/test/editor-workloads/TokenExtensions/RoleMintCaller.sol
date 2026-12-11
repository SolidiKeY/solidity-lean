// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/TokenExtensions/RoleMint.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract RoleMintWorkload is RoleMint {
    function scenario(uint256 role, address account) public {
        hasRole(role, account);
    }

    function run() external {
        scenario(1, address(1));
    }
}
