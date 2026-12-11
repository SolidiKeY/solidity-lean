// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/Governance/Multisig.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract MultisigWorkload is Multisig(address(1), address(2), 1) {
    function scenario(uint256 id) public {
        confirm(id);
    }

    function run() external {
        scenario(0);
    }
}
