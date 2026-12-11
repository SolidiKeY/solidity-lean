// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/Governance/Ownable.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract OwnableWorkload is Ownable {
    function scenario(address newOwner) public {
        transferOwnership(newOwner);
    }

    function run() external {
        scenario(address(1));
    }
}
