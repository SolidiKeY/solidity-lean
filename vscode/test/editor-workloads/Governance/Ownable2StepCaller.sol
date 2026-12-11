// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/Governance/Ownable2Step.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract Ownable2StepWorkload is Ownable2Step {
    function scenario(address newOwner) public {
        _transferOwnership(newOwner);
    }

    function run() external {
        scenario(address(1));
    }
}
