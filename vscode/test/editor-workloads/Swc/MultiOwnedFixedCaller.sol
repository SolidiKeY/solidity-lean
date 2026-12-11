// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/Swc/MultiOwnedFixed.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract MultiOwnedFixedWorkload {
    MultiOwnable target;

    function scenario(address _owner) public {
        target.newOwner(_owner);
    }

    function run() external {
        scenario(address(1));
    }
}
