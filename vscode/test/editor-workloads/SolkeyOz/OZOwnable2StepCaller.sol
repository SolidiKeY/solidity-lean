// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/SolkeyOz/OZOwnable2Step.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract OZOwnable2StepWorkload is OZOwnable2Step(address(1)) {
    function scenario(address newOwner) public {
        _transferOwnership(newOwner);
    }

    function run() external {
        scenario(address(1));
    }
}
