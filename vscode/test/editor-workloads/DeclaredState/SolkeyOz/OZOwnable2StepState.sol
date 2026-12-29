// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/SolkeyOz/OZOwnable2Step.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/SolkeyOz.json. No execution or reachability claim.
contract OZOwnable2StepState is OZOwnable2Step {
    constructor() OZOwnable2Step(address(4097)) {}

    function scenario() public {
        transferOwnership(address(4099));
    }

    function run() external {
        scenario();
    }
}
