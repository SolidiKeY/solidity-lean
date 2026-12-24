// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/Governance/Ownable2Step.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-corpus-v2/Governance.json. No execution or reachability claim.
contract Ownable2StepState is Ownable2Step {
    function scenario() public {
        transferOwnership(address(3));
    }

    function run() external {
        scenario();
    }
}
