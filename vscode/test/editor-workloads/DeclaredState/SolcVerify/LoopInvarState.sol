// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/SolcVerify/LoopInvar.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/SolcVerify.json. No execution or reachability claim.
contract LoopInvarState is LoopInvar {
    function scenario() public {
        correct();
    }

    function run() external {
        scenario();
    }
}
