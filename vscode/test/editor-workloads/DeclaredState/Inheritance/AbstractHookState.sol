// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/Inheritance/AbstractHook.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/Inheritance.json. No execution or reachability claim.
contract AbstractHookState is C {
    function scenario() public {
        b();
    }

    function run() external {
        scenario();
    }
}
