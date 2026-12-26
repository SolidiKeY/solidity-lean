// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/Inheritance/ModifierOverride.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/Inheritance.json. No execution or reachability claim.
contract ModifierOverrideState is C {
    function scenario() public {
        f2();
    }

    function run() external {
        scenario();
    }
}
