// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/Inheritance/SuperInConstructor.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/Inheritance.json. No execution or reachability claim.
contract SuperInConstructorState is D {
    function scenario() public {
        f();
    }

    function run() external {
        scenario();
    }
}
