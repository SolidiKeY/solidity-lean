// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/DataStructures/Stack.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/DataStructures.json. No execution or reachability claim.
contract StackState is Stack {
    function scenario() public {
        top();
    }

    function run() external {
        scenario();
    }
}
