// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/DataStructures/EnumerableSet.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/DataStructures.json. No execution or reachability claim.
contract EnumerableSetState is EnumerableSet {
    function scenario() public {
        contains(5);
    }

    function run() external {
        scenario();
    }
}
