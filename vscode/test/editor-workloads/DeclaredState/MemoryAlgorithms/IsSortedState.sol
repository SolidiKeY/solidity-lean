// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/MemoryAlgorithms/IsSorted.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/MemoryAlgorithms.json. No execution or reachability claim.
contract IsSortedState is IsSorted {
    uint256[] values;

    function scenario() public {
        isSorted(values);
    }

    function run() external {
        scenario();
    }
}
