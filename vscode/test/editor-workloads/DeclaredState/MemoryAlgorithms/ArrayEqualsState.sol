// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/MemoryAlgorithms/ArrayEquals.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/MemoryAlgorithms.json. No execution or reachability claim.
contract ArrayEqualsState is ArrayEquals {
    uint256[] left;
    uint256[] right;

    function scenario() public {
        equals(left, right);
    }

    function run() external {
        scenario();
    }
}
