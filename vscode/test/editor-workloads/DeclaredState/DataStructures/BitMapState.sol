// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/DataStructures/BitMap.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/DataStructures.json. No execution or reachability claim.
contract BitMapState is BitMap {
    function scenario() public {
        set(5);
    }

    function run() external {
        scenario();
    }
}
