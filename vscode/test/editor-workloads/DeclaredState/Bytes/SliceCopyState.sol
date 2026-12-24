// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/Bytes/SliceCopy.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/Bytes.json. No execution or reachability claim.
contract SliceCopyState is SliceCopy {
    function scenario() public {
        this.keep(hex"010203", 0, 2);
    }

    function run() external {
        scenario();
    }
}
