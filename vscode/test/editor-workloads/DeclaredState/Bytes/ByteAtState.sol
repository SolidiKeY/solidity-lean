// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/Bytes/ByteAt.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/Bytes.json. No execution or reachability claim.
contract ByteAtState is ByteAt {
    function scenario() public {
        byteAt(1);
    }

    function run() external {
        scenario();
    }
}
