// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/Bytes/ConcatLength.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/Bytes.json. No execution or reachability claim.
contract ConcatLengthState is ConcatLength {
    function scenario() public {
        this.f(hex"0102", "ab", bytes16(0));
    }

    function run() external {
        scenario();
    }
}
