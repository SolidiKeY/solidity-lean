// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/Bytes/StringEquality.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/Bytes.json. No execution or reachability claim.
contract StringEqualityState is StringEquality {
    string left;
    string right;

    function scenario() public {
        equal(left, right);
    }

    function run() external {
        scenario();
    }
}
