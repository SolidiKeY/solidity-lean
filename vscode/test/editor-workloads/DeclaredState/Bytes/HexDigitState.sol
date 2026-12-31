// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/Bytes/HexDigit.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/Bytes.json. No execution or reachability claim.
contract HexDigitState is HexDigit {
    uint256 number;

    function scenario() public {
        hexDigit(number);
    }

    function run() external {
        scenario();
    }
}
