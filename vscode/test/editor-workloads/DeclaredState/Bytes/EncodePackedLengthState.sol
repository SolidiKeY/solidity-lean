// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/Bytes/EncodePackedLength.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/Bytes.json. No execution or reachability claim.
contract EncodePackedLengthState is EncodePackedLength {
    int16 first;
    bytes1 second;
    uint16 third;

    function scenario() public {
        packedValues(first, second, third);
    }

    function run() external {
        scenario();
    }
}
