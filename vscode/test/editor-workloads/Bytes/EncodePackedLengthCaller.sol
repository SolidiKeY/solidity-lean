// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/Bytes/EncodePackedLength.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract EncodePackedLengthWorkload is EncodePackedLength {
    function scenario(int16 a, bytes1 b, uint16 c) public pure {
        packedValues(a, b, c);
    }

    function run() external pure {
        scenario(-1, 0x42, 3);
    }
}
