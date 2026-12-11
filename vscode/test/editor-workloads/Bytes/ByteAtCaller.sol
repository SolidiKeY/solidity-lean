// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/Bytes/ByteAt.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract ByteAtWorkload is ByteAt {
    function scenario(uint256 i) public view {
        byteAt(i);
    }

    function run() external view {
        scenario(0);
    }
}
