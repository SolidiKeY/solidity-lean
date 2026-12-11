// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/DataStructures/RingBuffer.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract RingBufferWorkload is RingBuffer {
    function scenario(bytes32 value) public {
        push(value);
    }

    function run() external {
        scenario(bytes32(0));
    }
}
