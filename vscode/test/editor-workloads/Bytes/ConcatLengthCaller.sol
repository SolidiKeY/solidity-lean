// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/Bytes/ConcatLength.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract ConcatLengthWorkload is ConcatLength {
    function scenario(bytes calldata bc, string memory sm, bytes16 b) public view {
        f(bc, sm, b);
    }

    function run() external view {
        scenario(msg.data, "ab", bytes16(0));
    }
}
