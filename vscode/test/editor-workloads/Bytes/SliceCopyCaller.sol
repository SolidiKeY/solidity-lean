// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/Bytes/SliceCopy.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract SliceCopyWorkload is SliceCopy {
    function scenario(bytes calldata data, uint256 startIndex, uint256 endIndex) public {
        storeSlice(data, startIndex, endIndex);
    }

    function run() external {
        scenario(msg.data, 1, 3);
    }
}
