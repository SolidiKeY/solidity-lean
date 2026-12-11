// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/MemoryAlgorithms/Rotate.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract RotateWorkload is Rotate {
    function scenario(uint256[] memory xs, uint256 k, uint256[] memory r) public pure {
        rotate(xs, k, r);
    }

    function run() external pure {
        scenario(new uint256[](3), 1, new uint256[](3));
    }
}
