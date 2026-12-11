// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/Algorithms/BinarySearch.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract BinarySearchWorkload is BinarySearch {
    function scenario(uint256[] memory xs, uint256 key) public pure {
        search(xs, key);
    }

    function run() external pure {
        scenario(new uint256[](3), 0);
    }
}
