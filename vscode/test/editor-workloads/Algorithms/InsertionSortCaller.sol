// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/Algorithms/InsertionSort.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract InsertionSortWorkload is InsertionSort {
    function scenario(uint256[] memory xs) public pure {
        sort(xs);
    }

    function run() external pure {
        scenario(new uint256[](3));
    }
}
