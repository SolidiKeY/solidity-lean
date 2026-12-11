// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/MemoryAlgorithms/BubbleSort.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract BubbleSortWorkload is BubbleSort {
    function scenario(uint256[] memory _arr) public pure {
        bubbleSort(_arr);
    }

    function run() external pure {
        scenario(new uint256[](3));
    }
}
