// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/MemoryAlgorithms/IsSorted.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract IsSortedWorkload is IsSorted {
    function scenario(uint256[] memory xs) public pure {
        isSorted(xs);
    }

    function run() external pure {
        scenario(new uint256[](3));
    }
}
