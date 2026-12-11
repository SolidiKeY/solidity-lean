// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/MemoryAlgorithms/PrefixSums.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract PrefixSumsWorkload is PrefixSums {
    function scenario(uint256[] memory xs, uint256[] memory out) public pure {
        prefixSums(xs, out);
    }

    function run() external pure {
        scenario(new uint256[](3), new uint256[](4));
    }
}
