// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/Algorithms/FindIndex.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract FindIndexWorkload is FindIndex {
    function scenario(int256[] memory xs) public pure {
        firstNegative(xs);
    }

    function run() external pure {
        scenario(new int256[](3));
    }
}
