// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/Algorithms/Sum.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract SumWorkload is Sum {
    function scenario(uint256[] memory xs) public pure {
        sum(xs);
    }

    function run() external pure {
        scenario(new uint256[](3));
    }
}
