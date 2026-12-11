// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/MemoryAlgorithms/PairSum.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract PairSumWorkload is PairSum {
    function scenario(uint256[] memory xs, uint256 t) public pure {
        hasPair(xs, t);
    }

    function run() external pure {
        scenario(new uint256[](3), 10);
    }
}
