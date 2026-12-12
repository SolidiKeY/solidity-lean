// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/MemoryAlgorithms/ArrayEquals.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract ArrayEqualsWorkload is ArrayEquals {
    function scenario(uint256[] memory a, uint256[] memory b) public pure {
        equals(a, b);
    }

    function run() external pure {
        scenario(new uint256[](3), new uint256[](3));
    }
}
