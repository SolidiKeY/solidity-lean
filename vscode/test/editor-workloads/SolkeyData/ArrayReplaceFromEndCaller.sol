// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/SolkeyData/ArrayReplaceFromEnd.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract ArrayReplaceFromEndWorkload is ArrayReplaceFromEnd {
    function scenario(uint256 index) public {
        remove(index);
    }

    function run() external {
        scenario(0);
    }
}
