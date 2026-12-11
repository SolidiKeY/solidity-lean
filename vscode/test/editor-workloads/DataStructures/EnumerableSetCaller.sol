// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/DataStructures/EnumerableSet.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract EnumerableSetWorkload is EnumerableSet {
    function scenario(uint256 value) public {
        add(value);
    }

    function run() external {
        scenario(1);
    }
}
