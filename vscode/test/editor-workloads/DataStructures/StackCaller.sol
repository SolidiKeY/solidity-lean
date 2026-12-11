// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/DataStructures/Stack.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract StackWorkload is Stack {
    function scenario(uint256 i) public {
        push(i);
    }

    function run() external {
        scenario(1);
    }
}
