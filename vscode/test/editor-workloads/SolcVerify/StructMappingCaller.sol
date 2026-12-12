// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/SolcVerify/StructMapping.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract StructMappingWorkload is C {
    function scenario(uint256 y, uint256 v) public {
        f(y, v);
    }

    function run() external {
        scenario(1, 1);
    }
}
