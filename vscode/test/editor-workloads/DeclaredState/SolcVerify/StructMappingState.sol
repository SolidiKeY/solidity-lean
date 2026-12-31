// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/SolcVerify/StructMapping.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/SolcVerify.json. No execution or reachability claim.
contract StructMappingState is C {
    function scenario() public {
        f(1, 5);
    }

    function run() external {
        scenario();
    }
}
