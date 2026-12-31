// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/SolkeyData/NestedMapping.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/SolkeyData.json. No execution or reachability claim.
contract NestedMappingState is NestedMapping {
    function scenario() public {
        get(address(4099), 1);
    }

    function run() external {
        scenario();
    }
}
