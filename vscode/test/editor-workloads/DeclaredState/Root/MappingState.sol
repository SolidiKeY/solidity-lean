// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/Mapping.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/Root.json. No execution or reachability claim.
contract MappingState is Mapping {
    function scenario() public {
        get(address(4099));
    }

    function run() external {
        scenario();
    }
}
