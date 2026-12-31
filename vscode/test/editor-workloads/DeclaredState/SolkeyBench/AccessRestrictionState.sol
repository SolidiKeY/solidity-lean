// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/SolkeyBench/AccessRestriction.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/SolkeyBench.json. No execution or reachability claim.
contract AccessRestrictionState is AccessRestriction {
    function scenario() public {
        changeOwner(address(4099));
    }

    function run() external {
        scenario();
    }
}
