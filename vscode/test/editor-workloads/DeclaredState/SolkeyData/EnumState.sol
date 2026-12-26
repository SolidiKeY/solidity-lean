// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/SolkeyData/Enum.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/SolkeyData.json. No execution or reachability claim.
contract EnumState is Enum {
    function scenario() public {
        get();
    }

    function run() external {
        scenario();
    }
}
