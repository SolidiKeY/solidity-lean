// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/SolkeyData/ArrayRemoveByShiftingOpen.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-corpus-v2/SolkeyData.json. No execution or reachability claim.
contract ArrayRemoveByShiftingOpenState is ArrayRemoveByShifting {
    function scenario() public {
        remove(1);
    }

    function run() external {
        scenario();
    }
}
