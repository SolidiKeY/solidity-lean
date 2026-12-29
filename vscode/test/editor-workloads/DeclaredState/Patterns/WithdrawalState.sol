// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/Patterns/Withdrawal.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/Patterns.json. No execution or reachability claim.
contract WithdrawalState is WithdrawalContract {
    function scenario() public {
        withdraw();
    }

    function run() external {
        scenario();
    }
}
