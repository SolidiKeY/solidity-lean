// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/Defi/StakingPool.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-corpus-v2/Defi.json. No execution or reachability claim.
contract StakingPoolState is StakingRewards {
    constructor() StakingRewards(address(3), address(4)) {}

    function scenario() public {
        lastTimeRewardApplicable();
    }

    function run() external {
        scenario();
    }
}
