// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/Defi/StakingPool.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/Defi.json. No execution or reachability claim.
contract StakingPoolState is StakingRewards {
    constructor() StakingRewards(address(4099), address(4100)) {}

    function scenario() public {
        lastTimeRewardApplicable();
    }

    function run() external {
        scenario();
    }
}
