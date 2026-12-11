// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/Defi/StakingRewards.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract StakingRewardsWorkload is StakingRewards {
    function scenario(uint supply, uint stored, uint elapsed, uint rate) public pure {
        rewardPerToken(supply, stored, elapsed, rate);
    }

    function run() external pure {
        scenario(2, 3, 4, 5);
    }
}
