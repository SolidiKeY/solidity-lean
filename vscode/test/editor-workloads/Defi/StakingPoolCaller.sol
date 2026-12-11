// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/Defi/StakingPool.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract StakingPoolWorkload is StakingRewards(address(1), address(1)) {
    function scenario(uint256 _amount) public {
        this.stake(_amount);
    }

    function run() external {
        scenario(1);
    }
}
