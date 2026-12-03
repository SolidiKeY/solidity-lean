// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/SolkeyMisc/TimeLock.sol";

// Preparatory source workload: direct scalar forwarding into the imported
// original operation. No initial state, execution or historical identity claim.
contract TimeLockWorkload is TimeLock {
    function scenario(uint256 secondsToIncrease) public {
        increaseLockTime(secondsToIncrease);
    }

    function run() external {
        scenario(1);
    }
}
