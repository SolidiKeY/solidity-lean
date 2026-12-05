// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/SolkeyData/ArrayRemoveByShiftingOpen.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract ArrayRemoveByShiftingOpenWorkload is ArrayRemoveByShifting {
    function scenario(uint256 index) public {
        remove(index);
    }

    function run() external {
        scenario(0);
    }
}
