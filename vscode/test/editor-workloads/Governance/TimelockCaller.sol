// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/Governance/Timelock.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract TimelockWorkload is Timelock(1) {
    function scenario(uint256 id) public {
        cancel(id);
    }

    function run() external {
        scenario(1);
    }
}
