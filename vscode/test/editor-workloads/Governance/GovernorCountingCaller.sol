// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/Governance/GovernorCounting.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract GovernorCountingWorkload is GovernorCounting {
    function scenario(uint256 proposalId) public view {
        quorumReached(proposalId);
    }

    function run() external view {
        scenario(1);
    }
}
