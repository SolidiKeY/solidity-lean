// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/Patterns/CommitReveal.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract CommitRevealWorkload is SecuredFindThisHash {
    function scenario(bytes32 _solutionHash) public {
        commitSolution(_solutionHash);
    }

    function run() external {
        scenario(bytes32(0));
    }
}
