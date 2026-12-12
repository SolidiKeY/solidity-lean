// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/SolkeyMisc/DocsBallot.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract DocsBallotWorkload {
    DocsBallot target;

    function scenario(address voter) public {
        target.giveRightToVote(voter);
    }

    function run() external {
        scenario(address(1));
    }
}
