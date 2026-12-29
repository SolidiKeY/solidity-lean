// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/SolkeyMisc/DocsBallot.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/SolkeyMisc.json. No execution or reachability claim.
contract DocsBallotState is DocsBallot {
    constructor() DocsBallot(new uint256[](1)) {}

    function scenario() public {
        winningProposal();
    }

    function run() external {
        scenario();
    }
}
