// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/Governance/Pausable.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/Governance.json. No execution or reachability claim.
contract PausableState is Pausable {
    function scenario() public {
        pause();
    }

    function run() external {
        scenario();
    }
}
