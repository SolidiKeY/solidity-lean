// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/SolkeyOz/OZPausable.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/SolkeyOz.json. No execution or reachability claim.
contract OZPausableState is OZPausable {
    function scenario() public {
        this.normalProcess();
    }

    function run() external {
        scenario();
    }
}
