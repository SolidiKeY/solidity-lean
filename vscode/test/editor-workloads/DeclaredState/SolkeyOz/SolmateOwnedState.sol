// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/SolkeyOz/SolmateOwned.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/SolkeyOz.json. No execution or reachability claim.
contract SolmateOwnedState is SolmateOwned {
    constructor() SolmateOwned(address(4097)) {}

    function scenario() public {
        setOwner(address(4099));
    }

    function run() external {
        scenario();
    }
}
