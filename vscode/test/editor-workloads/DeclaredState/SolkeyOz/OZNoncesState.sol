// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/SolkeyOz/OZNonces.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/SolkeyOz.json. No execution or reachability claim.
contract OZNoncesState is OZNonces {
    function scenario() public {
        useNonce(address(4099));
    }

    function run() external {
        scenario();
    }
}
