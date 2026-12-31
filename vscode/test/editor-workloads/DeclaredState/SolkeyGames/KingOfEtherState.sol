// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/SolkeyGames/KingOfEther.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/SolkeyGames.json. No execution or reachability claim.
contract KingOfEtherState is KingOfEther {
    function scenario() public {
        withdraw();
    }

    function run() external {
        scenario();
    }
}
