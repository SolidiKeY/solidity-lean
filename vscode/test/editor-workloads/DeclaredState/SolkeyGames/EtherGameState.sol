// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/SolkeyGames/EtherGame.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/SolkeyGames.json. No execution or reachability claim.
contract EtherGameState is EtherGame {
    function scenario() public payable {
        deposit();
    }

    function run() external payable {
        scenario();
    }
}
