// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/SolkeyBench/Todos.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/SolkeyBench.json. No execution or reachability claim.
contract TodosState is Todos {
    function scenario() public {
        toggleCompleted(0);
    }

    function run() external {
        scenario();
    }
}
