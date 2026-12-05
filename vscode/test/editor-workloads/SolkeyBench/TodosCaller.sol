// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/SolkeyBench/Todos.sol";

// Preparatory source workload: direct scalar forwarding into the imported
// original operation. No initial state, execution or historical identity claim.
contract TodosWorkload is Todos {
    function scenario(uint256 index) public {
        toggleCompleted(index);
    }

    function run() external {
        scenario(0);
    }
}
