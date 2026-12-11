// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/SolkeyBench/Todos.sol";

contract TodosWorkload is Todos {
    function scenario(uint256 index) public {
        toggleCompleted(index);
    }

    function run() external {
        scenario(0);
    }
}
