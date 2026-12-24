// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/SolkeyBench/SendContract.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/SolkeyBench.json. No execution or reachability claim.
contract SendContractState is SendContract {
    function scenario() public payable {
        becomeRichest();
    }

    function run() external payable {
        scenario();
    }
}
