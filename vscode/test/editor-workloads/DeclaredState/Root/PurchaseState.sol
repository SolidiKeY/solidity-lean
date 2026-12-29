// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/Purchase.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/Root.json. No execution or reachability claim.
contract PurchaseState is Purchase {
    receive() external payable {}

    function scenario() public {
        this.abort();
    }

    function run() external {
        scenario();
    }
}
