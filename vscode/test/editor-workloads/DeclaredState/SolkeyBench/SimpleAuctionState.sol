// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/SolkeyBench/SimpleAuction.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/SolkeyBench.json. No execution or reachability claim.
contract SimpleAuctionState is SimpleAuction {
    constructor() SimpleAuction(10, payable(address(4099))) {}

    receive() external payable {}

    function scenario() public {
        this.withdraw();
    }

    function run() external {
        scenario();
    }
}
