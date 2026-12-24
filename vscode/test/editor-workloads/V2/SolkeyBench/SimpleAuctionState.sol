// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/SolkeyBench/SimpleAuction.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-corpus-v2/SolkeyBench.json. No execution or reachability claim.
contract SimpleAuctionState is SimpleAuction {
    constructor() SimpleAuction(10, payable(address(3))) {}

    function scenario() public {
        this.withdraw();
    }

    function run() external {
        scenario();
    }
}
