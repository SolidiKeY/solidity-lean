// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/Governance/DutchAuction.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/Governance.json. No execution or reachability claim.
contract DutchAuctionState is DutchAuction {
    constructor() DutchAuction(10, 1, 5) {}

    function scenario() public {
        getPrice();
    }

    function run() external {
        scenario();
    }
}
