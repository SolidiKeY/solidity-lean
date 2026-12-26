// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/Governance/EnglishAuction.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/Governance.json. No execution or reachability claim.
contract EnglishAuctionState is EnglishAuction {
    constructor() EnglishAuction(10, address(4099)) {}

    function scenario() public payable {
        bid();
    }

    function run() external payable {
        scenario();
    }
}
