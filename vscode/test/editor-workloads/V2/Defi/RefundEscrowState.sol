// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/Defi/RefundEscrow.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-corpus-v2/Defi.json. No execution or reachability claim.
contract RefundEscrowState is RefundEscrow {
    constructor() RefundEscrow(address(3)) {}

    function scenario() public {
        close();
    }

    function run() external {
        scenario();
    }
}
