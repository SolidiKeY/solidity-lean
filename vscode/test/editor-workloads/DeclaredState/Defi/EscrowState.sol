// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/Defi/Escrow.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/Defi.json. No execution or reachability claim.
contract EscrowState is Escrow {
    function scenario() public {
        withdraw(address(4099));
    }

    function run() external {
        scenario();
    }
}
