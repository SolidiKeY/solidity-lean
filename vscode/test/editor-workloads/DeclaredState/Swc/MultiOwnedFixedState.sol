// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/Swc/MultiOwnedFixed.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/Swc.json. No execution or reachability claim.
contract MultiOwnedFixedState is MultiOwnable {
    function scenario() public {
        this.newOwner(address(4099));
    }

    function run() external {
        scenario();
    }
}
