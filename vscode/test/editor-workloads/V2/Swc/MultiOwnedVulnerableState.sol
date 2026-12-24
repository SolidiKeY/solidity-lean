// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/Swc/MultiOwnedVulnerable.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-corpus-v2/Swc.json. No execution or reachability claim.
contract MultiOwnedVulnerableState is MultiOwnable {
    function scenario() public {
        this.newOwner(address(3));
    }

    function run() external {
        scenario();
    }
}
