// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/Defi/VestingWallet.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/Defi.json. No execution or reachability claim.
contract VestingWalletState is VestingWallet {
    constructor() VestingWallet(address(4099), 0, 1) {}

    function scenario() public {
        released();
    }

    function run() external {
        scenario();
    }
}
