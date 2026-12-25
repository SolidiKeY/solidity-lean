// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/EtherWallet.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/Root.json. No execution or reachability claim.
contract EtherWalletState is EtherWallet {
    function scenario() public {
        this.withdraw(5);
    }

    function run() external {
        scenario();
    }
}
