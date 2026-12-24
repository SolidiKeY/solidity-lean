// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/Coin.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/Root.json. No execution or reachability claim.
contract CoinState is Coin {
    function scenario() public {
        mint(address(4099), 5);
    }

    function run() external {
        scenario();
    }
}
