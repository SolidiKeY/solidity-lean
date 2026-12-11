// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/SolkeyMisc/WETH9.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract WETH9Workload is WETH9 {
    function scenario(uint256 wad) public {
        withdraw(wad);
    }

    function run() external {
        scenario(1);
    }
}
