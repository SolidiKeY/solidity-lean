// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/Tokens/HardhatToken.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract HardhatTokenWorkload is HardhatToken {
    function scenario(address to, uint256 amount) public {
        transfer(to, amount);
    }

    function run() external {
        scenario(address(1), 1);
    }
}
