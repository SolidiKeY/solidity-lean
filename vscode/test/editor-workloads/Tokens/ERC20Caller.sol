// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/Tokens/ERC20.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract ERC20Workload is ERC20 {
    function scenario(address to, uint256 amount) public {
        _mint(to, amount);
    }

    function run() external {
        scenario(address(1), 1);
    }
}
