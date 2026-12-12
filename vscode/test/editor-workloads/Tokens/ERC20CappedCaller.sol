// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/Tokens/ERC20Capped.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract ERC20CappedWorkload is ERC20Capped(1) {
    function scenario(address account, uint256 amount) public {
        _mint(account, amount);
    }

    function run() external {
        scenario(address(1), 1);
    }
}
