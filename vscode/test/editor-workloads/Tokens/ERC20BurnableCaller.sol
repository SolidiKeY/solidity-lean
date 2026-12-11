// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/Tokens/ERC20Burnable.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract ERC20BurnableWorkload is ERC20Burnable {
    function scenario(address account, uint256 amount) public {
        _burn(account, amount);
    }

    function run() external {
        scenario(address(1), 1);
    }
}
