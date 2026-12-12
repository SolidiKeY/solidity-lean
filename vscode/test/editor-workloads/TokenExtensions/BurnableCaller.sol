// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/TokenExtensions/Burnable.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract BurnableWorkload is ERC20Burnable {
    function scenario(address owner, address spender, uint256 value) public {
        _approve(owner, spender, value);
    }

    function run() external {
        scenario(address(1), address(1), 1);
    }
}
