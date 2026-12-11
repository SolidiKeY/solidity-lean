// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/TokenExtensions/CappedSupply.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract CappedSupplyWorkload is ERC20Capped(1) {
    function scenario(address account, uint256 value) public {
        _mint(account, value);
    }

    function run() external {
        scenario(address(1), 1);
    }
}
