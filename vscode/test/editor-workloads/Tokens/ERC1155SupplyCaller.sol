// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/Tokens/ERC1155Supply.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract ERC1155SupplyWorkload is ERC1155Supply {
    function scenario(uint256 id) public {
        totalSupply(id);
    }

    function run() external {
        scenario(1);
    }
}
