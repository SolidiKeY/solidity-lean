// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/Tokens/ERC721Burnable.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract ERC721BurnableWorkload is ERC721Burnable {
    function scenario(uint256 id) public {
        burn(id);
    }

    function run() external {
        scenario(1);
    }
}
