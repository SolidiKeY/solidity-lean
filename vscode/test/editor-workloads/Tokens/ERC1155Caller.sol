// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/Tokens/ERC1155.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract ERC1155Workload is ERC1155 {
    function scenario(address operator, bool approved) public {
        setApprovalForAll(operator, approved);
    }

    function run() external {
        scenario(address(1), true);
    }
}
