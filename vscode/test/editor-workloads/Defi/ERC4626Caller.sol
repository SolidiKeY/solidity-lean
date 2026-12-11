// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/Defi/ERC4626.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract ERC4626Workload is ERC4626 {
    function scenario(uint256 assets) public view {
        _convertToShares(assets);
    }

    function run() external view {
        scenario(1);
    }
}
