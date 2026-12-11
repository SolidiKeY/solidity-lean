// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/Defi/FixedRateVault.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract FixedRateVaultWorkload is FixedRateVault {
    function scenario(uint assets) public {
        withdraw(assets);
    }

    function run() external {
        scenario(1);
    }
}
