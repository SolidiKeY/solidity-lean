// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/SolkeyOz/OZNonces.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract OZNoncesWorkload is OZNonces {
    function scenario(address owner) public {
        _useNonce(owner);
    }

    function run() external {
        scenario(address(1));
    }
}
