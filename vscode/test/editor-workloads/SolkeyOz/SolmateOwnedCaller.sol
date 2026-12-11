// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/SolkeyOz/SolmateOwned.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract SolmateOwnedWorkload is SolmateOwned(address(1)) {
    function scenario(address newOwner) public {
        setOwner(newOwner);
    }

    function run() external {
        scenario(address(1));
    }
}
