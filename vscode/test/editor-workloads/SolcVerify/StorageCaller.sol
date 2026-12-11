// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/SolcVerify/Storage.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract StorageWorkload is Storage {
    function scenario(address newOwner) public {
        changeOwner(newOwner);
    }

    function run() external {
        scenario(address(1));
    }
}
