// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/SolkeyData/Enum.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract EnumWorkload is Enum {
    function scenario(Status status_) public {
        set(status_);
    }

    function run() external {
        scenario(Status.Shipped);
    }
}
