// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/SolkeyBench/AccessRestriction.sol";

// Preparatory source workload: direct address forwarding into the imported
// original operation. No initial state, execution or historical identity claim.
contract AccessRestrictionWorkload is AccessRestriction {
    function scenario(address newOwner) public {
        changeOwner(newOwner);
    }

    function run() external {
        scenario(address(1));
    }
}
