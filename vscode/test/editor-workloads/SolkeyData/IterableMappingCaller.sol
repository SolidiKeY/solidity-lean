// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/SolkeyData/IterableMapping.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract IterableMappingWorkload is IterableMapping {
    function scenario(uint256 val) public {
        setInMapping(val);
    }

    function run() external {
        scenario(7);
    }
}
