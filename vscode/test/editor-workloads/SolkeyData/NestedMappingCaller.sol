// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/SolkeyData/NestedMapping.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract NestedMappingWorkload is NestedMapping {
    function scenario(address account, uint256 index, bool value) public {
        set(account, index, value);
    }

    function run() external {
        scenario(address(1), 7, true);
    }
}
