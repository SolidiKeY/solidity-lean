// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/TokenExtensions/AllowanceDelta.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract AllowanceDeltaWorkload is AllowanceDelta {
    function scenario(address spender, uint256 addedValue) public {
        increaseAllowance(spender, addedValue);
    }

    function run() external {
        scenario(address(1), 1);
    }
}
