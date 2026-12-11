// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/SolkeyMisc/FunctionModifier.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract FunctionModifierWorkload is FunctionModifier {
    function scenario(uint256 i) public {
        decrement(i);
    }

    function run() external {
        scenario(1);
    }
}
