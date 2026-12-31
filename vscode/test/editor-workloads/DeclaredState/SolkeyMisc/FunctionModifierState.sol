// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/SolkeyMisc/FunctionModifier.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/SolkeyMisc.json. No execution or reachability claim.
contract FunctionModifierState is FunctionModifier {
    function scenario() public {
        decrement(1);
    }

    function run() external {
        scenario();
    }
}
