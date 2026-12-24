// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/SolcVerify/OldExpr.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-corpus-v2/SolcVerify.json. No execution or reachability claim.
contract OldExprState is OldExpr {
    function scenario() public {
        increment();
    }

    function run() external {
        scenario();
    }
}
