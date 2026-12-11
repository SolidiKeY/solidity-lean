// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/MathLib/SignedAbs.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract SignedAbsWorkload is SignedAbs {
    function scenario(int256 n) public pure {
        neg(n);
    }

    function run() external pure {
        scenario(-1);
    }
}
