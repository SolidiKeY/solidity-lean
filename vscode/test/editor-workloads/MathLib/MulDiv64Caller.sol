// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/MathLib/MulDiv64.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract MulDiv64Workload is MulDiv64 {
    function scenario(uint64 x, uint64 y, uint64 denominator) public pure {
        mulDiv(x, y, denominator);
    }

    function run() external pure {
        scenario(6, 7, 3);
    }
}
