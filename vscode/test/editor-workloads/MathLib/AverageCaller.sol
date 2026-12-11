// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/MathLib/Average.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract AverageWorkload is Average {
    function scenario(uint256 a, uint256 b) public pure {
        average(a, b);
    }

    function run() external pure {
        scenario(2, 4);
    }
}
