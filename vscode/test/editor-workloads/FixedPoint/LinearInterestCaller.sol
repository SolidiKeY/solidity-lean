// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/FixedPoint/LinearInterest.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
// Only rate flows directly into the result; the timestamp is a literal.
contract LinearInterestWorkload is LinearInterest {
    function scenario(uint256 rate) public view {
        calculateLinearInterest(rate, 1);
    }

    function run() external view {
        scenario(31536000);
    }
}
