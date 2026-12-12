// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/Bytes/StringEquality.sol";

// Preparatory source workload: direct forwarding into the imported original
// operation. No initial state, execution or historical identity claim.
contract StringEqualityWorkload is StringEquality {
    function scenario(string memory a, string memory b) public pure {
        equal(a, b);
    }

    function run() external pure {
        scenario("ab", "ab");
    }
}
