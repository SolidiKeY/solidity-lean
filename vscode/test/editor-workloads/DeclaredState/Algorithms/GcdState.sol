// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/Algorithms/Gcd.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/Algorithms.json. No execution or reachability claim.
contract GcdState is Gcd {
    uint256 left;
    uint256 right;

    function scenario() public {
        gcd(left, right);
    }

    function run() external {
        scenario();
    }
}
