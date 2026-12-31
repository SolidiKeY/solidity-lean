// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/MemoryAlgorithms/PrefixSums.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/MemoryAlgorithms.json. No execution or reachability claim.
contract PrefixSumsState is PrefixSums {
    uint256[] values;
    uint256[] output;

    function scenario() public {
        prefixSums(values, output);
    }

    function run() external {
        scenario();
    }
}
