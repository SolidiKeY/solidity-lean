// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/Defi/PaymentSplitter.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/Defi.json. No execution or reachability claim.
contract PaymentSplitterState is PaymentSplitter {
    constructor() PaymentSplitter(new address[](1), new uint256[](1)) {}

    function scenario() public {
        totalReleased();
    }

    function run() external {
        scenario();
    }
}
