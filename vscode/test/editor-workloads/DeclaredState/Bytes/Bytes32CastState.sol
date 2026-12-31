// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/Bytes/Bytes32Cast.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/Bytes.json. No execution or reachability claim.
contract Bytes32CastState is Bytes32Cast {
    uint256 number;

    function scenario() public {
        toBytes32(number);
    }

    function run() external {
        scenario();
    }
}
