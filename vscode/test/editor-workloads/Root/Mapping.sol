// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/Mapping.sol";

// Preparatory call to the original domain operation. No initial-state,
// execution, verifier-result or historical-equivalence claim.
contract MappingWorkload {
    Mapping private target;
    function scenario(uint256 value) public {
        target.set(address(1), value);
    }

    function editorCall() public {
        scenario(7);
    }
}
