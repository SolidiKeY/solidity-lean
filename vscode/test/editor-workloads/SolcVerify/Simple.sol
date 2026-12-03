// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/SolcVerify/Simple.sol";

// Preparatory call to the original domain operation. No initial-state,
// execution, verifier-result or historical-equivalence claim.
contract SimpleWorkload {
    Simple private target;
    function scenario(uint256 amount) public {
        target.add(amount);
    }

    function editorCall() public {
        scenario(7);
    }
}
