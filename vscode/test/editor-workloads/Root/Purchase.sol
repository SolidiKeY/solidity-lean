// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/Purchase.sol";

// Preparatory call to the original domain operation. No initial-state,
// execution, verifier-result or historical-equivalence claim.
contract PurchaseWorkload {
    Purchase private target;
    function scenario(uint256 value) public {
        target.abort();
    }

    function editorCall() public {
        scenario(7);
    }
}
