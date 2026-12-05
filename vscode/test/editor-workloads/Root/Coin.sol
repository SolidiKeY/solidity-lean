// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/Coin.sol";

// Preparatory call to the original domain operation. No initial-state,
// execution, verifier-result or historical-equivalence claim.
contract CoinWorkload {
    Coin private target;
    function scenario(uint256 amount) public {
        target.mint(address(1), amount);
    }

    function editorCall() public {
        scenario(7);
    }
}
