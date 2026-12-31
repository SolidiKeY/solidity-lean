// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/Defi/UniswapV2Library.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/Defi.json. No execution or reachability claim.
contract UniswapV2LibraryState is UniswapV2Library {
    uint256 amount;
    uint256 reserveIn;
    uint256 reserveOut;

    function scenario() public {
        getAmountOut(amount, reserveIn, reserveOut);
    }

    function run() external {
        scenario();
    }
}
