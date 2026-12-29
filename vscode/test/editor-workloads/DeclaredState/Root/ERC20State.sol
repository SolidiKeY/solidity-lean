// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../../perf/fixtures/ERC20.sol";

// Workload contract v2: the original operation, from the starting state declared
// in workload-declared-state/Root.json. No execution or reachability claim.
contract ERC20State is ERC20 {
    constructor() ERC20("", "", 18) {}

    function scenario() public {
        _mint(address(4099), 5);
    }

    function run() external {
        scenario();
    }
}
