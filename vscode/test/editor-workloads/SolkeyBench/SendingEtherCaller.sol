// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/SolkeyBench/SendingEther.sol";

contract SendEtherWorkload is SendEther {
    function scenario(address payable to) public {
        sendViaTransfer(to);
    }

    function run() external {
        scenario(payable(address(1)));
    }
}
