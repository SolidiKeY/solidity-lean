// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;

import "../../perf/fixtures/SolkeyGames/SendEther.sol";

// Preparatory source workload: direct address forwarding into the three imported
// original operations. No initial state, funding, execution or historical identity claim.
contract SendEtherWorkload is SendEther {
    function scenario(address payable to) public {
        sendViaTransfer(to);
        sendViaSend(to);
        sendViaCall(to);
    }

    function run() external {
        scenario(payable(address(1)));
    }
}
