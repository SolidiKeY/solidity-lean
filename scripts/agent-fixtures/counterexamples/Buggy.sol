// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;

/// Small buggy contracts: each refuted row needs its storage pre-state,
/// its arguments or its message fields to reproduce on the EVM.
contract Counter {
    uint count;
    uint limit;

    /// @custom:key ensures count == \old(count) + 1
    function increment() public {
        if (count < limit) count = count + 1;
    }

    /// @custom:key ensures count == 0
    function reset() public {
        count = 0;
    }
}

contract Vault {
    uint total;
    bool open;

    /// @custom:key requires open
    /// @custom:key ensures total == \old(total) + msg.value
    function deposit() public payable {
        total = total + msg.value / 2;
    }

    /// @custom:key ensures \result >= a && \result >= b
    function max(uint a, uint b) public pure returns (uint) {
        return a;
    }
}
