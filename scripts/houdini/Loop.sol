// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;
contract Loop {
    uint x;
    /// @custom:key box
    function f() public {
        x = 0;
        /// @custom:key invariant x == 0
        /// @custom:key invariant x == 1
        while (x != 0) { x = 0; }
    }
}
