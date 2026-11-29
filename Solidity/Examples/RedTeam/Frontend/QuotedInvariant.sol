// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.34;
contract QuotedInvariant {
    uint constant A = 1;
    function f(bytes32 b) public pure {
        /// @custom:key invariant b == "A"
        while (false) {}
    }
}
