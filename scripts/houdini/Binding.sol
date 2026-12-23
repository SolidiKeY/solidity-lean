// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

/// @custom:key invariant x == y
/// @custom:key invariant z == 2
/// @custom:key invariant z == 1
contract Binding {
    uint x;
    uint y;
    uint z;
    uint w;

    constructor() { x = 0; y = 0; z = 1; w = 0; }
    function copy() public { y = x; }
    function set() external { x = 3; y = 3; }
    function poke() public { if (w == 1) { z = 2; } }
    function shadow(uint // /*
        x /* parameter */) public { x = 1; }
}
