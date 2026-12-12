// SPDX-License-Identifier: MIT
pragma solidity ^0.8.0;

/// The fixture of run.test.mjs (Solidity/Examples/Tactics/Houdini.lean's contract).
/// @custom:key invariant x == y
/// @custom:key invariant z == 2
/// @custom:key invariant z == 1
contract Counter {
    uint x;
    uint y;
    uint z;
    uint w;

    constructor() { x = 0; y = 0; z = 1; w = 0; }

    function copy() public { y = x; }

    function set() external { x = 3; y = 3; }

    function poke() public { if (w == 1) { z = 2; } }

    function broken() public pure { assert(false); }

    function helper() internal {}

    function spin() public {
        for (uint i = 0; i < 3; i++) { w = w; }
    }
}
