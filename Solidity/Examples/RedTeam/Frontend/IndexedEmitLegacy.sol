// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.34;
contract IndexedEmitLegacy {
    event E(uint a, uint indexed b);
    uint s;
    function t(uint v) internal returns (uint) { s = s * 10 + v; return v; }
    function f() public returns (uint) { emit E(t(1), t(2)); return s; }
    function g() public returns (uint) { return f(); }
}
