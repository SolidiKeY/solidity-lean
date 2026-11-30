// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.34;
library Pair {
    function join(uint a, uint b) internal pure returns (uint) { return a * 10 + b; }
}
contract AttachedCallLegacy {
    using Pair for uint;
    uint s;
    function t(uint v) internal returns (uint) { s = s * 10 + v; return v; }
    function f() public returns (uint) { t(1).join(t(2)); return s; }
    function g() public returns (uint) { return f(); }
}
