// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.34;
contract NamedArgsViaIR {
    function three(uint a, uint b, uint c) internal pure returns (uint) {
        return a * 100 + b * 10 + c;
    }
    function f() public pure returns (uint) {
        uint i = 1;
        return three({c: i++, a: i++, b: i++});
    }
    function g() public pure returns (uint) { return f(); }
}
