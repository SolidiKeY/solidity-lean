// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.34;
contract ConstantWrapViaIR {
    uint8 constant X = 200;
    uint8 constant Y = X + 100;
    function a() public pure returns (uint) { unchecked { return Y; } }
    function f() public pure returns (uint) { return Y; }
}
