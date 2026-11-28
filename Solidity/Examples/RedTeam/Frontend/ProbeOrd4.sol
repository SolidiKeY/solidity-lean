// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.34;
type U is uint;
function addU(U a, U b) pure returns (U) { return U.wrap(U.unwrap(a) * 10 + U.unwrap(b)); }
function negU(U a) pure returns (U) { return U.wrap(U.unwrap(a) + 100); }
function eqU(U a, U b) pure returns (bool) { return U.unwrap(a) == U.unwrap(b); }
using {addU as +, negU as -, eqU as ==} for U global;
library L4 {
    function three(uint a, uint b, uint c) internal pure returns (uint) { return a * 100 + b * 10 + c; }
    function setA(uint[] storage a, uint i, uint v) internal { a[i] = v; }
    function id(uint a) internal pure returns (uint) { return a; }
}
contract ProbeOrd4 {
    using L4 for uint;
    using L4 for uint[];
    uint s;
    uint[] arr;
    mapping(uint => uint[]) ma;
    function t(uint v) internal returns (uint) { s = s * 10 + v; return v; }
    function tu(uint v) internal returns (U) { s = s * 10 + v; return U.wrap(v); }
    function f1(uint x) internal pure returns (uint) { return x + 1; }
    function f2(uint x) internal pure returns (uint) { return x + 2; }
    function v1() public returns (uint) { U r = tu(1) + tu(2); return s * 100 + U.unwrap(r); }
    function v2() public returns (uint) { bool b = tu(1) == tu(2); return s * 10 + (b ? 1 : 0); }
    function v3() public returns (uint) { U r = -tu(1) + tu(2); return s * 10000 + U.unwrap(r); }
    function v4() public returns (uint) { uint r = t(1).three(t(2), t(3)); return s * 1000 + r; }
    function v5() public returns (uint) { ma[1].push(0); ma[t(1)].setA(t(0), t(2)); return s; }
    function v6() public returns (uint) { uint r = L4.three(t(1), t(2), t(3)); return s * 1000 + r; }
    function v7() public returns (uint) { uint r = t(1).id().three(t(2).id(), t(3)); return s * 1000 + r; }
    function v8() public returns (uint) { uint r = (t(1) + t(2)).three(t(3), t(4)); return s * 1000 + r; }
    function v9() public returns (uint) { uint r = t(1).three({c: t(2), b: t(3)}); return s * 1000 + r; }
    function v10() public returns (uint) { function(uint) internal pure returns (uint) fp = t(1) == 1 ? f1 : f2; return fp(t(2)) + s * 10; }
    function v11() public returns (uint) { U r = tu(1) + tu(2) + tu(3); return s * 1000 + U.unwrap(r); }
    function w_v1() public { v1(); }
    function w_v10() public { v10(); }
    function w_v11() public { v11(); }
    function w_v2() public { v2(); }
    function w_v3() public { v3(); }
    function w_v4() public { v4(); }
    function w_v5() public { v5(); }
    function w_v6() public { v6(); }
    function w_v7() public { v7(); }
    function w_v8() public { v8(); }
    function w_v9() public { v9(); }
}
