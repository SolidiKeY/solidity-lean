// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.34;
/// @custom:key invariant x == 0
contract FallbackInvariant {
    uint x;
    function get() public view returns (uint r) { r = x; assert(r == 0); }
    fallback() external { x = 1; }
}
