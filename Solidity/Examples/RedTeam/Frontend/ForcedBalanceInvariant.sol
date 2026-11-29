// SPDX-License-Identifier: UNLICENSED
pragma solidity ^0.8.34;
/// @custom:key invariant address(this).balance == 0
contract ForcedBalanceInvariant {
    function get() public view returns (uint r) { r = address(this).balance; assert(r == 0); }
}
