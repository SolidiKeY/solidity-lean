// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;
import "../../perf/fixtures/Inheritance/ConstructorOrder.sol";

// Preparatory call to the preserved local operation; not original equivalence.
contract ConstructorOrderCaller is X {
    function scenario(uint256 _x) public { f(_x); }
    function run() public { scenario(7); }
}
