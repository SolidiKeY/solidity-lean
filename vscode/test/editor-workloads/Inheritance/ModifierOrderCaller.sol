// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;
import "../../perf/fixtures/Inheritance/ModifierOrder.sol";

// Preparatory call to the preserved local operation; not original equivalence.
contract ModifierOrderCaller is D {
    function scenario(uint256 y) public { f(y); }
    function run() public { scenario(7); }
}
