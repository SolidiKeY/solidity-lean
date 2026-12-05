// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;
import "../../perf/fixtures/Inheritance/ConstructorArgs.sol";

// Preparatory call to the preserved local operation; not original equivalence.
contract ConstructorArgsCaller is Derived {
    function scenario(uint256 value) public { BaseBase_constructor(value); }
    function run() public { scenario(7); }
}
