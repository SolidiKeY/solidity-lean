// SPDX-License-Identifier: UNLICENSED
pragma solidity 0.8.34;
import "../../perf/fixtures/Inheritance/UsingFor.sol";

// Preparatory call to the preserved local operation; not original equivalence.
contract UsingForCaller is C {
    function scenario(uint256 value) public { D_double(value); }
    function run() public { scenario(7); }
}
