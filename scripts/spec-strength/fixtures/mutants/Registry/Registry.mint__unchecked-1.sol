// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;

contract Registry {
    uint256 supply;
    uint256 last;

    /// @custom:key ensures \result == (age >= 18)
    function isAdult(uint256 age) public pure returns (bool) {
        return age >= 18;
    }

    /// @custom:key ensures last == \old(supply) && supply == 0
    function snapshot() public {
        last = supply;
        supply = 0;
    }

    /// @custom:key ensures supply <= 100
    function mint(uint256 amount) public {
        unchecked { require(supply + amount <= 100); }
        supply += amount;
    }

    /// @custom:key ensures \result <= a
    function cut(uint256 a, uint256 b) public pure returns (uint256) {
        if (b > a) {
            return 0;
        }
        return a - b;
    }
}
