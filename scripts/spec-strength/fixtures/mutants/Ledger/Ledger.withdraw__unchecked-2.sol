// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;

contract Ledger {
    uint256 total;
    mapping(address => uint256) balances;

    /// @custom:key ensures balances[msg.sender] == \old(balances[msg.sender]) + amount
    /// @custom:key ensures total == \old(total) + amount
    function deposit(uint256 amount) public {
        balances[msg.sender] += amount;
        total += amount;
    }

    /// @custom:key ensures balances[msg.sender] == \old(balances[msg.sender]) - amount
    function withdraw(uint256 amount) public {
        require(balances[msg.sender] >= amount);
        balances[msg.sender] -= amount;
        unchecked { total -= amount; }
    }

    /// @custom:key requires amount > 10 && amount < 5
    /// @custom:key ensures total == 0
    function burn(uint256 amount) public {
        total -= amount;
    }
}
