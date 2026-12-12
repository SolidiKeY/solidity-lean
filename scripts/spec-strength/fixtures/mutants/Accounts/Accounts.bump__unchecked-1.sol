// SPDX-License-Identifier: MIT
pragma solidity ^0.8.34;

contract Accounts {
    struct Account {
        uint256 balance;
        uint256 nonce;
    }

    mapping(address => Account) accounts;
    bool paused;

    /// @custom:key ensures accounts[msg.sender].nonce == \old(accounts[msg.sender].nonce) + 1
    /// @custom:key ensures accounts[msg.sender].balance == \old(accounts[msg.sender].balance)
    function bump() public {
        Account storage a = accounts[msg.sender];
        unchecked { a.nonce += 1; }
    }

    /// @custom:key ensures !\old(paused) -> accounts[to].balance == \old(accounts[to].balance) + amount
    /// @custom:key ensures \old(paused) -> accounts[to].balance == \old(accounts[to].balance)
    function credit(address to, uint256 amount) public {
        if (paused) {
            return;
        }
        accounts[to].balance += amount;
    }

    /// @custom:key requires paused && !paused
    /// @custom:key ensures paused
    function unpause() public {
        paused = false;
    }
}
