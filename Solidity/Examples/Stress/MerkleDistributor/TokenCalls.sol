// SPDX-License-Identifier: MIT
pragma solidity ^0.8.26;

interface IERC20 {
    function transfer(address to, uint256 amount) external returns (bool);
    function balanceOf(address account) external view returns (uint256);
}

/// One function per way of using the result of a typed external call.
contract TokenCalls {
    IERC20 private token;

    function condition(address to, uint256 amount) external {
        if (!token.transfer(to, amount)) revert();
    }

    function initializer(address to) external view returns (uint256) {
        uint256 balance = token.balanceOf(to);
        return balance;
    }

    function statement(address to, uint256 amount) external {
        token.transfer(to, amount);
    }

    function tried(address to, uint256 amount) external {
        try token.transfer(to, amount) returns (bool ok) {
            if (!ok) revert();
        } catch {
            revert();
        }
    }
}
