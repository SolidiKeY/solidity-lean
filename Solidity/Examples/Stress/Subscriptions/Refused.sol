// SPDX-License-Identifier: MIT
pragma solidity ^0.8.26;

interface IERC20 {
    function transferFrom(address from, address to, uint256 amount) external returns (bool);
}

/// The forms `Subscriptions.sol` would use, each in a function of its own.
contract Refused {
    struct Subscription {
        uint64 nextCharge;
        bool active;
    }

    error TransferFailed();

    IERC20 public token;
    uint256 public total;
    mapping(uint256 => mapping(address => Subscription)) public subscriptions;

    /// The call as `_charge` first had it.
    function guarded(address from, uint256 amount) public {
        if (!token.transferFrom(from, msg.sender, amount)) revert TransferFailed();
    }

    /// Refused with its callee.
    function caller(address from, uint256 amount) external {
        guarded(from, amount);
    }

    function required(address from, uint256 amount) external {
        require(token.transferFrom(from, msg.sender, amount));
    }

    function bound(address from, uint256 amount) external {
        bool ok = token.transferFrom(from, msg.sender, amount);
        if (!ok) revert TransferFailed();
    }

    /// Accepted: the result is ignored.
    function ignored(address from, uint256 amount) external {
        token.transferFrom(from, msg.sender, amount);
    }

    /// Accepted.
    function tried(address from, uint256 amount) external {
        try token.transferFrom(from, msg.sender, amount) returns (bool ok) {
            if (!ok) revert TransferFailed();
        } catch {
            revert TransferFailed();
        }
    }

    function lowLevel(address from, uint256 amount) external {
        (bool ok, ) = address(token).call(abi.encodeCall(IERC20.transferFrom, (from, msg.sender, amount)));
        if (!ok) revert TransferFailed();
    }

    /// The frame of an entry two mappings deep.
    /// @custom:key assignable subscriptions[planId][subscriber].active
    function cancel(uint256 planId, address subscriber) external {
        subscriptions[planId][subscriber].active = false;
    }

    /// `\old` in a loop invariant, which `chargeMany` needs.
    function many(uint256 n) external {
        /// @custom:key invariant total == \old(total)
        for (uint256 i = 0; i < n; ++i) {}
    }

    function counted(uint256 n) external {
        /// @custom:key invariant i <= n
        for (uint256 i = 0; i < n; ++i) {}
    }
}
