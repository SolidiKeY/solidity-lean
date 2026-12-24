// SPDX-License-Identifier: MIT
pragma solidity ^0.8.26;

interface IToken {
    function transfer(address to, uint256 amount) external returns (bool);
}

/// The constructs of SlashingStaking.sol that stop the import or a proof, one function each.
contract Blockers {
    struct Entry {
        uint256 amount;
    }

    IToken public immutable token;
    uint256 public total;
    bool public paused;
    mapping(address => Entry[]) private _queue;

    constructor(IToken token_) {
        token = token_;
    }

    function testedCall(address to) external {
        if (!token.transfer(to, 1)) revert();
    }

    function requiredCall(address to) external {
        require(token.transfer(to, 1));
    }

    function storedCall(address to) external returns (bool ok) {
        ok = token.transfer(to, 1);
    }

    function triedCall(address to) external {
        try token.transfer(to, 1) returns (bool ok) {
            require(ok);
        } catch {
            revert();
        }
    }

    function oldInLoop(address who, uint256 n) external {
        /// @custom:key invariant total == \old(total)
        /// @custom:key decreases n - i
        for (uint256 i = 0; i < n; ++i) {
            _queue[who][i].amount = 0;
        }
    }

    /// @custom:key ensures total == \old(total)
    function direct(address who, uint256 n) external {
        /// @custom:key invariant true
        /// @custom:key decreases n - i
        for (uint256 i = 0; i < n; ++i) {
            _queue[who][i].amount = 0;
        }
    }

    /// @custom:key ensures total == \old(total)
    function pointer(address who, uint256 n) external {
        Entry[] storage queue = _queue[who];
        /// @custom:key invariant true
        /// @custom:key decreases n - i
        for (uint256 i = 0; i < n; ++i) {
            queue[i].amount = 0;
        }
    }

    /// @custom:key ensures total == \old(total)
    function pointerWithGhost(address who, uint256 n) external {
        Entry[] storage queue = _queue[who];
        uint256 before = total;
        /// @custom:key invariant total == before
        /// @custom:key decreases n - i
        for (uint256 i = 0; i < n; ++i) {
            queue[i].amount = 0;
        }
    }

    /// @custom:key ensures paused == value
    /// @custom:key assignable paused
    function framed(bool value) external {
        paused = value;
    }

    /// @custom:key ensures paused == value && total == \old(total)
    function unframed(bool value) external {
        paused = value;
    }

    mapping(address => uint256) public stakeOf;

    /// @custom:key ensures n <= \old(stakeOf[msg.sender])
    /// @custom:key ensures stakeOf[msg.sender] == \old(stakeOf[msg.sender]) - n
    function debit(uint256 n) external {
        uint256 available = stakeOf[msg.sender];
        if (available < n) revert();
        unchecked {
            stakeOf[msg.sender] = available - n;
        }
    }
}
