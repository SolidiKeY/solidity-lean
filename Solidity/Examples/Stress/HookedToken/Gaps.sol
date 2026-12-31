// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

// Minimal functions for what HookedToken.sol meets: one construct or clause each.
interface IGapHook {
    function look(address a) external view returns (address);
    function note(uint256 a) external;
    function noteBytes(bytes calldata d) external;
}

contract GapsConstructor {
    string name;
    constructor(string memory name_) { name = name_; }
}

contract Gaps {
    string name;
    uint256 supply;
    mapping(address => uint256) balance;
    mapping(address => mapping(address => bool)) operators;
    event Data(bytes d);

    function codeLength(address a) external view returns (bool) { return a.code.length != 0; }
    function bareValue(address h) external { address r = IGapHook(h).look(h); require(r != address(0)); }
    function bytesArgument(address h, bytes calldata d) external { IGapHook(h).noteBytes(d); }
    function bytesEvent(bytes calldata d) external { emit Data(d); }

    /// @custom:key ensures supply == \old(supply)
    /// @custom:key assignable \nothing
    function stringFrame() external {}

    /// @custom:key ensures \forall address h; \forall address p; h != msg.sender || p != o -> operators[h][p] == \old(operators[h][p])
    function pairFrame(address o) external { operators[msg.sender][o] = true; }

    /// @custom:key ensures balance[from] == \old(balance[from]) - a
    function debit(address from, uint256 a) external {
        uint256 b = balance[from];
        if (b < a) revert();
        unchecked { balance[from] = b - a; }
    }

    /// @custom:key ensures supply <= type(uint256).max
    function maxClause() external {}

    /// @custom:key ensures supply == \old(supply)
    function bytesUnused(bytes calldata d) external {}

    /// @custom:key ensures balance[from] == \old(balance[from]) - a
    function hookedDebit(address h, address from, uint256 a) external {
        address r;
        try IGapHook(h).look(from) returns (address x) { r = x; } catch { revert(); }
        if (r != address(0)) { IGapHook(r).note(a); }
        uint256 b = balance[from];
        if (b < a) revert();
        unchecked { balance[from] = b - a; }
    }

    /// @custom:key ensures b != address(0)
    function either(address a, address b) external { if (a == address(0) || b == address(0)) revert(); }

    /// @custom:key ensures \old(balance[from]) >= a
    function covered(address from, uint256 a) external {
        uint256 b = balance[from];
        if (b < a) revert();
        unchecked { balance[from] = b - a; }
    }

    function bump() external { supply = 1; }

    /// @custom:key ensures supply == \old(supply)
    function hook(address h) external { IGapHook(h).note(1); }
}
