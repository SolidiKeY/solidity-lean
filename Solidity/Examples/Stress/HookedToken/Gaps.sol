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

    /// @custom:key ensures \result == (o == h || operators[h][o])
    function eitherExact(address o, address h) external view returns (bool) { return o == h || operators[h][o]; }

    /// @custom:key ensures \forall address h; \forall address p; h != msg.sender || p != o -> operators[h][p] == \old(operators[h][p])
    function pairFrame(address o) external { operators[msg.sender][o] = true; }

    /// @custom:key ensures balance[from] == \old(balance[from]) - a
    function debit(address from, uint256 a) external {
        uint256 b = balance[from];
        if (b < a) revert();
        unchecked { balance[from] = b - a; }
    }

    /// @custom:key requires balance[to] <= 1000 && a <= 1000
    /// @custom:key ensures balance[to] == \old(balance[to]) + a
    function creditSmall(address to, uint256 a) external { unchecked { balance[to] += a; } }

    /// @custom:key ensures \old(balance[to]) <= 1000 && a <= 1000 -> balance[to] == \old(balance[to]) + a
    function creditOld(address to, uint256 a) external { unchecked { balance[to] += a; } }

    /// @custom:key requires a <= supply
    /// @custom:key ensures supply == \old(supply) - a
    function lower(uint256 a) external { unchecked { supply -= a; } }

    /// @custom:key ensures supply == \old(supply)
    function hook(address h) external { IGapHook(h).note(1); }

    /// @custom:key ensures supply == \old(supply) + a
    function hookThenAdd(address h, uint256 a) external { IGapHook(h).note(a); supply += a; }

    /// @custom:key ensures supply == \old(supply) + a
    function lookThenAdd(address h, uint256 a) external {
        address r;
        try IGapHook(h).look(h) returns (address x) { r = x; } catch { revert(); }
        if (r != address(0)) { IGapHook(r).note(a); }
        supply += a;
    }
}
