// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

interface IERC20 {
    function transfer(address to, uint256 amount) external returns (bool);
}

/// A struct member of contract type.
contract TokenField {
    struct Pool { IERC20 token; }
    Pool pool;
    function token() external view returns (address) { return address(pool.token); }
}

/// The same member with the address it holds.
contract AddressField {
    struct Pool { address token; }
    Pool pool;
    function token() external view returns (address) { return pool.token; }
}

/// The Boolean result of an external call, read in a condition.
contract CallInCondition {
    IERC20 token;
    function pay(uint256 amount) external { if (!token.transfer(msg.sender, amount)) revert(); }
}

/// The same call as a `try`.
contract CallInTry {
    IERC20 token;
    function pay(uint256 amount) external {
        try token.transfer(msg.sender, amount) returns (bool ok) { if (!ok) revert(); } catch { revert(); }
    }
}
