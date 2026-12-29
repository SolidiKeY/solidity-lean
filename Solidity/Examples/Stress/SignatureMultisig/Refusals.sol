// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

contract ChainId {
    function f() external view returns (uint256) { return block.chainid; }
}

contract CallWithData {
    function f(address to, bytes calldata data) external {
        (bool ok, ) = to.call(data);
        require(ok);
    }
}

contract CallResult {
    function f(address to) external returns (bytes memory result) {
        bool ok;
        (ok, result) = to.call{value: 1}("");
        require(ok);
    }
}

contract EncodeElement {
    function f(bytes32 h, uint8 v, bytes32 r, bytes32[] calldata s) external pure returns (address) {
        return ecrecover(h, v, r, s[0]);
    }
}

contract EncodeLocal {
    function f(bytes32 h, uint8 v, bytes32 r, bytes32[] calldata s) external pure returns (address) {
        bytes32 s0 = s[0];
        return ecrecover(h, v, r, s0);
    }
}

contract OwnersConstructor {
    address public first;
    constructor(address[] memory owners) { first = owners[0]; }
}

contract OwnersConstructorWide {
    uint256 public first;
    constructor(uint256[] memory owners) { first = owners[0]; }
}

contract OwnersFunction {
    address public first;
    function f(address[] memory owners) external { first = owners[0]; }
}

contract SignerSpec {
    /// @custom:key ensures \result == ecrecover(h, v, r, s)
    function f(bytes32 h, uint8 v, bytes32 r, bytes32 s) external pure returns (address) {
        return ecrecover(h, v, r, s);
    }
}

contract LengthSpec {
    /// @custom:key ensures v.length >= 1
    function f(uint8[] calldata v) external pure { require(v.length >= 1); }
}

contract LengthSpecWide {
    /// @custom:key ensures v.length >= 1
    function f(uint256[] calldata v) external pure { require(v.length >= 1); }
}

contract Decrement {
    uint256 public n;
    uint256 public low;
    /// @custom:key ensures n == \old(n) - 1
    function f() external {
        if (n <= low) revert();
        unchecked { --n; }
    }
    /// @custom:key ensures n == \old(n) - 1
    function g() external {
        if (n <= low) revert();
        n -= 1;
    }
}

contract Encode {
    function f(uint256 a) external pure returns (bytes32) { return keccak256(abi.encode(a)); }
}

contract HashSpec {
    /// @custom:key ensures \result == keccak256(abi.encode(a))
    function f(uint256 a) external pure returns (bytes32) { return keccak256(abi.encode(a)); }
}
