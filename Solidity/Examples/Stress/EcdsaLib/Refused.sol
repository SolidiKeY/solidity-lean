// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// Specifications of `EcdsaLib` that the specification reader refuses, one per function.
contract Refused {
    uint256 public accepted;

    /// @custom:key ensures uint256(s) <= 10
    function castInClause(bytes32 s) external pure {
        require(uint256(s) <= 10);
    }

    /// @custom:key ensures \result == ecrecover(digest, v, r, s)
    function recoverInClause(bytes32 digest, uint8 v, bytes32 r, bytes32 s) external pure returns (address) {
        return ecrecover(digest, v, r, s);
    }

    /// @custom:key ensures \result == keccak256(abi.encodePacked(digest))
    function hashInClause(bytes32 digest) external pure returns (bytes32) {
        return keccak256(abi.encodePacked(digest));
    }

    /// @custom:key ensures \old(accepted) < 100 -> accepted == \old(accepted) + 1
    function count() external {
        unchecked {
            ++accepted;
        }
    }
}
