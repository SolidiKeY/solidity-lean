// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// Clauses `EcdsaLib` could not state, or states without: one per function.
contract Refused {
    address public authority;
    uint256 public accepted;
    mapping(bytes32 => bool) public used;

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

    /// @custom:key ensures \old(accepted) < 115792089237316195423570985008687907853269984665640564039457584007913129639935 -> accepted == \old(accepted) + 1
    function count() external {
        unchecked {
            ++accepted;
        }
    }

    /// The body of `EcdsaLib._accept`, with the one clause its specification leaves out.
    /// @custom:key ensures \old(accepted) < 115792089237316195423570985008687907853269984665640564039457584007913129639935 -> accepted == \old(accepted) + 1
    function countAccepted(bytes32 digest, address signer) external {
        if (signer != authority) revert();
        if (used[digest]) revert();
        used[digest] = true;
        unchecked {
            ++accepted;
        }
    }

    /// @custom:key ensures accepted == (\old(accepted) + 1) % 2**256
    function countModulo() external {
        unchecked {
            ++accepted;
        }
    }
}
