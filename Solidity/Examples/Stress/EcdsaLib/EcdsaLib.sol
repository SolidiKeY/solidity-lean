// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// Recovery of secp256k1 signers over the `ecrecover` precompile. Written from
/// the Yellow Paper (Appendix F), EIP-2 (low s), EIP-191 and EIP-2098.
library Ecdsa {
    /// secp256k1n / 2, the largest s that EIP-2 accepts.
    uint256 internal constant HALF_ORDER =
        0x7FFFFFFFFFFFFFFFFFFFFFFFFFFFFFFF5D576E7357A4501DDFE92F46681B20A0;

    error InvalidSignature();
    error InvalidSignatureS(bytes32 s);
    error InvalidSignatureV(uint8 v);
    error InvalidSignatureLength(uint256 length);

    function recover(bytes32 digest, uint8 v, bytes32 r, bytes32 s)
        internal
        pure
        returns (address signer)
    {
        if (uint256(s) > HALF_ORDER) revert InvalidSignatureS(s);
        if (v != 27 && v != 28) revert InvalidSignatureV(v);
        signer = ecrecover(digest, v, r, s);
        if (signer == address(0)) revert InvalidSignature();
    }

    /// EIP-2098: the top bit of `vs` is the parity of y, the rest is s.
    function unpack(bytes32 vs) internal pure returns (uint8 v, bytes32 s) {
        s = bytes32(uint256(vs) & (type(uint256).max >> 1));
        unchecked {
            v = uint8((uint256(vs) >> 255) + 27);
        }
    }

    function recoverCompact(bytes32 digest, bytes32 r, bytes32 vs)
        internal
        pure
        returns (address)
    {
        (uint8 v, bytes32 s) = unpack(vs);
        return recover(digest, v, r, s);
    }

    /// 65 bytes `r || s || v` or 64 bytes `r || vs`.
    function recoverBytes(bytes32 digest, bytes memory signature)
        internal
        pure
        returns (address)
    {
        bytes32 r;
        bytes32 s;
        if (signature.length == 65) {
            uint8 v;
            assembly {
                r := mload(add(signature, 0x20))
                s := mload(add(signature, 0x40))
                v := byte(0, mload(add(signature, 0x60)))
            }
            return recover(digest, v, r, s);
        }
        if (signature.length == 64) {
            assembly {
                r := mload(add(signature, 0x20))
                s := mload(add(signature, 0x40))
            }
            return recoverCompact(digest, r, s);
        }
        revert InvalidSignatureLength(signature.length);
    }

    function toEthSignedMessageHash(bytes32 digest) internal pure returns (bytes32) {
        return keccak256(abi.encodePacked("\x19Ethereum Signed Message:\n32", digest));
    }
}

/// Accepts each digest once, when the authorized key signed it.
contract EcdsaLib {
    using Ecdsa for bytes32;

    address public owner;
    address public authority;
    bool public paused;
    uint256 public accepted;
    mapping(bytes32 => bool) public used;

    event OwnershipTransferred(address indexed previousOwner, address indexed newOwner);
    event AuthorityChanged(address indexed previousAuthority, address indexed newAuthority);
    event PauseChanged(bool paused);
    event DigestAccepted(bytes32 indexed digest, address indexed relayer);

    error NotOwner(address caller);
    error ZeroAddress();
    error Paused();
    error AlreadyUsed(bytes32 digest);
    error WrongSigner(address recovered);

    modifier onlyOwner() {
        if (msg.sender != owner) revert NotOwner(msg.sender);
        _;
    }

    modifier whenNotPaused() {
        if (paused) revert Paused();
        _;
    }

    /// @custom:key ensures owner == msg.sender && authority == initialAuthority && initialAuthority != 0
    /// @custom:key ensures !paused && accepted == 0
    constructor(address initialAuthority) {
        if (initialAuthority == address(0)) revert ZeroAddress();
        owner = msg.sender;
        authority = initialAuthority;
        emit OwnershipTransferred(address(0), msg.sender);
        emit AuthorityChanged(address(0), initialAuthority);
    }

    /// @custom:key ensures \old(owner) == msg.sender && newOwner != 0 && owner == newOwner
    /// @custom:key assignable owner
    function transferOwnership(address newOwner) external onlyOwner {
        if (newOwner == address(0)) revert ZeroAddress();
        emit OwnershipTransferred(owner, newOwner);
        owner = newOwner;
    }

    /// @custom:key ensures owner == msg.sender && newAuthority != 0 && authority == newAuthority
    /// @custom:key assignable authority
    function setAuthority(address newAuthority) external onlyOwner {
        if (newAuthority == address(0)) revert ZeroAddress();
        emit AuthorityChanged(authority, newAuthority);
        authority = newAuthority;
    }

    /// @custom:key ensures owner == msg.sender && paused == value
    /// @custom:key assignable paused
    function setPaused(bool value) external onlyOwner {
        paused = value;
        emit PauseChanged(value);
    }

    /// @custom:key ensures s <= 57896044618658097711785492504343953926418782139537452191302581570759080747168 && (v == 27 || v == 28) && \result != 0
    /// @custom:key assignable \nothing
    function recover(bytes32 digest, uint8 v, bytes32 r, bytes32 s) external pure returns (address) {
        return digest.recover(v, r, s);
    }

    /// @custom:key ensures vs % 57896044618658097711785492504343953926634992332820282019728792003956564819968 <= 57896044618658097711785492504343953926418782139537452191302581570759080747168 && \result != 0
    /// @custom:key assignable \nothing
    function recoverCompact(bytes32 digest, bytes32 r, bytes32 vs) external pure returns (address) {
        return digest.recoverCompact(r, vs);
    }

    /// @custom:key ensures (signature.length == 64 || signature.length == 65) && \result != 0
    /// @custom:key assignable \nothing
    function recoverBytes(bytes32 digest, bytes calldata signature) external pure returns (address) {
        return digest.recoverBytes(signature);
    }

    /// @custom:key assignable \nothing
    function messageHash(bytes32 digest) external pure returns (bytes32) {
        return digest.toEthSignedMessageHash();
    }

    /// @custom:key ensures s <= 57896044618658097711785492504343953926418782139537452191302581570759080747168 && (v == 27 || v == 28)
    /// @custom:key ensures !paused && !\old(used[digest]) && used[digest]
    /// @custom:key ensures \old(accepted) < 115792089237316195423570985008687907853269984665640564039457584007913129639935 -> accepted == \old(accepted) + 1
    /// @custom:key assignable used[digest], accepted
    function accept(bytes32 digest, uint8 v, bytes32 r, bytes32 s) external whenNotPaused {
        _accept(digest, digest.recover(v, r, s));
    }

    /// @custom:key ensures vs % 57896044618658097711785492504343953926634992332820282019728792003956564819968 <= 57896044618658097711785492504343953926418782139537452191302581570759080747168
    /// @custom:key ensures !paused && !\old(used[digest]) && used[digest]
    /// @custom:key ensures \old(accepted) < 115792089237316195423570985008687907853269984665640564039457584007913129639935 -> accepted == \old(accepted) + 1
    /// @custom:key assignable used[digest], accepted
    function acceptCompact(bytes32 digest, bytes32 r, bytes32 vs) external whenNotPaused {
        _accept(digest, digest.recoverCompact(r, vs));
    }

    /// @custom:key ensures signer == authority && !\old(used[digest]) && used[digest]
    /// @custom:key ensures \old(accepted) < 115792089237316195423570985008687907853269984665640564039457584007913129639935 -> accepted == \old(accepted) + 1
    /// @custom:key assignable used[digest], accepted
    function _accept(bytes32 digest, address signer) private {
        if (signer != authority) revert WrongSigner(signer);
        if (used[digest]) revert AlreadyUsed(digest);
        used[digest] = true;
        unchecked {
            ++accepted;
        }
        emit DigestAccepted(digest, msg.sender);
    }
}
