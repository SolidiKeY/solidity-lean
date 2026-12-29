// SPDX-License-Identifier: MIT
pragma solidity ^0.8.20;

/// k-of-n wallet: anyone may relay a transaction that `threshold` owners signed
/// (EIP-712 digest over target, value, calldata, nonce and deadline). Signatures
/// are ordered by strictly ascending signer, so distinctness costs one comparison.
contract SignatureMultisigPort {
    event Deposit(address indexed sender, uint256 amount);
    event Executed(bytes32 indexed digest, uint256 indexed nonce, address indexed to, uint256 value);
    event NonceCancelled(uint256 indexed nonce);
    event OwnerAdded(address indexed owner);
    event OwnerRemoved(address indexed owner);
    event ThresholdChanged(uint256 threshold);

    error OnlySelf();
    error Reentrancy();
    error Expired(uint256 deadline);
    error InvalidOwner(address owner);
    error InvalidThreshold(uint256 threshold, uint256 owners);
    error InvalidSignatureCount(uint256 given, uint256 required);
    error InvalidSignature(uint256 index);
    error SignersNotAscending(address previous, address signer);
    error CallFailed();

    bytes32 private constant DOMAIN_TYPEHASH =
        keccak256("EIP712Domain(string name,string version,uint256 chainId,address verifyingContract)");
    bytes32 private constant EXECUTE_TYPEHASH =
        keccak256("Execute(address to,uint256 value,bytes data,uint256 nonce,uint256 deadline)");
    /// Half the secp256k1 order: a larger `s` is the malleable twin of a signature.
    uint256 private constant HALF_ORDER =
        0x7fffffffffffffffffffffffffffffff5d576e7357a4501ddfe92f46681b20a0;

    mapping(address => bool) public isOwner;
    uint256 public ownerCount;
    uint256 public threshold;
    uint256 public nonce;
    bool private locked;
    /// CHANGED (1): `block.chainid` is refused; the chain id is fixed at deployment.
    uint256 private chainId;

    modifier onlySelf() {
        if (msg.sender != address(this)) revert OnlySelf();
        _;
    }

    modifier nonReentrant() {
        if (locked) revert Reentrancy();
        locked = true;
        _;
        locked = false;
    }

    constructor(address[] memory owners, uint256 required, uint256 chain) {
        chainId = chain;
        for (uint256 i = 0; i < owners.length; ) {
            address owner = owners[i];
            if (owner == address(0) || isOwner[owner]) revert InvalidOwner(owner);
            isOwner[owner] = true;
            emit OwnerAdded(owner);
            unchecked { ++i; }
        }
        if (required == 0 || required > owners.length) {
            revert InvalidThreshold(required, owners.length);
        }
        ownerCount = owners.length;
        threshold = required;
        emit ThresholdChanged(required);
    }

    /// @custom:key ensures nonce == \old(nonce) && threshold == \old(threshold) && ownerCount == \old(ownerCount)
    /// @custom:key assignable \nothing
    receive() external payable {
        emit Deposit(msg.sender, msg.value);
    }

    /// Runs one transaction signed by at least `threshold` owners.
    /// @custom:key ensures nonce == \old(nonce) + 1 && block.timestamp <= deadline
    /// @custom:key ensures !\old(locked) && !locked
    /// @custom:key ensures v.length >= threshold && r.length == v.length && s.length == v.length
    function execute(
        address to,
        uint256 value,
        bytes calldata data,
        uint256 deadline,
        uint8[] calldata v,
        bytes32[] calldata r,
        bytes32[] calldata s
    ) external nonReentrant {
        if (block.timestamp > deadline) revert Expired(deadline);
        uint256 current = nonce;
        bytes32 digest = transactionDigest(to, value, data, current, deadline);
        _checkSignatures(digest, v, r, s);
        unchecked { nonce = current + 1; }
        (bool ok, ) = to.call{value: value}(""); // CHANGED (2): sends no data, returns none
        if (!ok) revert CallFailed();
        emit Executed(digest, current, to, value);
    }

    /// Voids every signature over the current nonce.
    /// @custom:key ensures msg.sender == address(this) && nonce == \old(nonce) + 1
    /// @custom:key assignable nonce
    function cancelNonce() external onlySelf {
        emit NonceCancelled(nonce);
        nonce += 1;
    }

    /// @custom:key ensures msg.sender == address(this) && owner != address(0)
    /// @custom:key ensures !\old(isOwner[owner]) && isOwner[owner]
    /// @custom:key ensures \old(ownerCount) < 115792089237316195423570985008687907853269984665640564039457584007913129639935 -> ownerCount == \old(ownerCount) + 1
    /// @custom:key assignable isOwner[owner], ownerCount
    function addOwner(address owner) external onlySelf {
        if (owner == address(0) || isOwner[owner]) revert InvalidOwner(owner);
        isOwner[owner] = true;
        unchecked { ++ownerCount; }
        emit OwnerAdded(owner);
    }

    /// @custom:key ensures msg.sender == address(this)
    /// @custom:key ensures \old(isOwner[owner]) && !isOwner[owner]
    /// @custom:key ensures ownerCount == \old(ownerCount) - 1 && threshold <= ownerCount
    /// @custom:key assignable isOwner[owner], ownerCount
    function removeOwner(address owner) external onlySelf {
        if (!isOwner[owner]) revert InvalidOwner(owner);
        if (ownerCount <= threshold) revert InvalidThreshold(threshold, ownerCount);
        isOwner[owner] = false;
        unchecked { --ownerCount; }
        emit OwnerRemoved(owner);
    }

    /// @custom:key ensures msg.sender == address(this)
    /// @custom:key ensures threshold == required && 0 < required && required <= ownerCount
    /// @custom:key assignable threshold
    function changeThreshold(uint256 required) external onlySelf {
        if (required == 0 || required > ownerCount) revert InvalidThreshold(required, ownerCount);
        threshold = required;
        emit ThresholdChanged(required);
    }

    function domainSeparator() public view returns (bytes32) {
        return keccak256(
            abi.encode(
                DOMAIN_TYPEHASH,
                keccak256("SignatureMultisig"),
                keccak256("1"),
                chainId,
                address(this)
            )
        );
    }

    /// The EIP-712 digest the owners sign.
    function transactionDigest(
        address to,
        uint256 value,
        bytes calldata data,
        uint256 txNonce,
        uint256 deadline
    ) public view returns (bytes32) {
        bytes32 structHash = keccak256(
            abi.encode(EXECUTE_TYPEHASH, to, value, keccak256(data), txNonce, deadline)
        );
        return keccak256(abi.encodePacked("\x19\x01", domainSeparator(), structHash));
    }

    /// Reverts unless the arrays hold at least `threshold` valid signatures over
    /// `digest`, by owners in strictly ascending order.
    function _checkSignatures(
        bytes32 digest,
        uint8[] calldata v,
        bytes32[] calldata r,
        bytes32[] calldata s
    ) internal view {
        uint256 count = v.length;
        if (count < threshold || r.length != count || s.length != count) {
            revert InvalidSignatureCount(count, threshold);
        }
        address previous = address(0);
        for (uint256 i = 0; i < count; ) {
            uint8 vi = v[i]; // CHANGED (3): elements are read into locals first
            bytes32 ri = r[i];
            bytes32 si = s[i];
            if (uint256(si) > HALF_ORDER) revert InvalidSignature(i);
            address signer = ecrecover(digest, vi, ri, si);
            if (signer <= previous) revert SignersNotAscending(previous, signer);
            if (!isOwner[signer]) revert InvalidOwner(signer);
            previous = signer;
            unchecked { ++i; }
        }
    }
}
