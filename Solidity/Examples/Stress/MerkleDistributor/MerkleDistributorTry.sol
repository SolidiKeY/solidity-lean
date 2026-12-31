// SPDX-License-Identifier: MIT
pragma solidity ^0.8.26;

/// The part of ERC-20 the distributor uses.
interface IERC20 {
    function transfer(address to, uint256 amount) external returns (bool);
    function balanceOf(address account) external view returns (uint256);
}

/// A Merkle airdrop: `merkleRoot` commits to leaves
/// `keccak256(abi.encodePacked(index, account, amount))`, inner nodes hash
/// their two children in ascending order, and a bitmap records the indices
/// already paid.
contract MerkleDistributor {
    error NotOwner(address caller);
    error NotPendingOwner(address caller);
    error ZeroAddress();
    error EnforcedPause();
    error ClaimWindowClosed(uint256 deadline);
    error ClaimWindowOpen(uint256 deadline);
    error AlreadyClaimed(uint256 index);
    error InvalidProof(uint256 index);
    error TransferFailed();

    event Claimed(uint256 indexed index, address indexed account, uint256 amount);
    event PausedSet(bool paused);
    event OwnershipTransferStarted(address indexed previousOwner, address indexed newOwner);
    event OwnershipTransferred(address indexed previousOwner, address indexed newOwner);
    event Swept(address indexed to, uint256 amount);

    IERC20 public immutable token;
    bytes32 public immutable merkleRoot;
    uint256 public immutable claimDeadline;

    address public owner;
    address public pendingOwner;
    bool public paused;
    uint256 public totalClaimed;
    mapping(uint256 => uint256) private claimedBitMap;

    modifier onlyOwner() {
        if (msg.sender != owner) revert NotOwner(msg.sender);
        _;
    }

    modifier whenNotPaused() {
        if (paused) revert EnforcedPause();
        _;
    }

    /// @custom:key ensures owner == msg.sender && pendingOwner == address(0) && !paused && totalClaimed == 0
    /// @custom:key ensures address(token_) != address(0) && address(token) == address(token_)
    /// @custom:key ensures merkleRoot == merkleRoot_ && claimDeadline == claimDeadline_
    constructor(IERC20 token_, bytes32 merkleRoot_, uint256 claimDeadline_) {
        if (address(token_) == address(0)) revert ZeroAddress();
        token = token_;
        merkleRoot = merkleRoot_;
        claimDeadline = claimDeadline_;
        owner = msg.sender;
        emit OwnershipTransferred(address(0), msg.sender);
    }

    /// Whether `index` has been paid.
    /// @custom:key assignable \nothing
    function isClaimed(uint256 index) public view returns (bool) {
        uint256 wordIndex = index >> 8;
        uint256 mask = 1 << (index & 0xff);
        return claimedBitMap[wordIndex] & mask == mask;
    }

    /// Pays `amount` to `account` once, against a proof that
    /// `(index, account, amount)` is a leaf under `merkleRoot`.
    /// @custom:key ensures !\old(paused) && block.timestamp <= claimDeadline
    /// @custom:key ensures totalClaimed == \old(totalClaimed) + amount
    /// @custom:key ensures owner == \old(owner) && pendingOwner == \old(pendingOwner) && paused == \old(paused)
    function claim(uint256 index, address account, uint256 amount, bytes32[] calldata merkleProof)
        external
        whenNotPaused
    {
        if (block.timestamp > claimDeadline) revert ClaimWindowClosed(claimDeadline);
        if (isClaimed(index)) revert AlreadyClaimed(index);

        bytes32 leaf = keccak256(abi.encodePacked(index, account, amount));
        if (!_verify(merkleProof, merkleRoot, leaf)) revert InvalidProof(index);

        _setClaimed(index);
        totalClaimed += amount;
        try token.transfer(account, amount) returns (bool ok) {
            if (!ok) revert TransferFailed();
        } catch (bytes memory reason) {
            assembly { revert(add(reason, 32), mload(reason)) }
        }
        emit Claimed(index, account, amount);
    }

    /// @custom:key ensures \old(owner) == msg.sender && paused == paused_
    /// @custom:key assignable paused
    function setPaused(bool paused_) external onlyOwner {
        paused = paused_;
        emit PausedSet(paused_);
    }

    /// @custom:key ensures \old(owner) == msg.sender && newOwner != address(0) && pendingOwner == newOwner
    /// @custom:key assignable pendingOwner
    function transferOwnership(address newOwner) external onlyOwner {
        if (newOwner == address(0)) revert ZeroAddress();
        pendingOwner = newOwner;
        emit OwnershipTransferStarted(owner, newOwner);
    }

    /// @custom:key ensures \old(pendingOwner) == msg.sender && owner == msg.sender && pendingOwner == address(0)
    /// @custom:key assignable owner, pendingOwner
    function acceptOwnership() external {
        if (msg.sender != pendingOwner) revert NotPendingOwner(msg.sender);
        address previousOwner = owner;
        owner = msg.sender;
        delete pendingOwner;
        emit OwnershipTransferred(previousOwner, msg.sender);
    }

    /// Returns the unclaimed tokens once the claim window has closed.
    /// @custom:key ensures \old(owner) == msg.sender && block.timestamp > claimDeadline && to != address(0)
    /// @custom:key assignable \nothing
    function sweep(address to) external onlyOwner {
        if (block.timestamp <= claimDeadline) revert ClaimWindowOpen(claimDeadline);
        if (to == address(0)) revert ZeroAddress();
        uint256 amount;
        try token.balanceOf(address(this)) returns (uint256 balance) {
            amount = balance;
        } catch (bytes memory reason) {
            assembly { revert(add(reason, 32), mload(reason)) }
        }
        try token.transfer(to, amount) returns (bool ok) {
            if (!ok) revert TransferFailed();
        } catch (bytes memory reason) {
            assembly { revert(add(reason, 32), mload(reason)) }
        }
        emit Swept(to, amount);
    }

    /// @custom:key assignable claimedBitMap[*]
    function _setClaimed(uint256 index) private {
        uint256 wordIndex = index >> 8;
        uint256 mask = 1 << (index & 0xff);
        claimedBitMap[wordIndex] |= mask;
    }

    /// Folds `proof` over `leaf` and compares the result with `root`.
    /// @custom:key assignable \nothing
    function _verify(bytes32[] calldata proof, bytes32 root, bytes32 leaf) private pure returns (bool) {
        bytes32 computed = leaf;
        uint256 length = proof.length;
        for (uint256 i = 0; i < length; ) {
            computed = _hashPair(computed, proof[i]);
            unchecked {
                ++i;
            }
        }
        return computed == root;
    }

    /// The hash of an inner node: its children in ascending order.
    /// @custom:key assignable \nothing
    function _hashPair(bytes32 a, bytes32 b) private pure returns (bytes32) {
        return a < b ? keccak256(abi.encodePacked(a, b)) : keccak256(abi.encodePacked(b, a));
    }
}
