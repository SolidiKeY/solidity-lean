// SPDX-License-Identifier: MIT
pragma solidity ^0.8.26;

/// Owner-operated double-ended queue of 32-byte items.
///
/// Items live in a mapping at the indices [_begin, _end), read modulo 2^128:
/// both indices are int128 and move in unchecked blocks, so the occupied
/// window may cross from type(int128).max to type(int128).min. The queue is
/// empty when the indices meet, so it holds at most 2^128 - 1 items: a push
/// that would make them meet is refused.
/// @custom:key invariant _begin >= -170141183460469231731687303715884105728 && _begin <= 170141183460469231731687303715884105727
/// @custom:key invariant _end >= -170141183460469231731687303715884105728 && _end <= 170141183460469231731687303715884105727
contract DoubleEndedQueue {
    error Unauthorized(address caller);
    error ZeroOwner();
    error QueueEmpty();
    error QueueFull();
    error IndexOutOfBounds(uint256 index);

    event OwnershipTransferred(address indexed previousOwner, address indexed newOwner);
    event PushedBack(int128 indexed index, bytes32 value);
    event PushedFront(int128 indexed index, bytes32 value);
    event PoppedBack(int128 indexed index, bytes32 value);
    event PoppedFront(int128 indexed index, bytes32 value);
    event Cleared(address indexed by);

    address public owner;
    int128 private _begin;
    int128 private _end;
    mapping(int128 => bytes32) private _data;

    modifier onlyOwner() {
        if (msg.sender != owner) revert Unauthorized(msg.sender);
        _;
    }

    /// @custom:key ensures owner == initialOwner && initialOwner != address(0)
    /// @custom:key ensures _begin == 0 && _end == 0
    constructor(address initialOwner) {
        if (initialOwner == address(0)) revert ZeroOwner();
        owner = initialOwner;
        emit OwnershipTransferred(address(0), initialOwner);
    }

    /// @custom:key ensures msg.sender == \old(owner) && owner == newOwner && newOwner != address(0)
    /// @custom:key assignable owner
    function transferOwnership(address newOwner) external onlyOwner {
        if (newOwner == address(0)) revert ZeroOwner();
        emit OwnershipTransferred(owner, newOwner);
        owner = newOwner;
    }

    /// @custom:key ensures msg.sender == owner && _data[\old(_end)] == value && _end != _begin
    /// @custom:key ensures \old(_end) < 170141183460469231731687303715884105727 -> _end == \old(_end) + 1
    /// @custom:key ensures \old(_end) == 170141183460469231731687303715884105727 -> _end == -170141183460469231731687303715884105728
    /// @custom:key assignable _end, _data[_end]
    function pushBack(bytes32 value) external onlyOwner {
        unchecked {
            int128 backIndex = _end;
            if (backIndex + 1 == _begin) revert QueueFull();
            _data[backIndex] = value;
            _end = backIndex + 1;
            emit PushedBack(backIndex, value);
        }
    }

    /// @custom:key ensures msg.sender == owner && _data[_begin] == value && _begin != _end
    /// @custom:key ensures \old(_begin) > -170141183460469231731687303715884105728 -> _begin == \old(_begin) - 1
    /// @custom:key ensures \old(_begin) == -170141183460469231731687303715884105728 -> _begin == 170141183460469231731687303715884105727
    /// @custom:key ensures \forall int k; k != _begin -> _data[k] == \old(_data[k])
    /// @custom:key ensures _end == \old(_end) && owner == \old(owner)
    function pushFront(bytes32 value) external onlyOwner {
        unchecked {
            int128 frontIndex = _begin - 1;
            if (frontIndex == _end) revert QueueFull();
            _data[frontIndex] = value;
            _begin = frontIndex;
            emit PushedFront(frontIndex, value);
        }
    }

    /// @custom:key ensures msg.sender == owner && \old(_begin) != \old(_end)
    /// @custom:key ensures \old(_end) > -170141183460469231731687303715884105728 -> _end == \old(_end) - 1 && \result == \old(_data[_end - 1])
    /// @custom:key ensures \old(_end) == -170141183460469231731687303715884105728 -> _end == 170141183460469231731687303715884105727 && \result == \old(_data[170141183460469231731687303715884105727])
    /// @custom:key ensures _data[_end] == 0
    /// @custom:key ensures \forall int k; k != _end -> _data[k] == \old(_data[k])
    /// @custom:key ensures _begin == \old(_begin) && owner == \old(owner)
    function popBack() external onlyOwner returns (bytes32 value) {
        unchecked {
            int128 backIndex = _end;
            if (backIndex == _begin) revert QueueEmpty();
            --backIndex;
            value = _data[backIndex];
            delete _data[backIndex];
            _end = backIndex;
            emit PoppedBack(backIndex, value);
        }
    }

    /// @custom:key ensures msg.sender == owner && \old(_begin) != \old(_end)
    /// @custom:key ensures \result == \old(_data[_begin]) && _data[\old(_begin)] == 0
    /// @custom:key ensures \old(_begin) < 170141183460469231731687303715884105727 -> _begin == \old(_begin) + 1
    /// @custom:key ensures \old(_begin) == 170141183460469231731687303715884105727 -> _begin == -170141183460469231731687303715884105728
    /// @custom:key assignable _begin, _data[_begin]
    function popFront() external onlyOwner returns (bytes32 value) {
        unchecked {
            int128 frontIndex = _begin;
            if (frontIndex == _end) revert QueueEmpty();
            value = _data[frontIndex];
            delete _data[frontIndex];
            _begin = frontIndex + 1;
            emit PoppedFront(frontIndex, value);
        }
    }

    /// Forgets every item in constant time; the slots themselves stay written.
    /// @custom:key ensures msg.sender == owner && _begin == 0 && _end == 0
    /// @custom:key assignable _begin, _end
    function clear() external onlyOwner {
        _begin = 0;
        _end = 0;
        emit Cleared(msg.sender);
    }

    /// @custom:key ensures \result == _data[_begin] && _begin != _end
    /// @custom:key assignable \nothing
    function front() external view returns (bytes32) {
        if (_begin == _end) revert QueueEmpty();
        return _data[_begin];
    }

    /// @custom:key ensures _begin != _end
    /// @custom:key ensures _end > -170141183460469231731687303715884105728 -> \result == _data[_end - 1]
    /// @custom:key ensures _end == -170141183460469231731687303715884105728 -> \result == _data[170141183460469231731687303715884105727]
    /// @custom:key assignable \nothing
    function back() external view returns (bytes32) {
        if (_begin == _end) revert QueueEmpty();
        unchecked {
            return _data[_end - 1];
        }
    }

    /// The item at position `index`, counted from the front.
    /// @custom:key assignable \nothing
    function at(uint256 index) external view returns (bytes32) {
        if (index >= length()) revert IndexOutOfBounds(index);
        unchecked {
            return _data[_begin + int128(uint128(index))];
        }
    }

    /// @custom:key ensures \result == 0 <-> _begin == _end
    /// @custom:key assignable \nothing
    function length() public view returns (uint256) {
        unchecked {
            return uint256(uint128(_end - _begin));
        }
    }

    /// @custom:key ensures \result <-> _begin == _end
    /// @custom:key assignable \nothing
    function empty() external view returns (bool) {
        return _begin == _end;
    }
}
