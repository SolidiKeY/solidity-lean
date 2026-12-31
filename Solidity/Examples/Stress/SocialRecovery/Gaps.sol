// SPDX-License-Identifier: MIT
pragma solidity ^0.8.26;

/// @title The constructs and specifications of SocialRecovery that the verifier has trouble with
contract Gaps {
    struct Rec {
        uint64 at;
        uint32 count;
    }

    uint256 public limit;
    uint256 public value;
    uint256 public round;
    address public boss;
    Rec public rec;
    mapping(address => bool) public member;

    event Set(uint256 value);
    error TooLarge(uint256 value);

    constructor(address[] memory members) {
        for (uint256 i = 0; i < members.length; ++i) member[members[i]] = true;
    }

    function addAll(address[] calldata members) external {
        for (uint256 i = 0; i < members.length; ++i) member[members[i]] = true;
    }

    function addAllMemory(address[] memory members) public {
        for (uint256 i = 0; i < members.length; ++i) member[members[i]] = true;
    }

    function forward(address to, bytes calldata data) external {
        (bool ok, ) = to.call(data);
        require(ok);
    }

    /// @custom:key ensures value <= limit
    function setAtMost(uint256 x) external {
        if (x > limit) revert TooLarge(x);
        value = x;
    }

    /// @custom:key ensures !(value > limit)
    function setNotAbove(uint256 x) external {
        if (x > limit) revert TooLarge(x);
        value = x;
    }

    /// @custom:key requires rec.at != 0 -> value >= limit
    /// @custom:key ensures value >= limit
    function guardLater() external {
        if (rec.at == 0) revert();
        round = 1;
    }

    /// @custom:key requires value >= limit
    /// @custom:key ensures value >= limit
    function increment() external {
        value += 1;
    }

    function setBoth(uint256 x) external {
        if (x != 0) revert();
        if (limit != 0) revert();
        round = 1;
    }

    function failOne() external pure {
        revert TooLarge(1);
    }

    function failTwo() external pure {
        revert TooLarge(2);
    }

    function logOne() external {
        emit Set(1);
    }

    function logTwo() external {
        emit Set(2);
    }

    function clear() external {
        delete rec;
        unchecked {
            ++round;
        }
    }

    function replaceInline(address x) external {
        if (msg.sender != boss) revert();
        if (x == address(0) || x == boss || member[x]) revert();
        delete rec;
        unchecked {
            ++round;
        }
        boss = x;
    }

    modifier onlyBoss() {
        if (msg.sender != boss) revert();
        _;
    }

    function _check(address x) private view {
        if (x == address(0) || x == boss || member[x]) revert();
    }

    function _clear() private {
        delete rec;
        unchecked {
            ++round;
        }
    }

    function _setBoss(address x) private {
        boss = x;
    }

    function replaceSplit(address x) external onlyBoss {
        _check(x);
        _clear();
        _setBoss(x);
    }
}
