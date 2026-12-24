// SPDX-License-Identifier: MIT
pragma solidity ^0.8.26;

interface IVotes {
    function getPastVotes(address account, uint256 timepoint) external view returns (uint256);
}

/// Constructs of GovernorTimelock the import refuses, one per function.
contract Refused {
    struct Record { bytes32 hash; }
    event Data(bytes data);
    IVotes public token;
    uint256 public count;
    mapping(uint256 => Record) public records;

    function hashIntoStorage(bytes calldata data) external { Record storage p = records[1]; p.hash = keccak256(data); }
    function interfaceCall() external { uint256 votes = token.getPastVotes(msg.sender, 1); count = votes; }
    function uncheckedIncrement() external returns (uint256 id) { unchecked { id = ++count; } }
    function callWithData(address target, bytes calldata data) external { (bool ok, ) = target.call{value: 1}(data); require(ok); }
    function emitData(bytes calldata data) external { emit Data(data); }
}

/// The rewritings of the same constructs the port uses.
contract Ported {
    struct Record { bytes32 hash; }
    event Data(bytes data);
    IVotes public token;
    uint256 public count;
    mapping(uint256 => Record) public records;

    function hashIntoStorage(bytes calldata data) external { bytes32 hash = keccak256(data); Record storage p = records[1]; p.hash = hash; }
    function interfaceCall() external {
        try token.getPastVotes(msg.sender, 1) returns (uint256 votes) { count = votes; } catch { revert(); }
    }
    function uncheckedIncrement() external returns (uint256 id) { unchecked { ++count; } id = count; }
    function callWithData(address target, bytes calldata) external { (bool ok, ) = target.call{value: 1}(""); require(ok); }
    function emitData(bytes calldata) external { emit Data(""); }
}

/// A clause that hashes a calldata argument.
contract HashClause {
    bytes32 public stored;

    /// @custom:key ensures stored == keccak256(data)
    function store(bytes calldata data) external { bytes32 found = keccak256(data); stored = found; }
}

/// One write to a two-key mapping, with and without the frame of the write.
contract NestedFrame {
    mapping(uint256 => mapping(address => bool)) public voted;

    /// @custom:key ensures voted[id][msg.sender]
    function vote(uint256 id) external { voted[id][msg.sender] = true; }
    /// @custom:key ensures voted[id][msg.sender]
    /// @custom:key assignable voted[id][msg.sender]
    function voteFramed(uint256 id) external { voted[id][msg.sender] = true; }
}

/// A checked sum compared in a condition.
contract NarrowSum {
    struct Tally { uint256 yes; uint256 abstain; }
    uint256 public quorum;
    mapping(uint256 => Tally) public tallies;

    /// @custom:key ensures \result == 5 -> quorum <= tallies[id].yes + tallies[id].abstain
    function outcome(uint256 id) external view returns (uint256) {
        Tally storage p = tallies[id];
        if (p.yes + p.abstain < quorum) return 3;
        return 5;
    }
}

/// The same function where the struct has four more fields, which nothing reads.
contract WideSum {
    struct Tally { uint256 yes; uint256 abstain; uint256 start; uint256 end; bool canceled; bool executed; }
    uint256 public quorum;
    mapping(uint256 => Tally) public tallies;

    /// @custom:key ensures \result == 5 -> quorum <= tallies[id].yes + tallies[id].abstain
    function outcome(uint256 id) external view returns (uint256) {
        Tally storage p = tallies[id];
        if (p.yes + p.abstain < quorum) return 3;
        return 5;
    }
}
