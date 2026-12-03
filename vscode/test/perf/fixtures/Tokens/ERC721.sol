// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/Tokens/ERC721.lean
pragma solidity 0.8.34;

// Local Contract definition ERC721 at source line 30
contract ERC721 {

  mapping(uint => address) _ownerOf;
  mapping(address => uint) _balanceOf;
  mapping(uint => address) _approvals;
  mapping(address => mapping(address => bool)) isApprovedForAll;

// Lean specification: ensures \result == _ownerOf[id] && \result != address(0);
// Lean specification: assignable \nothing;
  function ownerOf(uint id) internal returns (address owner) {
    owner = _ownerOf[id];
    require(owner != address(0));
  }
// Lean specification: ensures \result == _balanceOf[owner];
// Lean specification: assignable \nothing;
  function balanceOf(address owner) internal returns (uint) {
    require(owner != address(0));
    return _balanceOf[owner];
  }
// Lean specification: ensures isApprovedForAll[msg.sender][operator] == approved;
// Lean specification: assignable isApprovedForAll[msg.sender][operator];
  function setApprovalForAll(address operator, bool approved) internal {
    isApprovedForAll[msg.sender][operator] = approved;
  }
// Lean specification: ensures _approvals[id] == spender;
// Lean specification: assignable _approvals[id];
  function approve(address spender, uint id) internal {
    address owner = _ownerOf[id];
    require(msg.sender == owner || isApprovedForAll[owner][msg.sender]);
    _approvals[id] = spender;
  }
// Lean specification: ensures \result == _approvals[id] && _ownerOf[id] != address(0);
// Lean specification: assignable \nothing;
  function getApproved(uint id) internal returns (address) {
    require(_ownerOf[id] != address(0));
    return _approvals[id];
  }
// Lean specification: ensures \result == (spender == owner || isApprovedForAll[owner][spender] || spender == _approvals[id]);
// Lean specification: assignable \nothing;
  function _isApprovedOrOwner(address owner, address spender, uint id) internal returns (bool) {
    return spender == owner || isApprovedForAll[owner][spender] || spender == _approvals[id];
  }
// Lean specification: ensures _ownerOf[id] == to && _approvals[id] == address(0);
// Lean specification: ensures \forall address a; _ownerOf[id] == a -> a == to;
// Lean specification: ensures holder != to -> _balanceOf[holder] == \old(_balanceOf[holder]) - 1 && _balanceOf[to] == \old(_balanceOf[to]) + 1;
// Lean specification: ensures holder == to -> _balanceOf[holder] == \old(_balanceOf[holder]);
// Lean specification: assignable _balanceOf[holder], _balanceOf[to], _ownerOf[id], _approvals[id];
  function transferFrom(address holder, address to, uint id) internal {
    require(holder == _ownerOf[id]);
    require(to != address(0));
    require(_isApprovedOrOwner(holder, msg.sender, id));
    _balanceOf[holder] -= 1;
    _balanceOf[to]++;
    _ownerOf[id] = to;
    delete _approvals[id];
  }
// Lean specification: ensures _ownerOf[id] == to && to != address(0);
// Lean specification: ensures _balanceOf[to] == \old(_balanceOf[to]) + 1;
// Lean specification: assignable _balanceOf[to], _ownerOf[id];
  function _mint(address to, uint id) internal {
    require(to != address(0));
    require(_ownerOf[id] == address(0));
    _balanceOf[to]++;
    _ownerOf[id] = to;
  }
// Lean specification: ensures _ownerOf[id] == address(0) && _approvals[id] == address(0);
// Lean specification: ensures _balanceOf[\old(_ownerOf[id])] == \old(_balanceOf[_ownerOf[id]]) - 1;
// Lean specification: assignable _balanceOf[_ownerOf[id]], _ownerOf[id], _approvals[id];
  function _burn(uint id) internal {
    address owner = _ownerOf[id];
    require(owner != address(0));
    _balanceOf[owner] -= 1;
    delete _ownerOf[id];
    delete _approvals[id];
  }
}

// Preparatory literal-call scenario; not a verifier result or historical source.
contract ERC721EditorLiterals is ERC721 {
  function ownerOfTokenOneForEditor() external returns (address) { return ownerOf(1); }
}
