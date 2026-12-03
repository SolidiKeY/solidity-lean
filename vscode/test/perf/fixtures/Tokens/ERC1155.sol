// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/Tokens/ERC1155.lean
pragma solidity 0.8.34;

// Local Contract definition ERC1155 at source line 38
contract ERC1155 {

  mapping(uint => mapping(address => uint)) _balances;
  mapping(address => mapping(address => bool)) _operatorApprovals;
// Lean specification: ensures \result == _balances[id][account];
// Lean specification: assignable \nothing;
  function balanceOf(address account, uint id) internal returns (uint) {
    return _balances[id][account];
  }
// Lean specification: ensures \result == _operatorApprovals[account][operator];
// Lean specification: assignable \nothing;
  function isApprovedForAll(address account, address operator) internal returns (bool) {
    return _operatorApprovals[account][operator];
  }
// Lean specification: ensures _operatorApprovals[owner][operator] == approved && operator != address(0);
// Lean specification: assignable _operatorApprovals[owner][operator];
  function _setApprovalForAll(address owner, address operator, bool approved) internal {
    require(operator != address(0));
    _operatorApprovals[owner][operator] = approved;
  }
// Lean specification: ensures _operatorApprovals[msg.sender][operator] == approved && operator != address(0);
// Lean specification: assignable _operatorApprovals[msg.sender][operator];
  function setApprovalForAll(address operator, bool approved) internal {
    _setApprovalForAll(msg.sender, operator, approved);
  }
// Lean specification: ensures ids.length == values.length;
// Lean specification: ensures \forall uint t; _balances[t][address(0)] == \old(_balances[t][address(0)]);
// Lean specification: ensures \forall uint t; \forall address a; a != holder && a != to -> _balances[t][a] == \old(_balances[t][a]);
// Lean specification: ensures holder == to -> \forall uint t; _balances[t][holder] == \old(_balances[t][holder]);
// Lean specification: assignable _balances[*][*];
  function _update(address holder, address to, uint[] memory ids, uint[] memory values) internal {
    require(ids.length == values.length);
    /// @custom:key invariant i <= ids.length
    /// @custom:key decreases ids.length - i
    for (uint i = 0; i < ids.length; ++i) {
      uint id = ids[i];
      uint value = values[i];
      if (holder != address(0)) {
        uint fromBalance = _balances[id][holder];
        require(fromBalance >= value);
        unchecked { _balances[id][holder] = fromBalance - value; }
      }
      if (to != address(0)) { _balances[id][to] += value; }
    }
  }
}

// Preparatory literal-call scenario; not a verifier result or historical source.
contract ERC1155EditorLiterals is ERC1155 {
  function approveOperatorForEditor(address operator) external {
    setApprovalForAll(operator, true);
  }
}
