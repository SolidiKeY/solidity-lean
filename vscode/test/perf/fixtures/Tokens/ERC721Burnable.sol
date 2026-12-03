// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/Tokens/ERC721Burnable.lean
pragma solidity 0.8.34;

// Local Contract definition ERC721Burnable at source line 30
contract ERC721Burnable {

  mapping(uint => address) _owners;
  mapping(address => uint) _balances;
  mapping(uint => address) _tokenApprovals;
  mapping(address => mapping(address => bool)) _operatorApprovals;
// Lean specification: ensures \old(_owners[id]) != address(0);
// Lean specification: ensures \old(_owners[id]) == msg.sender || \old(_operatorApprovals[_owners[id]][msg.sender]) || \old(_tokenApprovals[id]) == msg.sender;
// Lean specification: ensures _owners[id] == address(0) && _tokenApprovals[id] == address(0);
// Lean specification: ensures \old(_balances[_owners[id]]) >= 1 -> _balances[\old(_owners[id])] == \old(_balances[_owners[id]]) - 1;
// Lean specification: ensures \old(_balances[_owners[id]]) == 0 -> _balances[\old(_owners[id])] == 115792089237316195423570985008687907853269984665640564039457584007913129639935;
// Lean specification: assignable _tokenApprovals[id], _balances[_owners[id]], _owners[id];
  function burn(uint id) internal {
    address owner = _owners[id];
    require(owner != address(0));
    require(msg.sender == owner || _operatorApprovals[owner][msg.sender] || _tokenApprovals[id] == msg.sender);
    delete _tokenApprovals[id];
    unchecked { _balances[owner] -= 1; }
    delete _owners[id];
  }
}

// Preparatory editor caller only; original contract and specifications remain above.
contract ERC721BurnableEditorCalls is ERC721Burnable {
  function burnForEditor(uint id) external {
    burn(id);
  }
}

// Preparatory literal-call scenario; not a verifier result or historical source.
contract ERC721BurnableEditorLiterals is ERC721Burnable {
  function burnTokenOneForEditor() external { burn(1); }
}
