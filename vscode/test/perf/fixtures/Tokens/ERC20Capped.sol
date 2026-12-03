// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/Tokens/ERC20Capped.lean
pragma solidity 0.8.34;

// Local Contract definition ERC20Capped at source line 30
contract ERC20Capped {

  uint immutable _cap;
  uint _totalSupply;
  mapping(address => uint) _balances;
// Lean specification: ensures _cap == cap_ && _cap > 0 && _totalSupply == 0;
// Lean specification: ensures \forall address a; _balances[a] == 0;
  constructor(uint cap_) { require(cap_ > 0); _cap = cap_; }
// Lean specification: ensures \result == _cap;
// Lean specification: assignable \nothing;
  function cap() internal returns (uint) { return _cap; }
// Lean specification: ensures account != address(0) && _totalSupply == \old(_totalSupply) + amount && _totalSupply <= _cap;
// Lean specification: ensures \old(_balances[account]) <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount -> _balances[account] == \old(_balances[account]) + amount;
// Lean specification: ensures \old(_balances[account]) > 115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount -> _balances[account] == \old(_balances[account]) - (115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount) - 1;
// Lean specification: assignable _totalSupply, _balances[account];
  function _mint(address account, uint amount) internal {
    require(_totalSupply + amount <= cap());
    require(account != address(0));
    _totalSupply += amount;
    unchecked { _balances[account] += amount; }
  }
}

// Preparatory literal-call scenario; not a verifier result or historical source.
contract ERC20CappedEditorLiterals is ERC20Capped {
  constructor(uint cap_) ERC20Capped(cap_) {}
  function mintOneForEditor(address account) external { _mint(account, 1); }
}
