// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/TokenExtensions/CappedSupply.lean
pragma solidity 0.8.34;

// Local Contract definition ERC20Capped at source line 21
contract ERC20Capped {

  uint immutable _cap;
  uint _totalSupply;
  mapping(address => uint) _balances;
// Lean specification: ensures _cap == cap_ && _cap > 0;
  constructor(uint cap_) {
    if (cap_ == 0) { revert(); }
    _cap = cap_;
  }
// Lean specification: ensures \result == _cap;
  function cap() internal returns (uint) { return _cap; }
// Lean specification: ensures from_ == address(0) -> _totalSupply <= _cap;
// Lean specification: ensures from_ == address(0) && to != address(0) -> _totalSupply == \old(_totalSupply) + value;
  function _update(address from_, address to, uint value) internal {
    if (from_ == address(0)) { _totalSupply += value; } else {
      uint fromBalance = _balances[from_];
      if (fromBalance < value) { revert(); }
      unchecked { _balances[from_] = fromBalance - value; }
    }
    if (to == address(0)) { unchecked { _totalSupply -= value; } }
    else { unchecked { _balances[to] += value; } }
    if (from_ == address(0)) {
      uint maxSupply = cap();
      uint supply = _totalSupply;
      if (supply > maxSupply) { revert(); }
    }
  }
// Lean specification: ensures account != address(0) && _totalSupply == \old(_totalSupply) + value && _totalSupply <= _cap;
// Lean specification: ensures \old(_balances[account]) <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - value -> _balances[account] == \old(_balances[account]) + value;
// Lean specification: ensures \old(_balances[account]) > 115792089237316195423570985008687907853269984665640564039457584007913129639935 - value -> _balances[account] == \old(_balances[account]) - (115792089237316195423570985008687907853269984665640564039457584007913129639935 - value) - 1;
// Lean specification: ensures \forall address a; a != account -> _balances[a] == \old(_balances[a]);
  function _mint(address account, uint value) internal {
    if (account == address(0)) { revert(); }
    _update(address(0), account, value);
  }
}

// Preparatory literal-call scenario; not a verifier result or historical source.
contract ERC20CappedEditorLiterals is ERC20Capped {
  constructor(uint cap_) ERC20Capped(cap_) {}
  function mintOneForEditor(address account) external { _mint(account, 1); }
}
