// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/TokenExtensions/Burnable.lean
pragma solidity 0.8.34;

// Local Contract definition ERC20Burnable at source line 21
contract ERC20Burnable {

  uint _totalSupply;
  mapping(address => uint) _balances;
  mapping(address => mapping(address => uint)) _allowances;
  function _update(address from_, address to, uint value) internal {
    if (from_ == address(0)) { _totalSupply += value; } else {
      uint fromBalance = _balances[from_];
      if (fromBalance < value) { revert(); }
      unchecked { _balances[from_] = fromBalance - value; }
    }
    if (to == address(0)) { unchecked { _totalSupply -= value; } }
    else { unchecked { _balances[to] += value; } }
  }
// Lean specification: ensures owner != address(0) && spender != address(0) && _allowances[owner][spender] == value;
  function _approve(address owner, address spender, uint value) internal {
    if (owner == address(0)) { revert(); }
    if (spender == address(0)) { revert(); }
    _allowances[owner][spender] = value;
  }
// Lean specification: ensures \old(_allowances[owner][spender]) == 115792089237316195423570985008687907853269984665640564039457584007913129639935 -> _allowances[owner][spender] == 115792089237316195423570985008687907853269984665640564039457584007913129639935;
// Lean specification: ensures \old(_allowances[owner][spender]) != 115792089237316195423570985008687907853269984665640564039457584007913129639935 -> _allowances[owner][spender] == \old(_allowances[owner][spender]) - value;
  function _spendAllowance(address owner, address spender, uint value) internal {
    uint currentAllowance = _allowances[owner][spender];
    if (currentAllowance != 115792089237316195423570985008687907853269984665640564039457584007913129639935) {
      if (currentAllowance < value) { revert(); }
      unchecked { _approve(owner, spender, currentAllowance - value); }
    }
  }
// Lean specification: ensures account != address(0) && \old(_balances[account]) >= value;
// Lean specification: ensures _balances[account] == \old(_balances[account]) - value && (\old(_totalSupply) >= value -> _totalSupply == \old(_totalSupply) - value);
// Lean specification: ensures \old(_totalSupply) < value -> _totalSupply == 115792089237316195423570985008687907853269984665640564039457584007913129639935 - (value - \old(_totalSupply)) + 1;
// Lean specification: ensures \forall address a; a != account -> _balances[a] == \old(_balances[a]);
  function _burn(address account, uint value) internal {
    if (account == address(0)) { revert(); }
    _update(account, address(0), value);
  }
// Lean specification: ensures msg.sender != address(0) && \old(_balances[msg.sender]) >= value;
// Lean specification: ensures _balances[msg.sender] == \old(_balances[msg.sender]) - value && (\old(_totalSupply) >= value -> _totalSupply == \old(_totalSupply) - value);
// Lean specification: ensures \old(_totalSupply) < value -> _totalSupply == 115792089237316195423570985008687907853269984665640564039457584007913129639935 - (value - \old(_totalSupply)) + 1;
// Lean specification: ensures \forall address a; a != msg.sender -> _balances[a] == \old(_balances[a]);
  function burn(uint value) internal {
    _burn(msg.sender, value);
  }
// Lean specification: ensures account != address(0) && \old(_balances[account]) >= value;
// Lean specification: ensures _balances[account] == \old(_balances[account]) - value && (\old(_totalSupply) >= value -> _totalSupply == \old(_totalSupply) - value);
// Lean specification: ensures \old(_totalSupply) < value -> _totalSupply == 115792089237316195423570985008687907853269984665640564039457584007913129639935 - (value - \old(_totalSupply)) + 1;
// Lean specification: ensures \forall address a; a != account -> _balances[a] == \old(_balances[a]);
// Lean specification: ensures \old(_allowances[account][msg.sender]) == 115792089237316195423570985008687907853269984665640564039457584007913129639935 -> _allowances[account][msg.sender] == 115792089237316195423570985008687907853269984665640564039457584007913129639935;
// Lean specification: ensures \old(_allowances[account][msg.sender]) != 115792089237316195423570985008687907853269984665640564039457584007913129639935 -> _allowances[account][msg.sender] == \old(_allowances[account][msg.sender]) - value;
  function burnFrom(address account, uint value) internal {
    _spendAllowance(account, msg.sender, value);
    _burn(account, value);
  }
}
