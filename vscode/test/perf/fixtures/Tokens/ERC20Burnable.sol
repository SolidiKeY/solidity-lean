// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/Tokens/ERC20Burnable.lean
pragma solidity 0.8.34;

// Local Contract definition ERC20Burnable at source line 32
contract ERC20Burnable {

  uint _totalSupply;
  mapping(address => uint) _balances;
  mapping(address => mapping(address => uint)) _allowances;
// Lean specification: ensures \old(_allowances[owner][spender]) == 115792089237316195423570985008687907853269984665640564039457584007913129639935 -> _allowances[owner][spender] == 115792089237316195423570985008687907853269984665640564039457584007913129639935;
// Lean specification: ensures \old(_allowances[owner][spender]) != 115792089237316195423570985008687907853269984665640564039457584007913129639935 -> _allowances[owner][spender] == \old(_allowances[owner][spender]) - amount;
// Lean specification: assignable _allowances[owner][spender];
  function _spendAllowance(address owner, address spender, uint amount) internal {
    uint currentAllowance = _allowances[owner][spender];
    if (currentAllowance != 115792089237316195423570985008687907853269984665640564039457584007913129639935) {
      require(currentAllowance >= amount);
      unchecked {
        require(owner != address(0));
        require(spender != address(0));
        _allowances[owner][spender] = currentAllowance - amount;
      }
    }
  }
// Lean specification: ensures account != address(0) && _balances[account] == \old(_balances[account]) - amount;
// Lean specification: ensures \old(_totalSupply) >= amount -> _totalSupply == \old(_totalSupply) - amount;
// Lean specification: ensures \old(_totalSupply) < amount -> _totalSupply == 115792089237316195423570985008687907853269984665640564039457584007913129639935 - (amount - \old(_totalSupply)) + 1;
// Lean specification: assignable _balances[account], _totalSupply;
  function _burn(address account, uint amount) internal {
    require(account != address(0));
    uint accountBalance = _balances[account];
    require(accountBalance >= amount);
    unchecked {
      _balances[account] = accountBalance - amount;
      _totalSupply -= amount;
    }
  }
// Lean specification: ensures msg.sender != address(0) && _balances[msg.sender] == \old(_balances[msg.sender]) - amount;
// Lean specification: ensures \old(_totalSupply) >= amount -> _totalSupply == \old(_totalSupply) - amount;
// Lean specification: ensures \old(_totalSupply) < amount -> _totalSupply == 115792089237316195423570985008687907853269984665640564039457584007913129639935 - (amount - \old(_totalSupply)) + 1;
// Lean specification: assignable _balances[msg.sender], _totalSupply;
  function burn(uint amount) internal { _burn(msg.sender, amount); }
// Lean specification: ensures account != address(0) && _balances[account] == \old(_balances[account]) - amount;
// Lean specification: ensures \old(_totalSupply) >= amount -> _totalSupply == \old(_totalSupply) - amount;
// Lean specification: ensures \old(_totalSupply) < amount -> _totalSupply == 115792089237316195423570985008687907853269984665640564039457584007913129639935 - (amount - \old(_totalSupply)) + 1;
// Lean specification: ensures \old(_allowances[account][msg.sender]) == 115792089237316195423570985008687907853269984665640564039457584007913129639935 -> _allowances[account][msg.sender] == 115792089237316195423570985008687907853269984665640564039457584007913129639935;
// Lean specification: ensures \old(_allowances[account][msg.sender]) != 115792089237316195423570985008687907853269984665640564039457584007913129639935 -> _allowances[account][msg.sender] == \old(_allowances[account][msg.sender]) - amount;
// Lean specification: assignable _balances[account], _totalSupply, _allowances[account][msg.sender];
  function burnFrom(address account, uint amount) internal {
    _spendAllowance(account, msg.sender, amount);
    _burn(account, amount);
  }
}
