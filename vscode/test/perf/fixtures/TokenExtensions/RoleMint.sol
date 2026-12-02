// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/TokenExtensions/RoleMint.lean
pragma solidity 0.8.34;

// Local Contract definition RoleMint at source line 22
contract RoleMint {

  uint _minterRole;
  mapping(uint => mapping(address => bool)) _members;
  mapping(uint => uint) _admin;
  uint _totalSupply;
  mapping(address => uint) _balances;
// Lean specification: ensures \result == _members[role][account];
  function hasRole(uint role, address account) internal returns (bool) { return _members[role][account]; }
// Lean specification: ensures \result == _admin[role];
  function getRoleAdmin(uint role) internal returns (uint) { return _admin[role]; }
// Lean specification: ensures _members[role][account];
  function _grantRole(uint role, address account) internal {
    bool has = hasRole(role, account);
    if (!has) { _members[role][account] = true; }
  }
// Lean specification: ensures _members[_admin[role]][msg.sender] && _members[role][account];
  function grantRole(uint role, address account) internal {
    uint adminRole = getRoleAdmin(role);
    bool ok = hasRole(adminRole, msg.sender);
    require(ok);
    _grantRole(role, account);
  }
// Lean specification: ensures account != address(0) && _totalSupply == \old(_totalSupply) + amount;
// Lean specification: ensures \old(_balances[account]) <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount -> _balances[account] == \old(_balances[account]) + amount;
// Lean specification: ensures \old(_balances[account]) > 115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount -> _balances[account] == \old(_balances[account]) - (115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount) - 1;
// Lean specification: ensures \forall address a; a != account -> _balances[a] == \old(_balances[a]);
  function _mint(address account, uint amount) internal {
    require(account != address(0));
    _totalSupply += amount;
    unchecked { _balances[account] += amount; }
  }
// Lean specification: ensures \old(_members[_minterRole][msg.sender]);
// Lean specification: ensures to != address(0) && _totalSupply == \old(_totalSupply) + amount;
// Lean specification: ensures \old(_balances[to]) <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount -> _balances[to] == \old(_balances[to]) + amount;
// Lean specification: ensures \old(_balances[to]) > 115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount -> _balances[to] == \old(_balances[to]) - (115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount) - 1;
// Lean specification: ensures \forall address a; a != to -> _balances[a] == \old(_balances[a]);
  function mint(address to, uint amount) internal {
    bool ok = hasRole(_minterRole, msg.sender);
    require(ok);
    _mint(to, amount);
  }
}
