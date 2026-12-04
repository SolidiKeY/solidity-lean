// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/TokenExtensions/AllowanceDelta.lean
pragma solidity 0.8.34;

// Local Contract definition AllowanceDelta at source line 18
contract AllowanceDelta {

  mapping(address => mapping(address => uint)) _allowances;
// Lean specification: ensures \result == _allowances[owner][spender];
  function allowance(address owner, address spender) internal returns (uint) { return _allowances[owner][spender]; }
// Lean specification: ensures owner != address(0) && spender != address(0) && _allowances[owner][spender] == amount;
  function _approve(address owner, address spender, uint amount) internal {
    require(owner != address(0));
    require(spender != address(0));
    _allowances[owner][spender] = amount;
  }
// Lean specification: ensures \result && msg.sender != address(0) && spender != address(0);
// Lean specification: ensures _allowances[msg.sender][spender] == \old(_allowances[msg.sender][spender]) + addedValue;
// Lean specification: ensures \forall address o; \forall address s; o != msg.sender || s != spender -> _allowances[o][s] == \old(_allowances[o][s]);
  function increaseAllowance(address spender, uint addedValue) internal returns (bool) {
    address owner = msg.sender;
    uint current = allowance(owner, spender);
    _approve(owner, spender, current + addedValue);
    return true;
  }
// Lean specification: requires _allowances[msg.sender][spender] >= subtractedValue;
// Lean specification: ensures \result && msg.sender != address(0) && spender != address(0);
// Lean specification: ensures _allowances[msg.sender][spender] == \old(_allowances[msg.sender][spender]) - subtractedValue;
// Lean specification: ensures \forall address o; \forall address s; o != msg.sender || s != spender -> _allowances[o][s] == \old(_allowances[o][s]);
  function decreaseAllowance(address spender, uint subtractedValue) internal returns (bool) {
    address owner = msg.sender;
    uint currentAllowance = allowance(owner, spender);
    require(currentAllowance >= subtractedValue);
    unchecked { _approve(owner, spender, currentAllowance - subtractedValue); }
    return true;
  }
}

// Preparatory literal-call scenario; not a verifier result or historical source.
contract AllowanceDeltaEditorLiterals is AllowanceDelta {
  function increaseOneForEditor(address spender) external returns (bool) {
    return increaseAllowance(spender, 1);
  }
}
