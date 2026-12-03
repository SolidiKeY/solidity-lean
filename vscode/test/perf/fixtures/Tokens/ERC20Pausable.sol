// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/Tokens/ERC20Pausable.lean
pragma solidity 0.8.34;

// Local Contract definition ERC20Pausable at source line 30
contract ERC20Pausable {

  bool _paused;
  mapping(address => uint) _balances;

// Lean specification: ensures _paused == false;
  constructor() { _paused = false; }
  modifier whenNotPaused() { _requireNotPaused(); _; }
  modifier whenPaused() { _requirePaused(); _; }
// Lean specification: ensures \result == _paused;
// Lean specification: assignable \nothing;
  function paused() internal returns (bool) { return _paused; }
// Lean specification: ensures _paused == false;
// Lean specification: assignable \nothing;
  function _requireNotPaused() internal { require(!paused()); }
// Lean specification: ensures _paused == true;
// Lean specification: assignable \nothing;
  function _requirePaused() internal { require(paused()); }
// Lean specification: ensures \old(_paused) == false && _paused == true;
// Lean specification: assignable _paused;
  function _pause() internal whenNotPaused { _paused = true; }
// Lean specification: ensures \old(_paused) == true && _paused == false;
// Lean specification: assignable _paused;
  function _unpause() internal whenPaused { _paused = false; }

// Lean specification: ensures _paused == false;
// Lean specification: assignable \nothing;
  function _beforeTokenTransfer(address holder, address to, uint amount) internal {
    require(!paused());
  }

// Lean specification: ensures _paused == false && holder != address(0) && to != address(0) && \old(_balances[holder]) >= amount;
// Lean specification: ensures holder != to -> _balances[holder] == \old(_balances[holder]) - amount;
// Lean specification: ensures holder != to && \old(_balances[to]) <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount -> _balances[to] == \old(_balances[to]) + amount;
// Lean specification: ensures holder != to && \old(_balances[to]) > 115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount -> _balances[to] == \old(_balances[to]) - (115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount) - 1;
// Lean specification: ensures holder == to -> _balances[to] == \old(_balances[to]);
// Lean specification: assignable _balances[holder], _balances[to];
  function _transfer(address holder, address to, uint amount) internal {
    require(holder != address(0));
    require(to != address(0));
    _beforeTokenTransfer(holder, to, amount);
    uint fromBalance = _balances[holder];
    require(fromBalance >= amount);
    unchecked {
      _balances[holder] = fromBalance - amount;
      _balances[to] += amount;
    }
  }

// Lean specification: ensures \result && _paused == false && msg.sender != address(0) && to != address(0) && \old(_balances[msg.sender]) >= amount;
// Lean specification: ensures msg.sender != to -> _balances[msg.sender] == \old(_balances[msg.sender]) - amount;
// Lean specification: ensures msg.sender != to && \old(_balances[to]) <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount -> _balances[to] == \old(_balances[to]) + amount;
// Lean specification: ensures msg.sender != to && \old(_balances[to]) > 115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount -> _balances[to] == \old(_balances[to]) - (115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount) - 1;
// Lean specification: ensures msg.sender == to -> _balances[to] == \old(_balances[to]);
// Lean specification: assignable _balances[msg.sender], _balances[to];
  function transfer(address to, uint amount) internal returns (bool) {
    address owner = msg.sender;
    _transfer(owner, to, amount);
    return true;
  }
}

// Preparatory literal-call scenario; not a verifier result or historical source.
contract ERC20PausableEditorLiterals is ERC20Pausable {
  function transferOneForEditor(address recipient) external returns (bool) {
    return transfer(recipient, 1);
  }
}
