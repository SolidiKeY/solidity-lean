// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/Tokens/SolmateERC20.lean
pragma solidity 0.8.34;

// Local Contract definition SolmateERC20 at source line 25
contract SolmateERC20 {

  uint totalSupply;
  mapping(address => uint) balanceOf;
  mapping(address => mapping(address => uint)) allowance;

// Lean specification: ensures \result && allowance[msg.sender][spender] == amount;
// Lean specification: ensures totalSupply == \old(totalSupply);
// Lean specification: ensures \forall address a; balanceOf[a] == \old(balanceOf[a]);
// Lean specification: assignable allowance[msg.sender][spender];
  function approve(address spender, uint amount) internal returns (bool) {
    allowance[msg.sender][spender] = amount;
    return true;
  }

// Lean specification: ensures \result && totalSupply == \old(totalSupply) && \old(balanceOf[msg.sender]) >= amount;
// Lean specification: ensures msg.sender != to -> balanceOf[msg.sender] == \old(balanceOf[msg.sender]) - amount;
// Lean specification: ensures msg.sender != to && \old(balanceOf[to]) <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount -> balanceOf[to] == \old(balanceOf[to]) + amount;
// Lean specification: ensures msg.sender != to && \old(balanceOf[to]) > 115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount -> balanceOf[to] == \old(balanceOf[to]) - (115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount) - 1;
// Lean specification: ensures msg.sender == to -> balanceOf[to] == \old(balanceOf[to]);
// Lean specification: ensures \forall address a; a != msg.sender && a != to -> balanceOf[a] == \old(balanceOf[a]);
// Lean specification: assignable balanceOf[msg.sender], balanceOf[to];
  function transfer(address to, uint amount) internal returns (bool) {
    balanceOf[msg.sender] -= amount;
    unchecked { balanceOf[to] += amount; }
    return true;
  }

// Lean specification: ensures \result && totalSupply == \old(totalSupply) && \old(balanceOf[holder]) >= amount;
// Lean specification: ensures \old(allowance[holder][msg.sender]) == 115792089237316195423570985008687907853269984665640564039457584007913129639935 -> allowance[holder][msg.sender] == 115792089237316195423570985008687907853269984665640564039457584007913129639935;
// Lean specification: ensures \old(allowance[holder][msg.sender]) != 115792089237316195423570985008687907853269984665640564039457584007913129639935 -> \old(allowance[holder][msg.sender]) >= amount && allowance[holder][msg.sender] == \old(allowance[holder][msg.sender]) - amount;
// Lean specification: ensures holder != to -> balanceOf[holder] == \old(balanceOf[holder]) - amount;
// Lean specification: ensures holder != to && \old(balanceOf[to]) <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount -> balanceOf[to] == \old(balanceOf[to]) + amount;
// Lean specification: ensures holder != to && \old(balanceOf[to]) > 115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount -> balanceOf[to] == \old(balanceOf[to]) - (115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount) - 1;
// Lean specification: ensures holder == to -> balanceOf[to] == \old(balanceOf[to]);
// Lean specification: ensures \forall address a; a != holder && a != to -> balanceOf[a] == \old(balanceOf[a]);
// Lean specification: assignable allowance[holder][msg.sender], balanceOf[holder], balanceOf[to];
  function transferFrom(address holder, address to, uint amount) internal returns (bool) {
    uint allowed = allowance[holder][msg.sender];
    if (allowed != 115792089237316195423570985008687907853269984665640564039457584007913129639935) { allowance[holder][msg.sender] = allowed - amount; }
    balanceOf[holder] -= amount;
    unchecked { balanceOf[to] += amount; }
    return true;
  }

// Lean specification: ensures totalSupply == \old(totalSupply) + amount;
// Lean specification: ensures \old(balanceOf[to]) <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount -> balanceOf[to] == \old(balanceOf[to]) + amount;
// Lean specification: ensures \old(balanceOf[to]) > 115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount -> balanceOf[to] == \old(balanceOf[to]) - (115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount) - 1;
// Lean specification: ensures \forall address a; a != to -> balanceOf[a] == \old(balanceOf[a]);
// Lean specification: assignable totalSupply, balanceOf[to];
  function _mint(address to, uint amount) internal {
    totalSupply += amount;
    unchecked { balanceOf[to] += amount; }
  }

// Lean specification: ensures \old(balanceOf[holder]) >= amount && balanceOf[holder] == \old(balanceOf[holder]) - amount;
// Lean specification: ensures \old(totalSupply) >= amount -> totalSupply == \old(totalSupply) - amount;
// Lean specification: ensures \old(totalSupply) < amount -> totalSupply == 115792089237316195423570985008687907853269984665640564039457584007913129639935 - (amount - \old(totalSupply)) + 1;
// Lean specification: ensures \forall address a; a != holder -> balanceOf[a] == \old(balanceOf[a]);
// Lean specification: assignable balanceOf[holder], totalSupply;
  function _burn(address holder, uint amount) internal {
    balanceOf[holder] -= amount;
    unchecked { totalSupply -= amount; }
  }
}

// Preparatory editor caller only; original contract and specifications remain above.
contract SolmateERC20EditorCalls is SolmateERC20 {
  function transferForEditor(address to, uint amount) external returns (bool) {
    return transfer(to, amount);
  }
}
