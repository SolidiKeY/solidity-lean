// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/Tokens/ERC20.lean
pragma solidity 0.8.34;

// Local Contract definition ERC20 at source line 40
contract ERC20 {

  uint totalSupply;
  mapping(address => uint) balanceOf;
  mapping(address => mapping(address => uint)) allowance;

// Lean specification: requires balanceOf[msg.sender] >= amount;
// Lean specification: ensures \result && totalSupply == \old(totalSupply);
// Lean specification: ensures msg.sender != recipient -> balanceOf[msg.sender] == \old(balanceOf[msg.sender]) - amount && balanceOf[recipient] == \old(balanceOf[recipient]) + amount;
// Lean specification: ensures msg.sender == recipient -> balanceOf[msg.sender] == \old(balanceOf[msg.sender]);
// Lean specification: ensures \forall address a; a != msg.sender && a != recipient -> balanceOf[a] == \old(balanceOf[a]);
// Lean specification: assignable balanceOf[msg.sender], balanceOf[recipient];
  function transfer(address recipient, uint amount) internal returns (bool) {
    balanceOf[msg.sender] -= amount;
    balanceOf[recipient] += amount;
    return true;
  }

// Lean specification: ensures \result && allowance[msg.sender][spender] == amount;
// Lean specification: ensures totalSupply == \old(totalSupply);
// Lean specification: ensures \forall address a; balanceOf[a] == \old(balanceOf[a]);
// Lean specification: assignable allowance[msg.sender][spender];
  function approve(address spender, uint amount) internal returns (bool) {
    allowance[msg.sender][spender] = amount;
    return true;
  }

// Lean specification: requires balanceOf[sender] >= amount && allowance[sender][msg.sender] >= amount;
// Lean specification: ensures \result && totalSupply == \old(totalSupply);
// Lean specification: ensures allowance[sender][msg.sender] == \old(allowance[sender][msg.sender]) - amount;
// Lean specification: ensures sender != recipient -> balanceOf[sender] == \old(balanceOf[sender]) - amount && balanceOf[recipient] == \old(balanceOf[recipient]) + amount;
// Lean specification: ensures sender == recipient -> balanceOf[sender] == \old(balanceOf[sender]);
// Lean specification: ensures \forall address a; a != sender && a != recipient -> balanceOf[a] == \old(balanceOf[a]);
// Lean specification: assignable allowance[sender][msg.sender], balanceOf[sender], balanceOf[recipient];
  function transferFrom(address sender, address recipient, uint amount) internal returns (bool) {
    allowance[sender][msg.sender] -= amount;
    balanceOf[sender] -= amount;
    balanceOf[recipient] += amount;
    return true;
  }

// Lean specification: ensures balanceOf[to] == \old(balanceOf[to]) + amount && totalSupply == \old(totalSupply) + amount;
// Lean specification: ensures \forall address a; a != to -> balanceOf[a] == \old(balanceOf[a]);
// Lean specification: assignable balanceOf[to], totalSupply;
  function _mint(address to, uint amount) internal {
    balanceOf[to] += amount;
    totalSupply += amount;
  }
// Lean specification: requires balanceOf[holder] >= amount && totalSupply >= amount;
// Lean specification: ensures balanceOf[holder] == \old(balanceOf[holder]) - amount && totalSupply == \old(totalSupply) - amount;
// Lean specification: ensures \forall address a; a != holder -> balanceOf[a] == \old(balanceOf[a]);
// Lean specification: assignable balanceOf[holder], totalSupply;
  function _burn(address holder, uint amount) internal {
    balanceOf[holder] -= amount;
    totalSupply -= amount;
  }
// Lean specification: ensures balanceOf[to] == \old(balanceOf[to]) + amount && totalSupply == \old(totalSupply) + amount;
// Lean specification: ensures \forall address a; a != to -> balanceOf[a] == \old(balanceOf[a]);
// Lean specification: assignable balanceOf[to], totalSupply;
  function mint(address to, uint amount) internal { _mint(to, amount); }
// Lean specification: requires balanceOf[holder] >= amount && totalSupply >= amount;
// Lean specification: ensures balanceOf[holder] == \old(balanceOf[holder]) - amount && totalSupply == \old(totalSupply) - amount;
// Lean specification: ensures \forall address a; a != holder -> balanceOf[a] == \old(balanceOf[a]);
// Lean specification: assignable balanceOf[holder], totalSupply;
  function burn(address holder, uint amount) internal { _burn(holder, amount); }
}
