// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/Tokens/HardhatToken.lean
pragma solidity 0.8.34;

// Local Contract definition HardhatToken at source line 30
contract HardhatToken {

  uint totalSupply;
  address owner;
  mapping(address => uint) balances;

// Lean specification: ensures totalSupply == 1000000 && owner == msg.sender && balances[msg.sender] == 1000000;
// Lean specification: ensures \forall address a; a != msg.sender -> balances[a] == 0;
  constructor() {
    totalSupply = 1000000;
    balances[msg.sender] = totalSupply;
    owner = msg.sender;
  }

// Lean specification: ensures \old(balances[msg.sender]) >= amount;
// Lean specification: ensures msg.sender != to -> balances[msg.sender] == \old(balances[msg.sender]) - amount && balances[to] == \old(balances[to]) + amount;
// Lean specification: ensures msg.sender == to -> balances[msg.sender] == \old(balances[msg.sender]);
// Lean specification: ensures \forall address a; a != msg.sender && a != to -> balances[a] == \old(balances[a]);
// Lean specification: assignable balances[msg.sender], balances[to];
  function transfer(address to, uint amount) internal {
    require(balances[msg.sender] >= amount);
    balances[msg.sender] -= amount;
    balances[to] += amount;
  }

// Lean specification: ensures \result == balances[account];
// Lean specification: assignable \nothing;
  function balanceOf(address account) internal returns (uint) {
    return balances[account];
  }
}

// Preparatory editor caller only; original contract and specifications remain above.
contract HardhatTokenEditorCalls is HardhatToken {
  function transferForEditor(address to, uint amount) external {
    transfer(to, amount);
  }
}

// Preparatory literal-call scenario; not a verifier result or historical source.
contract HardhatTokenEditorLiterals is HardhatToken {
  function transferOneForEditor(address recipient) external { transfer(recipient, 1); }
}
