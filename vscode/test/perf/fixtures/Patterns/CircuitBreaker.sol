// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/Patterns/CircuitBreaker.lean
pragma solidity 0.8.34;

// Local Contract definition CircuitBreaker at source line 23
contract CircuitBreaker {

  bool private stopped = false;
  address private owner;
// Lean specification: ensures owner == msg.sender && !stopped;
  constructor() { owner = msg.sender; }
  modifier isAdmin() {
    require(msg.sender == owner);
    _;
  }
// Lean specification: ensures msg.sender == owner && owner == \old(owner) && (stopped <-> !\old(stopped));
  function toggleContractActive() isAdmin public {
    stopped = !stopped;
  }
  modifier stopInEmergency { if (!stopped) { _; } }
  modifier onlyInEmergency { if (stopped) { _; } }
// Lean specification: ensures (stopped <-> \old(stopped)) && owner == \old(owner);
  function deposit() stopInEmergency public {
  }
// Lean specification: ensures (stopped <-> \old(stopped)) && owner == \old(owner);
  function withdraw() onlyInEmergency public {
  }

  // Preparatory editor call; forwards to the retained local callable.
  function editorPerfToggle() public { toggleContractActive(); }
}
