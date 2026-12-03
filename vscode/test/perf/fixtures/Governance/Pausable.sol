// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/Governance/Pausable.lean
pragma solidity 0.8.34;

// Local Contract definition Pausable at source line 19
contract Pausable {

  bool private stopped;
// Lean specification: ensures !stopped;
  constructor() { stopped = false; }
// Lean specification: ensures \result == stopped;
  function paused() public view returns (bool) { return stopped; }
// Lean specification: ensures !\old(stopped) && stopped;
  function pause() public {
    require(!stopped);
    stopped = true;
  }
// Lean specification: ensures \old(stopped) && !stopped;
  function unpause() public {
    require(stopped);
    stopped = false;
  }

  // Preparatory editor call; forwards to the retained local callable.
  function editorPerfPaused() public view returns (bool) { return paused(); }
}
