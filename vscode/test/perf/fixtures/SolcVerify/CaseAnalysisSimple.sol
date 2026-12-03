// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/SolcVerify/CaseAnalysisSimple.lean
pragma solidity 0.8.34;

// Local Contract definition CaseAnalysisSimple at source line 18
contract CaseAnalysisSimple {

  int x;
  int y;
// Lean specification: ensures \old(x) > 0 -> y == 1;
// Lean specification: ensures \old(x) < 0 -> y == -1;
  function correct() public {
    if (x > 0) { y = 1; }
    else if (x < 0) { y = -1; }
  }
// Lean specification: ensures \old(x) > 0 -> y == 1;
// Lean specification: ensures \old(x) < 0 -> y == -1;
  function wrongdefault() public {
    if (x > 0) { y = 1; }
    y = -1;
  }
  // Preparatory editor call to the existing implementation; not an original-source claim.
  function editorPerfCall() public {
    correct();
  }
}
