// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/SolcVerify/LoopInvar.lean
pragma solidity 0.8.34;

// Local Contract definition LoopInvar at source line 21
contract LoopInvar {

  function correct() public pure {
    int i = 0;
    int x = 0;
    /// @custom:key invariant i == x
    while (i < 10) {
      i++;
      x++;
    }
    assert(x == i);
  }
  function cannotProveWithoutInvariant() public pure {
    int i = 0;
    int x = 0;
    while (i < 10) {
      i++;
      x++;
    }
    assert(x == i);
  }
  function doesNotHoldOnEntry() public pure {
    int i = 0;
    {
      int x = 1;
      /// @custom:key invariant i == x
      while (i < 10) {
        i++;
        x++;
      }
      assert(x == i);
    }
  }
  function isNotMaintainedByLoop() public pure {
    int i = 0;
    int x = 0;
    /// @custom:key invariant i == x
    while (i < 10) {
      i++;
    }
    assert(x == i);
  }
  function forLoop() public pure {
    int x = 0;
    /// @custom:key invariant i == x
    for (int i = 0; i < 10; i++) {
      x++;
    }
    assert(x <= 10);
  }
  // Preparatory editor call to the existing implementation; not an original-source claim.
  function editorPerfCall() public pure {
    correct();
  }
}
