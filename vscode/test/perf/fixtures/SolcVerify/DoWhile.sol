// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/SolcVerify/DoWhile.lean
pragma solidity 0.8.34;

// Local Contract definition DoWhile at source line 27
contract DoWhile {

  function f1() public pure {
    uint i = 0;
    uint x = 0;
    /// @custom:key invariant x == i
    do {
      i++;
      x = i;
    } while(i < 10);
    assert(x == 10);
  }
  function f2() public pure {
    uint i = 0;
    uint x = 1;
    /// @custom:key invariant x == i
    do {
      i++;
      x = i;
    } while(i < 10);
  }
  function f3() public pure {
    uint i = 0;
    uint x = 0;
    /// @custom:key invariant x == i
    do {
      x = i;
      i++;
    } while(i < 10);
  }
  function f4() public pure {
    uint i = 0;
    uint x = 0;
    /// @custom:key invariant x == i
    do {
      i++;
      x = 1;
    } while(i < 10);
  }
  // Preparatory editor call to the existing implementation; not an original-source claim.
  function editorPerfCall() public pure {
    f1();
  }
}
