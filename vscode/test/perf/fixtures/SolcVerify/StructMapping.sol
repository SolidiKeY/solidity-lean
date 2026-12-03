// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/SolcVerify/StructMapping.lean
pragma solidity 0.8.34;

// Local Contract definition C at source line 17
contract C {

  struct S {
    uint x;
  }
  mapping (uint => S) smap;
  function f(uint y, uint v) public {
    smap[y] = S(v);
    S memory smem = S(v);
    assert(smap[y].x == smem.x);
  }
  // Preparatory editor call to the existing implementation; not an original-source claim.
  function editorPerfCall(uint y, uint v) public {
    f(y, v);
  }
}
