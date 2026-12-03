// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/SolcVerify/OverflowSpec.lean
pragma solidity 0.8.34;

// Local Contract definition Overflow at source line 19
contract Overflow {

// Lean specification: invariant x == y + 1;
  uint8 x = 1;
  uint8 y = 0;
  function inc() public {
    x++;
    y++;
  }
  function set() public {
    x = 0;
    y = 255;
  }
  // Preparatory editor call to the existing implementation; not an original-source claim.
  function editorPerfCall() public {
    inc();
  }
}
