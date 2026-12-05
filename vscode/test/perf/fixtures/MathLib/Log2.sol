// H4280 reconstructed local DSL fixture; not recovered original Solidity.
// Input: Solidity/Examples/Benchmark/MathLib/Log2.lean
// Input revision: 89cbbcb4da9f35276177a2866c8ac8ac0d683a19
// Source correspondence and unresolved identity are recorded in the corpus manifest.
pragma solidity 0.8.34;

contract Log2 {
  // DSL specification: ensures value == 0 -> \result == 0;
  // DSL specification: ensures \result < 256;
  function log2(uint256 value) public pure returns (uint256) {
    uint256 result = 0;
    unchecked {
      if (value >> 128 > 0) { value >>= 128; result += 128; }
      if (value >> 64 > 0) { value >>= 64; result += 64; }
      if (value >> 32 > 0) { value >>= 32; result += 32; }
      if (value >> 16 > 0) { value >>= 16; result += 16; }
      if (value >> 8 > 0) { value >>= 8; result += 8; }
      if (value >> 4 > 0) { value >>= 4; result += 4; }
      if (value >> 2 > 0) { value >>= 2; result += 2; }
      if (value >> 1 > 0) { result += 1; }
    }
    return result;
  }

  // Preparatory editor call; forwards to the retained local callable.
  function editorPerfLog2(uint256 value) public pure returns (uint256) { return log2(value); }
}

// Preparatory literal-call scenario; not a verifier result or historical source.
contract Log2EditorLiterals is Log2 {
  function log2OfEightForEditor() external pure returns (uint256) { return log2(8); }
}
