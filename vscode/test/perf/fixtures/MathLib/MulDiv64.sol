// H4280 reconstructed local DSL fixture; not recovered original Solidity.
// Input: Solidity/Examples/Benchmark/MathLib/MulDiv64.lean
// Input revision: 89cbbcb4da9f35276177a2866c8ac8ac0d683a19
// Source correspondence and unresolved identity are recorded in the corpus manifest.
pragma solidity 0.8.34;

contract MulDiv64 {
  // DSL specification: ensures \result == x * y / denominator;
  function mulDiv(uint64 x, uint64 y, uint64 denominator) public pure returns (uint64) {
    uint256 r = uint256(x) * uint256(y) / uint256(denominator);
    require(r <= type(uint64).max);
    return uint64(r);
  }

  // Preparatory editor call; forwards to the retained local callable.
  function editorPerfMulDiv(uint64 x, uint64 y, uint64 denominator) public pure returns (uint64) { return mulDiv(x, y, denominator); }
}

// Preparatory literal-call scenario; not a verifier result or historical source.
contract MulDiv64EditorLiterals is MulDiv64 {
  function mulDivSixSevenByThreeForEditor() external pure returns (uint64) { return mulDiv(6, 7, 3); }
}
