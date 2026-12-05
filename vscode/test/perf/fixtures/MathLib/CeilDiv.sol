// H4280 reconstructed local DSL fixture; not recovered original Solidity.
// Input: Solidity/Examples/Benchmark/MathLib/CeilDiv.lean
// Input revision: 89cbbcb4da9f35276177a2866c8ac8ac0d683a19
// Source correspondence and unresolved identity are recorded in the corpus manifest.
pragma solidity 0.8.34;

contract CeilDiv {
  // DSL specification: ensures a == 0 -> \result == 0;
  // DSL specification: ensures a > 0 && a % b == 0 -> \result == a / b;
  // DSL specification: ensures a > 0 && a % b != 0 -> \result == a / b + 1;
  function ceilDiv(uint256 a, uint256 b) public pure returns (uint256) {
    return a == 0 ? 0 : (a - 1) / b + 1;
  }

  // Preparatory editor call; forwards to the retained local callable.
  function editorPerfCeilDiv(uint256 a, uint256 b) public pure returns (uint256) { return ceilDiv(a, b); }
}

// Preparatory literal-call scenario; not a verifier result or historical source.
contract CeilDivEditorLiterals is CeilDiv {
  function ceilSevenByTwoForEditor() external pure returns (uint256) { return ceilDiv(7, 2); }
}
