// H4280 reconstructed local DSL fixture; not recovered original Solidity.
// Input: Solidity/Examples/Benchmark/MathLib/MinMax.lean
// Input revision: 89cbbcb4da9f35276177a2866c8ac8ac0d683a19
// Source correspondence and unresolved identity are recorded in the corpus manifest.
pragma solidity 0.8.34;

contract MinMax {
  // DSL specification: ensures \result >= a && \result >= b;
  // DSL specification: ensures \result == a || \result == b;
  function max(uint256 a, uint256 b) public pure returns (uint256) {
    return a > b ? a : b;
  }
  // DSL specification: ensures \result <= a && \result <= b;
  // DSL specification: ensures \result == a || \result == b;
  function min(uint256 a, uint256 b) public pure returns (uint256) {
    return a < b ? a : b;
  }
  // DSL specification: ensures minValue <= maxValue -> minValue <= z && z <= maxValue;
  // DSL specification: ensures minValue <= x && x <= maxValue -> z == x;
  // DSL specification: ensures x < minValue && minValue <= maxValue -> z == minValue;
  // DSL specification: ensures maxValue < x -> z == maxValue;
  function clamp(uint256 x, uint256 minValue, uint256 maxValue) public pure returns (uint256 z) {
    z = x < minValue ? minValue : x;
    z = maxValue < z ? maxValue : z;
  }

  // Preparatory editor call; forwards to the retained local callable.
  function editorPerfClamp(uint256 x, uint256 minValue, uint256 maxValue) public pure returns (uint256) { return clamp(x, minValue, maxValue); }
}

// Preparatory literal-call scenario; not a verifier result or historical source.
contract MinMaxEditorLiterals is MinMax {
  function clampFiveToOneThreeForEditor() external pure returns (uint256) { return clamp(5, 1, 3); }
}
