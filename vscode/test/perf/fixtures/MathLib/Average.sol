// H4280 reconstructed local DSL fixture; not recovered original Solidity.
// Input: Solidity/Examples/Benchmark/MathLib/Average.lean
// Input revision: 89cbbcb4da9f35276177a2866c8ac8ac0d683a19
// Source correspondence and unresolved identity are recorded in the corpus manifest.
pragma solidity 0.8.34;

contract Average {
  // DSL specification: ensures a <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - b -> \result == (a + b) / 2;
  // DSL specification: ensures \result == a / 2 + b / 2 + (a % 2) * (b % 2);
  function average(uint256 a, uint256 b) public pure returns (uint256) {
    return (a & b) + (a ^ b) / 2;
  }

  // Preparatory editor call; forwards to the retained local callable.
  function editorPerfAverage(uint256 a, uint256 b) public pure returns (uint256) { return average(a, b); }
}

// Preparatory literal-call scenario; not a verifier result or historical source.
contract AverageEditorLiterals is Average {
  function averageOfTwoAndFourForEditor() external pure returns (uint256) { return average(2, 4); }
}
