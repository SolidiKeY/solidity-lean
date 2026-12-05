// H4280 reconstructed local DSL fixture; not recovered original Solidity.
// Input: Solidity/Examples/Benchmark/MathLib/SignedAbs.lean
// Input revision: 89cbbcb4da9f35276177a2866c8ac8ac0d683a19
// Source correspondence and unresolved identity are recorded in the corpus manifest.
pragma solidity 0.8.34;

contract SignedAbs {
  function abs(int256 n) public pure returns (uint256) {
    unchecked {
      return uint256(n >= 0 ? n : -n);
    }
  }
  // DSL specification: ensures \result == -n;
  function neg(int256 n) public pure returns (int256) {
    return -n;
  }

  // Preparatory editor call; forwards to the retained local callable.
  function editorPerfAbs(int256 n) public pure returns (uint256) { return abs(n); }
}

// Preparatory literal-call scenario; not a verifier result or historical source.
contract SignedAbsEditorLiterals is SignedAbs {
  function absOfMinusOneForEditor() external pure returns (uint256) { return abs(-1); }
}
