// H4280 reconstructed local DSL fixture; not recovered original Solidity.
// Input: Solidity/Examples/Benchmark/MathLib/Sqrt.lean
// Input revision: 89cbbcb4da9f35276177a2866c8ac8ac0d683a19
// Source correspondence and unresolved identity are recorded in the corpus manifest.
pragma solidity 0.8.34;

contract Sqrt {
  // DSL specification: ensures \result * \result <= y && y / (\result + 1) < \result + 1;
  function sqrt(uint y) public pure returns (uint z) {
    if (y > 3) {
      z = y;
      uint x = y / 2 + 1;
      /// @custom:key invariant 3 < y && 0 < z && 0 < x
      /// @custom:key invariant (z == y || y / (z + 1) < z + 1) && y / (x + 1) < x + 1
      /// @custom:key invariant (z == y && x == y / 2 + 1) || x == (y / z + z) / 2
      /// @custom:key decreases z
      while (x < z) {
        z = x;
        x = (y / x + x) / 2;
      }
    } else if (y != 0) {
      z = 1;
    }
  }

  // Preparatory editor call; forwards to the retained local callable.
  function editorPerfSqrt(uint y) public pure returns (uint) { return sqrt(y); }
}

// Preparatory literal-call scenario; not a verifier result or historical source.
contract SqrtEditorLiterals is Sqrt {
  function sqrtOfSixteenForEditor() external pure returns (uint) { return sqrt(16); }
}
