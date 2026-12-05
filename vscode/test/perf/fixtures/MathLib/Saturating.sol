// H4280 reconstructed local DSL fixture; not recovered original Solidity.
// Input: Solidity/Examples/Benchmark/MathLib/Saturating.lean
// Input revision: 89cbbcb4da9f35276177a2866c8ac8ac0d683a19
// Source correspondence and unresolved identity are recorded in the corpus manifest.
pragma solidity 0.8.34;

contract Saturating {
  // DSL specification: ensures a <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - b -> \result == a + b;
  // DSL specification: ensures a > 115792089237316195423570985008687907853269984665640564039457584007913129639935 - b -> \result == 115792089237316195423570985008687907853269984665640564039457584007913129639935;
  function saturatingAdd(uint256 a, uint256 b) public pure returns (uint256) {
    unchecked {
      uint256 c = a + b;
      bool success = c >= a;
      uint256 result = c * (success ? 1 : 0);
      return type(uint256).max ^ ((result ^ type(uint256).max) * (success ? 1 : 0));
    }
  }
  // DSL specification: ensures a >= b -> \result == a - b;
  // DSL specification: ensures a < b -> \result == 0;
  function saturatingSub(uint256 a, uint256 b) public pure returns (uint256) {
    unchecked {
      uint256 c = a - b;
      bool success = c <= a;
      return c * (success ? 1 : 0);
    }
  }

  // Preparatory editor call; forwards to the retained local callable.
  function editorPerfSaturatingAdd(uint256 a, uint256 b) public pure returns (uint256) { return saturatingAdd(a, b); }
}

// Preparatory literal-call scenario; not a verifier result or historical source.
contract SaturatingEditorLiterals is Saturating {
  function saturatingAddOneTwoForEditor() external pure returns (uint256) { return saturatingAdd(1, 2); }
}
