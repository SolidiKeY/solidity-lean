// H4280 reconstructed local DSL fixture; not recovered original Solidity.
// Input: Solidity/Examples/Benchmark/MemoryAlgorithms/CountOccurrences.lean
// Input revision: 89cbbcb4da9f35276177a2866c8ac8ac0d683a19
// Source correspondence and unresolved identity are recorded in the corpus manifest.
pragma solidity 0.8.34;

contract CountOccurrences {
  function count(uint[] memory xs, uint key) public pure returns (uint) {
    uint c = 0; uint i = 0;
    /// @custom:key invariant i <= xs.length && c <= i
    /// @custom:key decreases xs.length - i
    while (i < xs.length) {
      if (xs[i] == key) { c++; }
      i++;
    }
    return c;
  }

  // Preparatory editor call; forwards to the retained local callable.
  function editorPerfCount(uint[] memory xs, uint key) public pure returns (uint) { return count(xs, key); }
}

// Preparatory literal-call scenario; not a verifier result or historical source.
contract CountOccurrencesEditorLiterals is CountOccurrences {
  function countOnesForEditor(uint[] memory xs) external pure returns (uint) { return count(xs, 1); }
}
