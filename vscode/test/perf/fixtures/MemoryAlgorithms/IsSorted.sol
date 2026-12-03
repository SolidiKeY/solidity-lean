// H4280 reconstructed local DSL fixture; not recovered original Solidity.
// Input: Solidity/Examples/Benchmark/MemoryAlgorithms/IsSorted.lean
// Input revision: 89cbbcb4da9f35276177a2866c8ac8ac0d683a19
// Source correspondence and unresolved identity are recorded in the corpus manifest.
pragma solidity 0.8.34;

contract IsSorted {
  // DSL specification: ensures \result == true -> (\forall uint j; j + 1 < xs.length -> xs[j] <= xs[j + 1]);
  // DSL specification: ensures (\forall uint j; j + 1 < xs.length -> xs[j] <= xs[j + 1]) -> \result == true;
  function isSorted(uint[] memory xs) public pure returns (bool) {
    uint i = 0;
    /// @custom:key invariant \forall uint j; j < i && j + 1 < xs.length -> xs[j] <= xs[j + 1]
    /// @custom:key decreases xs.length - i
    while (i + 1 < xs.length && xs[i] <= xs[i + 1]) { i++; }
    return i + 1 >= xs.length;
  }

  // Preparatory editor call; forwards to the retained local callable.
  function editorPerfIsSorted(uint[] memory xs) public pure returns (bool) { return isSorted(xs); }
}
