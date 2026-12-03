// H4280 reconstructed local DSL fixture; not recovered original Solidity.
// Input: Solidity/Examples/Benchmark/MemoryAlgorithms/PrefixSums.lean
// Input revision: 89cbbcb4da9f35276177a2866c8ac8ac0d683a19
// Source correspondence and unresolved identity are recorded in the corpus manifest.
pragma solidity 0.8.34;

contract PrefixSums {
  // DSL specification: requires out.length == xs.length + 1;
  // DSL specification: ensures out[0] == 0;
  // DSL specification: ensures \forall uint j; j < xs.length -> out[j + 1] == out[j] + xs[j];
  function prefixSums(uint[] memory xs, uint[] memory out) public pure {
    out[0] = 0;
    uint i = 0;
    /// @custom:key invariant i <= xs.length && out.length == xs.length + 1 && out[0] == 0
    /// @custom:key invariant \forall uint j; j < i -> out[j + 1] == out[j] + xs[j]
    /// @custom:key decreases xs.length - i
    while (i < xs.length) { out[i + 1] = out[i] + xs[i]; i++; }
  }

  // Preparatory editor call; forwards to the retained local callable.
  function editorPerfPrefixSums(uint[] memory xs, uint[] memory out) public pure returns (uint[] memory) { prefixSums(xs, out); return out; }
}
