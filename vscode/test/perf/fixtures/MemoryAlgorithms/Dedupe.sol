// H4280 reconstructed local DSL fixture; not recovered original Solidity.
// Input: Solidity/Examples/Benchmark/MemoryAlgorithms/Dedupe.lean
// Input revision: 89cbbcb4da9f35276177a2866c8ac8ac0d683a19
// Source correspondence and unresolved identity are recorded in the corpus manifest.
pragma solidity 0.8.34;

contract Dedupe {
  // DSL specification: requires out.length == xs.length;
  // DSL specification: requires \forall uint p; \forall uint q; p < q && q < xs.length -> xs[p] <= xs[q];
  // DSL specification: ensures \result <= xs.length;
  // DSL specification: ensures \forall uint p; \forall uint q; p < q && q < \result -> out[p] < out[q];
  // DSL specification: ensures \forall uint p; p < xs.length -> (\exists uint q; q < \result && out[q] == xs[p]);
  // DSL specification: ensures \forall uint q; q < \result -> (\exists uint p; p < xs.length && xs[p] == out[q]);
  function dedupe(uint[] memory xs, uint[] memory out) public pure returns (uint) {
    uint m = 0; uint i = 0;
    /// @custom:key invariant i <= xs.length && m <= i && out.length == xs.length
    /// @custom:key invariant \forall uint p; \forall uint q; p < q && q < m -> out[p] < out[q]
    /// @custom:key invariant m == 0 || i == 0 || out[m - 1] == xs[i - 1]
    /// @custom:key invariant \forall uint p; \forall uint q; p < q && q < xs.length && i <= p + 1 -> xs[p] <= xs[q]
    /// @custom:key decreases xs.length - i
    while (i < xs.length) {
      if (i == 0 || xs[i] != xs[i - 1]) { out[m] = xs[i]; m++; }
      i++;
    }
    return m;
  }

  // Preparatory editor call; forwards to the retained local callable.
  function editorPerfDedupe(uint[] memory xs, uint[] memory out) public pure returns (uint) { return dedupe(xs, out); }
}
