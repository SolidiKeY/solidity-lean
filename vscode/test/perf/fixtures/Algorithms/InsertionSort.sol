// H4280 reconstructed local DSL fixture; not recovered original Solidity.
// Input: Solidity/Examples/Benchmark/Algorithms/InsertionSort.lean
// Input revision: 89cbbcb4da9f35276177a2866c8ac8ac0d683a19
// Source correspondence and unresolved identity are recorded in the corpus manifest.
pragma solidity 0.8.34;

contract InsertionSort {
  // DSL specification: requires xs.length <= 8;
  // DSL specification: ensures \forall uint i; \forall uint j; i < j && j < xs.length -> xs[i] <= xs[j];
  function sort(uint[] memory xs) public pure {
    uint i = 1;
    /// @custom:key invariant 1 <= i && i <= xs.length + 1
    /// @custom:key invariant \forall uint p; \forall uint q; p < q && q < i -> xs[p] <= xs[q]
    /// @custom:key decreases xs.length + 1 - i
    while (i < xs.length) {
      uint key = xs[i]; uint j = i;
      /// @custom:key invariant j <= i
      /// @custom:key invariant \forall uint p; \forall uint q; p < q && q <= i && p != j && q != j -> xs[p] <= xs[q]
      /// @custom:key invariant \forall uint q; j < q && q <= i -> key < xs[q]
      /// @custom:key decreases j
      while (j > 0 && xs[j - 1] > key) { xs[j] = xs[j - 1]; j -= 1; }
      xs[j] = key; i++;
    }
  }

  // Preparatory forwarding entry point; not part of the historical source.
  function callSort(uint[] memory xs) external pure {
    sort(xs);
  }
}
