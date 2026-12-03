// H4280 reconstructed local DSL fixture; not recovered original Solidity.
// Input: Solidity/Examples/Benchmark/MemoryAlgorithms/BubbleSort.lean
// Input revision: 89cbbcb4da9f35276177a2866c8ac8ac0d683a19
// Source correspondence and unresolved identity are recorded in the corpus manifest.
pragma solidity 0.8.34;

contract BubbleSort {
  // DSL specification: requires _arr.length <= 8;
  // DSL specification: ensures \forall uint p; \forall uint q; p < q && q < _arr.length -> _arr[p] <= _arr[q];
  function bubbleSort(uint256[] memory _arr) public pure {
    uint256 n = _arr.length;
    bool noSwaps;
    /// @custom:key invariant i <= n && n == _arr.length
    /// @custom:key invariant \forall uint p; \forall uint q; p < q && q < n && i <= q -> _arr[p] <= _arr[q]
    /// @custom:key decreases i
    for (uint256 i = n; i > 0; i -= 1) {
      noSwaps = true;
      /// @custom:key invariant j + 1 <= i && i <= n && n == _arr.length
      /// @custom:key invariant \forall uint p; p < j -> _arr[p] <= _arr[j]
      /// @custom:key invariant \forall uint p; \forall uint q; p < q && q < n && i <= q -> _arr[p] <= _arr[q]
      /// @custom:key invariant \forall uint p; \forall uint q; noSwaps && p < q && q <= j -> _arr[p] <= _arr[q]
      /// @custom:key decreases i - 1 - j
      for (uint256 j = 0; j < (i - 1); j++) {
        if (_arr[j] > _arr[j + 1]) {
          uint256 lesser = _arr[j + 1];
          uint256 higher = _arr[j];
          _arr[j + 1] = higher;
          _arr[j] = lesser;
          noSwaps = false;
        }
      }
      if (noSwaps) { break; }
    }
  }

  // Preparatory editor call; forwards to the retained local callable.
  function editorPerfSort(uint256[] memory xs) public pure returns (uint256[] memory) { bubbleSort(xs); return xs; }
}
