// H4280 reconstructed local DSL fixture; not recovered original Solidity.
// Input: Solidity/Examples/Benchmark/Algorithms/BinarySearch.lean
// Input revision: 89cbbcb4da9f35276177a2866c8ac8ac0d683a19
// Source correspondence and unresolved identity are recorded in the corpus manifest.
pragma solidity 0.8.34;

contract BinarySearch {
  // DSL specification: requires \forall uint i; \forall uint j; i < j && j < xs.length -> xs[i] <= xs[j];
  // DSL specification: ensures \result <= xs.length;
  // DSL specification: ensures \result < xs.length -> xs[\result] == key;
  // DSL specification: ensures \result == xs.length -> (\forall uint j; j < xs.length -> xs[j] != key);
  function search(uint[] memory xs, uint key) public pure returns (uint) {
    uint lo = 0; uint hi = xs.length;
    /// @custom:key invariant lo <= hi && hi <= xs.length
    /// @custom:key invariant \forall uint j; j < lo -> xs[j] < key
    /// @custom:key invariant \forall uint j; hi <= j && j < xs.length -> key < xs[j]
    /// @custom:key decreases hi - lo
    while (lo < hi) {
      uint mid = lo + (hi - lo) / 2;
      if (xs[mid] < key) { lo = mid + 1; }
      else { if (key < xs[mid]) { hi = mid; } else { return mid; } }
    }
    return xs.length;
  }
  // DSL specification: requires \forall uint i; \forall uint j; i < j && j < xs.length -> xs[i] <= xs[j];
  // DSL specification: ensures \result <= xs.length;
  // DSL specification: ensures \forall uint j; j < \result -> xs[j] < key;
  // DSL specification: ensures \forall uint j; \result <= j && j < xs.length -> key <= xs[j];
  function lowerBound(uint[] memory xs, uint key) public pure returns (uint) {
    uint lo = 0; uint hi = xs.length;
    /// @custom:key invariant lo <= hi && hi <= xs.length
    /// @custom:key invariant \forall uint j; j < lo -> xs[j] < key
    /// @custom:key invariant \forall uint j; hi <= j && j < xs.length -> key <= xs[j]
    /// @custom:key decreases hi - lo
    while (lo < hi) {
      uint mid = lo + (hi - lo) / 2;
      if (xs[mid] < key) { lo = mid + 1; } else { hi = mid; }
    }
    return lo;
  }

  // Preparatory forwarding entry point; not part of the historical source.
  function callSearch(uint[] memory xs, uint key) external pure returns (uint) {
    return search(xs, key);
  }
}
