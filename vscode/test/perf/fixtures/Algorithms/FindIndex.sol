// H4280 reconstructed local DSL fixture; not recovered original Solidity.
// Input: Solidity/Examples/Benchmark/Algorithms/FindIndex.lean
// Input revision: 89cbbcb4da9f35276177a2866c8ac8ac0d683a19
// Source correspondence and unresolved identity are recorded in the corpus manifest.
pragma solidity 0.8.34;

contract FindIndex {
  // DSL specification: ensures \result <= xs.length;
  // DSL specification: ensures \result < xs.length -> xs[\result] < 0;
  // DSL specification: ensures \forall uint j; j < \result -> xs[j] >= 0;
  function firstNegative(int[] memory xs) public pure returns (uint) {
    uint i = 0;
    /// @custom:key invariant i <= xs.length
    /// @custom:key invariant \forall uint j; j < i -> xs[j] >= 0
    /// @custom:key decreases xs.length - i
    while (i < xs.length) {
      if (xs[i] < 0) { return i; }
      i++;
    }
    return xs.length;
  }
  // DSL specification: ensures \result <= xs.length;
  // DSL specification: ensures \result < xs.length -> xs[\result] < 0;
  // DSL specification: ensures \forall uint j; j < \result -> xs[j] >= 0;
  function firstNegativeGuarded(int[] memory xs) public pure returns (uint) {
    uint i = 0;
    /// @custom:key invariant i <= xs.length
    /// @custom:key invariant \forall uint j; j < i -> xs[j] >= 0
    /// @custom:key decreases xs.length - i
    while (i < xs.length && xs[i] >= 0) { i++; }
    return i;
  }

  // Preparatory forwarding entry point; not part of the historical source.
  function callFirstNegative(int[] memory xs) external pure returns (uint) {
    return firstNegative(xs);
  }
}
