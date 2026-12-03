// H4280 reconstructed local DSL fixture; not recovered original Solidity.
// Input: Solidity/Examples/Benchmark/Algorithms/LinearSearch.lean
// Input revision: 89cbbcb4da9f35276177a2866c8ac8ac0d683a19
// Source correspondence and unresolved identity are recorded in the corpus manifest.
pragma solidity 0.8.34;

contract LinearSearch {
  // DSL specification: ensures \result <= xs.length;
  // DSL specification: ensures \result < xs.length -> xs[\result] == key;
  // DSL specification: ensures \forall uint j; j < \result -> xs[j] != key;
  function find(uint[] memory xs, uint key) public pure returns (uint) {
    uint i = 0;
    /// @custom:key invariant i <= xs.length
    /// @custom:key invariant \forall uint j; j < i -> xs[j] != key
    /// @custom:key decreases xs.length - i
    while (i < xs.length) {
      if (xs[i] == key) { return i; }
      i++;
    }
    return xs.length;
  }
  // DSL specification: ensures \result <= xs.length;
  // DSL specification: ensures \result < xs.length -> xs[\result] == key;
  // DSL specification: ensures \forall uint j; j < \result -> xs[j] != key;
  function findGuarded(uint[] memory xs, uint key) public pure returns (uint) {
    uint i = 0;
    /// @custom:key invariant i <= xs.length
    /// @custom:key invariant \forall uint j; j < i -> xs[j] != key
    /// @custom:key decreases xs.length - i
    while (i < xs.length && xs[i] != key) { i++; }
    return i;
  }

  // Preparatory forwarding entry point; not part of the historical source.
  function callFind(uint[] memory xs, uint key) external pure returns (uint) {
    return find(xs, key);
  }
}
