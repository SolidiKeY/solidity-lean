// H4280 reconstructed local DSL fixture; not recovered original Solidity.
// Input: Solidity/Examples/Benchmark/Algorithms/Sum.lean
// Input revision: 89cbbcb4da9f35276177a2866c8ac8ac0d683a19
// Source correspondence and unresolved identity are recorded in the corpus manifest.
pragma solidity 0.8.34;

contract Sum {
  function sum(uint[] memory xs) public pure returns (uint) {
    uint s = 0; uint i = 0;
    /// @custom:key invariant i <= xs.length
    /// @custom:key decreases xs.length - i
    while (i < xs.length) { s += xs[i]; i++; }
    return s;
  }

  // Preparatory forwarding entry point; not part of the historical source.
  function callSum(uint[] memory xs) external pure returns (uint) {
    return sum(xs);
  }
}
