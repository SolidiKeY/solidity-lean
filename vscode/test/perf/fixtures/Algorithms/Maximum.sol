// H4280 reconstructed local DSL fixture; not recovered original Solidity.
// Input: Solidity/Examples/Benchmark/Algorithms/Maximum.lean
// Input revision: 89cbbcb4da9f35276177a2866c8ac8ac0d683a19
// Source correspondence and unresolved identity are recorded in the corpus manifest.
pragma solidity 0.8.34;

contract Maximum {
  // DSL specification: requires xs.length > 0;
  // DSL specification: ensures \forall uint j; j < xs.length -> xs[j] <= \result;
  // DSL specification: ensures \exists uint j; j < xs.length && xs[j] == \result;
  function maximum(uint[] memory xs) public pure returns (uint) {
    uint m = xs[0]; uint i = 1; uint witness = 0;
    /// @custom:key invariant 1 <= i && i <= xs.length
    /// @custom:key invariant witness < i && xs[witness] == m
    /// @custom:key invariant \forall uint j; j < i -> xs[j] <= m
    /// @custom:key decreases xs.length - i
    while (i < xs.length) {
      if (m < xs[i]) { m = xs[i]; witness = i; }
      i++;
    }
    return m;
  }

  // Preparatory forwarding entry point; not part of the historical source.
  function callMaximum(uint[] memory xs) external pure returns (uint) {
    return maximum(xs);
  }
}
