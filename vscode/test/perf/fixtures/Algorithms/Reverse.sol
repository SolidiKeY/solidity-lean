// H4280 reconstructed local DSL fixture; not recovered original Solidity.
// Input: Solidity/Examples/Benchmark/Algorithms/Reverse.lean
// Input revision: 89cbbcb4da9f35276177a2866c8ac8ac0d683a19
// Source correspondence and unresolved identity are recorded in the corpus manifest.
pragma solidity 0.8.34;

contract Reverse {
  uint[] values;
  // DSL specification: ensures values.length == \old(values.length);
  // DSL specification: ensures \forall uint j; j < values.length -> values[j] == \old(values[values.length - 1 - j]);
  function reverse() public {
    uint i = 0; uint n = values.length;
    /// @custom:key invariant i <= n / 2 && n == values.length
    /// @custom:key decreases n / 2 - i
    while (i < n / 2) {
      uint t = values[i]; values[i] = values[n - 1 - i];
      values[n - 1 - i] = t; i++;
    }
  }

  // Preparatory forwarding entry point; not part of the historical source.
  function callReverse() external {
    reverse();
  }
}
