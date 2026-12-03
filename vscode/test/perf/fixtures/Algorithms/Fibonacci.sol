// H4280 reconstructed local DSL fixture; not recovered original Solidity.
// Input: Solidity/Examples/Benchmark/Algorithms/Fibonacci.lean
// Input revision: 89cbbcb4da9f35276177a2866c8ac8ac0d683a19
// Source correspondence and unresolved identity are recorded in the corpus manifest.
pragma solidity 0.8.34;

contract Fibonacci {
  function fibonacci(uint n) public pure returns (uint) {
    uint a = 0; uint b = 1; uint i = 0;
    /// @custom:key invariant i <= n
    /// @custom:key decreases n - i
    while (i < n) { uint t = a + b; a = b; b = t; i++; }
    return a;
  }

  // Preparatory forwarding entry point; not part of the historical source.
  function callFibonacci(uint n) external pure returns (uint) {
    return fibonacci(n);
  }
}
