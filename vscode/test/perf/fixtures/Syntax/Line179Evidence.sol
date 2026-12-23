// H12464 evidence only: fixtures/Syntax/Line179.sol with declared edits, not input text.
// Never counted as correspondence or acceptance; the refusal fixture stays the accepted coverage (H9841).
// Input: Solidity/Examples/Benchmark/Syntax.lean
// Input revision: 23fd97e7a7c322a3b9c82806f1bd4fc8fcadfe83
// Edits and compiler verdict: corpus manifest, constructCorrespondence.evidenceOnly.
pragma solidity 0.8.34;

contract TwiceLocal {
  uint n;
  modifier twice() { _; _; }
  function f(uint a) public twice returns (uint r) { uint t = a + 1; r = t; n += t; }
  function line179() public {
    uint y = f(0);
  }
}
