// H12464 evidence only: fixtures/Syntax/Line193.sol with declared edits, not input text.
// Never counted as correspondence or acceptance; the refusal fixture stays the accepted coverage (H9841).
// Input: Solidity/Examples/Benchmark/Syntax.lean
// Input revision: 23fd97e7a7c322a3b9c82806f1bd4fc8fcadfe83
// Edits and compiler verdict: corpus manifest, constructCorrespondence.evidenceOnly.
pragma solidity 0.8.34;

contract NamedArgs {
  uint r;
  function f(uint p, uint q, uint s) public returns (uint) { return p * 100 + q * 10 + s; }
  function g() public { r = f({q: 2, s: 3, p: 1}); }
  function line193() public {
    r = f({q: 2, s: 3, p: 1});
  }
}
