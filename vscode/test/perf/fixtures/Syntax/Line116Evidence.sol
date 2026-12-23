// H12464 evidence only: fixtures/Syntax/Line116.sol with declared edits, not input text.
// Never counted as correspondence or acceptance; the refusal fixture stays the accepted coverage (H9841).
// Input: Solidity/Examples/Benchmark/Syntax.lean
// Input revision: 23fd97e7a7c322a3b9c82806f1bd4fc8fcadfe83
// Edits and compiler verdict: corpus manifest, constructCorrespondence.evidenceOnly.
pragma solidity 0.8.34;

contract Elaborates {
  struct Pair { uint a; uint b; }
  Pair[] pairs;
  function line116() public {
    Pair memory q = Pair(1, 2); pairs.push(Pair(1, 2));
  }
}
