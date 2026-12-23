// H12464 evidence only: fixtures/Syntax/Line112.sol with declared edits, not input text.
// Never counted as correspondence or acceptance; the refusal fixture stays the accepted coverage (H9841).
// Input: Solidity/Examples/Benchmark/Syntax.lean
// Input revision: 23fd97e7a7c322a3b9c82806f1bd4fc8fcadfe83
// Edits and compiler verdict: corpus manifest, constructCorrespondence.evidenceOnly.
pragma solidity 0.8.34;

contract Elaborates {
  uint public total;
  struct Pair { uint a; uint b; }
  Pair pair;
  function line112() public {
    pair = Pair({b: 2, a: total});
  }
}
