// H12464 evidence only: fixtures/Syntax/Line112.sol with declared edits, not input text.
// Never counted as correspondence or acceptance; the refusal fixture stays the accepted coverage (H9841).
// Input: Solidity/Examples/Benchmark/Syntax.lean
// Input revision: b8cea4f11a575cd9433973d2df2e58e7970da583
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
