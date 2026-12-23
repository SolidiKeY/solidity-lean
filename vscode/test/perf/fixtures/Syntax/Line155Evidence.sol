// H12464 evidence only: fixtures/Syntax/Line155.sol with declared edits, not input text.
// Never counted as correspondence or acceptance; the refusal fixture stays the accepted coverage (H9841).
// Input: Solidity/Examples/Benchmark/Syntax.lean
// Input revision: b8cea4f11a575cd9433973d2df2e58e7970da583
// Edits and compiler verdict: corpus manifest, constructCorrespondence.evidenceOnly.
pragma solidity 0.8.34;

contract MissingArg {
  uint owner;
  modifier onlyOwner(uint who) { require(who == owner); _; }
  function f() public onlyOwner(owner) { owner = 1; }
  function line155() public {
    f();
  }
}
