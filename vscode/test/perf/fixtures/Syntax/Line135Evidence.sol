// H12464 evidence only: fixtures/Syntax/Line135.sol with declared edits, not input text.
// Never counted as correspondence or acceptance; the refusal fixture stays the accepted coverage (H9841).
// Input: Solidity/Examples/Benchmark/Syntax.lean
// Input revision: 23fd97e7a7c322a3b9c82806f1bd4fc8fcadfe83
// Edits and compiler verdict: corpus manifest, constructCorrespondence.evidenceOnly.
pragma solidity 0.8.34;

contract Elaborates {
  uint public total;
  address payable public owner;
  enum Phase { Open, Closed }
  Phase public phase;
  event Paid(address indexed to, uint amount);
  error TooLow(uint got, uint want);
  modifier onlyOwner(address who) { require(who == owner, "not owner"); _; }
  modifier inPhase(Phase p) { if (phase != p) { revert TooLow(0, 1); } _; }
  modifier counted() { _; total += 1; }
  function pay(address who, uint v) public onlyOwner(who) inPhase(Phase.Open) counted {
    total += v; emit Paid(who, v); }
  function line135() public {
    pay(owner, 5);
  }
}
