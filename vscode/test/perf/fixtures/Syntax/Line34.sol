// H9841 construct fixture; local DSL text, not recovered original Solidity.
// Input: Solidity/Examples/Benchmark/Syntax.lean
// Input revision: 23fd97e7a7c322a3b9c82806f1bd4fc8fcadfe83
// Below the pragma, every line is verbatim input text inside a generated contract or function envelope (corpus manifest: constructCorrespondence).
pragma solidity 0.8.34;

contract Elaborates {
  uint public total;
  address payable public owner;
  Pair pair;
  Pair[] pairs;
  enum Phase { Open, Closed }
  Phase public phase;
  event Paid(address indexed to, uint amount);
  error TooLow(uint got, uint want);
  modifier onlyOwner(uint who) { require(who == owner, "not owner"); _; }
  modifier inPhase(Phase p) { if (phase != p) { revert TooLow(0, 1); }; _; }
  modifier counted() { _; total += 1; }
  function pay(uint who, uint v) external onlyOwner(who) inPhase(Phase.Open) counted {
    total += v; emit Paid(who, v); }
  function get() public view returns (uint) { return total; }
}
