// H9841 construct fixture; local DSL text, not recovered original Solidity.
// Input: Solidity/Examples/Benchmark/Syntax.lean
// Input revision: 23fd97e7a7c322a3b9c82806f1bd4fc8fcadfe83
// Below the pragma, every line is verbatim input text inside a generated contract or function envelope (corpus manifest: constructCorrespondence).
pragma solidity 0.8.34;

contract WithCtor {
  uint constant limit = 10;
  address public immutable owner;
  uint total;
  enum Phase { Open, Closed }
  constructor(uint start) payable {
    Phase p = Phase.Open;
    if (start > limit) { total = limit; } else if (start > 0) { total = start; } else { total = 1; }
    owner = msg.sender;
  }
  function line223() public {
    constructor(5);
  }
}
