// H9841 construct fixture; local DSL text, not recovered original Solidity.
// Input: Solidity/Examples/Benchmark/Syntax.lean
// Input revision: b8cea4f11a575cd9433973d2df2e58e7970da583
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
