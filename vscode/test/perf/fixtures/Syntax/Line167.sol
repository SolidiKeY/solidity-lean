// H9841 construct fixture; local DSL text, not recovered original Solidity.
// Input: Solidity/Examples/Benchmark/Syntax.lean
// Input revision: b8cea4f11a575cd9433973d2df2e58e7970da583
// Below the pragma, every line is verbatim input text inside a generated contract or function envelope (corpus manifest: constructCorrespondence).
pragma solidity 0.8.34;

contract Twice {
  uint x;
  modifier m(uint y) { uint c = y; _; x = c; }
  function h() m(2) m(5) { }
  function line167() public {
    h();
  }
}
