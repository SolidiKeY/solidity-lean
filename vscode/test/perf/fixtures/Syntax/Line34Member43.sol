// H9841 construct fixture; local DSL text, not recovered original Solidity.
// Input: Solidity/Examples/Benchmark/Syntax.lean
// Input revision: b8cea4f11a575cd9433973d2df2e58e7970da583
// Below the pragma, every line is verbatim input text inside a generated contract or function envelope (corpus manifest: constructCorrespondence).
pragma solidity 0.8.34;

contract Elaborates {
  enum Phase { Open, Closed }
  Phase public phase;
  error TooLow(uint got, uint want);
  modifier inPhase(Phase p) { if (phase != p) { revert TooLow(0, 1); }; _; }
}
