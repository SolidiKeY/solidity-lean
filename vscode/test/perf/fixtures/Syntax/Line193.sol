// H9841 construct fixture; local DSL text, not recovered original Solidity.
// Input: Solidity/Examples/Benchmark/Syntax.lean
// Input revision: b8cea4f11a575cd9433973d2df2e58e7970da583
// Below the pragma, every line is verbatim input text inside a generated contract or function envelope (corpus manifest: constructCorrespondence).
pragma solidity 0.8.34;

contract NamedArgs {
  uint r;
  function f(uint p, uint q, uint s) returns (uint) { return p * 100 + q * 10 + s; }
  function g() { r = f({q: 2, s: 3, p: 1}); }
  function line193() public {
    r = f({q: 2, s: 3, p: 1});
  }
}
