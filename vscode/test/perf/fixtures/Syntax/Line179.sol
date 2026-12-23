// H9841 construct fixture; local DSL text, not recovered original Solidity.
// Input: Solidity/Examples/Benchmark/Syntax.lean
// Input revision: 23fd97e7a7c322a3b9c82806f1bd4fc8fcadfe83
// Below the pragma, every line is verbatim input text inside a generated contract or function envelope (corpus manifest: constructCorrespondence).
pragma solidity 0.8.34;

contract TwiceLocal {
  uint n;
  modifier twice() { _; _; }
  function f(uint a) twice returns (uint r) { uint t = a + 1; r = t; n += t; }
  function line179() public {
    uint y = f(0);
  }
}
