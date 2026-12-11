// H9841 construct fixture; local DSL text, not recovered original Solidity.
// Input: Solidity/Examples/Benchmark/Syntax.lean
// Input revision: b8cea4f11a575cd9433973d2df2e58e7970da583
// Below the pragma, every line is verbatim input text inside a generated contract or function envelope (corpus manifest: constructCorrespondence).
pragma solidity 0.8.34;

contract MissingArg {
  uint owner;
  modifier onlyOwner(uint who) { require(who == owner); _; }
  function f() onlyOwner { owner = 1; }
  function line155() public {
    f();
  }
}
