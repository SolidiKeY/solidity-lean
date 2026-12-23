// H9841 construct fixture; local DSL text, not recovered original Solidity.
// Input: Solidity/Examples/Benchmark/Syntax.lean
// Input revision: 23fd97e7a7c322a3b9c82806f1bd4fc8fcadfe83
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
