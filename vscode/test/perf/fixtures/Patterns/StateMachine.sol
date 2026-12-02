// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/Patterns/StateMachine.lean
pragma solidity 0.8.34;

// Local Contract definition StateMachine at source line 24
contract StateMachine {

  enum Stages { AcceptingBlindedBids, RevealBids, AnotherStage, AreWeDoneYet, Finished }
  error FunctionInvalidAtThisStage();
  Stages public stage = Stages.AcceptingBlindedBids;
  uint public creationTime = block.timestamp;
  modifier atStage(Stages stage_) {
    if (stage != stage_) {
      revert FunctionInvalidAtThisStage();
    }
    _;
  }
  function nextStage() internal {
    stage = Stages(uint(stage) + 1);
  }
  modifier timedTransitions() {
    if (stage == Stages.AcceptingBlindedBids && block.timestamp >= creationTime + 10 days) {
      nextStage();
    }
    if (stage == Stages.RevealBids && block.timestamp >= creationTime + 12 days) {
      nextStage();
    }
    _;
  }
// Lean specification: ensures stage == 0 && stage >= \old(stage) && block.timestamp < creationTime + 864000;
  function bid() public payable timedTransitions atStage(Stages.AcceptingBlindedBids) {
  }
// Lean specification: ensures stage == 1 && stage >= \old(stage) && block.timestamp < creationTime + 1036800;
  function reveal() public timedTransitions atStage(Stages.RevealBids) {
  }
  modifier transitionNext() {
    _;
    nextStage();
  }
// Lean specification: ensures stage == 3 && stage >= \old(stage) && \old(stage) <= 2;
  function g() public timedTransitions atStage(Stages.AnotherStage) transitionNext {
  }
// Lean specification: ensures stage == 4 && \old(stage) == 3;
  function h() public timedTransitions atStage(Stages.AreWeDoneYet) transitionNext {
  }
// Lean specification: ensures stage == 4 && \old(stage) == 4;
  function i() public timedTransitions atStage(Stages.Finished) {
  }
}
