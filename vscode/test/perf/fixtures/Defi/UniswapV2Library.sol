// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/Defi/UniswapV2Library.lean
pragma solidity 0.8.34;

// Local Contract definition UniswapV2Library at source line 29
contract UniswapV2Library {

// Lean specification: ensures amountA > 0 && reserveA > 0 && reserveB > 0;
// Lean specification: ensures \result == amountA * reserveB / reserveA;
  function quote(uint amountA, uint reserveA, uint reserveB) internal pure returns (uint amountB) {
    require(amountA > 0, "UniswapV2Library: INSUFFICIENT_AMOUNT");
    require(reserveA > 0 && reserveB > 0, "UniswapV2Library: INSUFFICIENT_LIQUIDITY");
    amountB = amountA * reserveB / reserveA;
  }
// Lean specification: ensures amountIn > 0 && reserveIn > 0 && reserveOut > 0;
// Lean specification: ensures \result == amountIn * 997 * reserveOut / (reserveIn * 1000 + amountIn * 997);
  function getAmountOut(uint amountIn, uint reserveIn, uint reserveOut) internal pure returns (uint amountOut) {
    require(amountIn > 0, "UniswapV2Library: INSUFFICIENT_INPUT_AMOUNT");
    require(reserveIn > 0 && reserveOut > 0, "UniswapV2Library: INSUFFICIENT_LIQUIDITY");
    uint amountInWithFee = amountIn * 997;
    uint numerator = amountInWithFee * reserveOut;
    uint denominator = reserveIn * 1000 + amountInWithFee;
    amountOut = numerator / denominator;
  }
// Lean specification: ensures amountOut > 0 && amountOut < reserveOut && reserveIn > 0;
// Lean specification: ensures \result == reserveIn * amountOut * 1000 / ((reserveOut - amountOut) * 997) + 1;
  function getAmountIn(uint amountOut, uint reserveIn, uint reserveOut) internal pure returns (uint amountIn) {
    require(amountOut > 0, "UniswapV2Library: INSUFFICIENT_OUTPUT_AMOUNT");
    require(reserveIn > 0 && reserveOut > 0, "UniswapV2Library: INSUFFICIENT_LIQUIDITY");
    uint numerator = reserveIn * amountOut * 1000;
    uint denominator = (reserveOut - amountOut) * 997;
    amountIn = numerator / denominator + 1;
  }

  // Preparatory forwarding entry point; not part of the historical source.
  function callQuote(uint amountA, uint reserveA, uint reserveB) external pure returns (uint amountB) {
    return quote(amountA, reserveA, reserveB);
  }
}
