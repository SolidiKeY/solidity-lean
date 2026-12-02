// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/Governance/DutchAuction.lean
pragma solidity 0.8.34;

// Local Contract definition DutchAuction at source line 24
contract DutchAuction {

  address public seller;
  uint256 public startingPrice;
  uint256 public startAt;
  uint256 public expiresAt;
  uint256 public discountRate;
  bool public sold;
  address public winner;
// Lean specification: ensures seller == msg.sender && startingPrice == price && discountRate == rate;
// Lean specification: ensures startAt == block.timestamp && expiresAt == block.timestamp + duration;
// Lean specification: ensures !sold;
  constructor(uint256 price, uint256 rate, uint256 duration) {
    seller = msg.sender;
    startingPrice = price;
    startAt = block.timestamp;
    expiresAt = block.timestamp + duration;
    discountRate = rate;
    require(price >= rate * duration);
    sold = false;
  }
// Lean specification: ensures \result == startingPrice - discountRate * (block.timestamp - startAt);
// Lean specification: ensures \result <= startingPrice;
  function getPrice() public view returns (uint256) {
    uint256 timeElapsed = block.timestamp - startAt;
    uint256 discount = discountRate * timeElapsed;
    return startingPrice - discount;
  }
// Lean specification: ensures block.timestamp < expiresAt && !\old(sold) && sold && winner == msg.sender;
// Lean specification: ensures msg.value >= startingPrice - discountRate * (block.timestamp - startAt);
// Lean specification: ensures (msg.sender != this && msg.sender != seller) -> net(msg.sender) == \old(net(msg.sender)) + (startingPrice - discountRate * (block.timestamp - startAt));
  function buy() public payable {
    require(block.timestamp < expiresAt);
    require(!sold);
    uint256 price = getPrice();
    require(msg.value >= price);
    sold = true;
    winner = msg.sender;
    uint256 refund = msg.value - price;
    if (refund > 0) { payable(msg.sender).transfer(refund); }
    payable(seller).transfer(price);
  }
}
