// SPDX-License-Identifier: UNLICENSED
// Reconstructed local Lean DSL fixture; not historical original Solidity.
// Source: Solidity/Examples/Benchmark/Governance/EnglishAuction.lean
pragma solidity 0.8.34;

// Local Contract definition EnglishAuction at source line 19
contract EnglishAuction {

  address public beneficiary;
  uint256 public auctionEndTime;
  address public highestBidder;
  uint256 public highestBid;
  mapping(address => uint256) public pendingReturns;
  bool public ended;
// Lean specification: ensures beneficiary == recipient && auctionEndTime == block.timestamp + biddingTime;
  constructor(uint256 biddingTime, address recipient) {
    beneficiary = recipient;
    auctionEndTime = block.timestamp + biddingTime;
  }
// Lean specification: ensures highestBid == msg.value && highestBidder == msg.sender && highestBid > \old(highestBid);
// Lean specification: ensures \old(highestBid) != 0 -> pendingReturns[\old(highestBidder)] == \old(pendingReturns[highestBidder]) + \old(highestBid);
  function bid() public payable {
    require(block.timestamp <= auctionEndTime);
    require(msg.value > highestBid);
    if (highestBid != 0) { pendingReturns[highestBidder] += highestBid; }
    highestBidder = msg.sender;
    highestBid = msg.value;
  }
// Lean specification: ensures \result -> pendingReturns[msg.sender] == 0;
// Lean specification: ensures !\result -> pendingReturns[msg.sender] == \old(pendingReturns[msg.sender]);
// Lean specification: ensures (\result && msg.sender != this) -> net(msg.sender) == \old(net(msg.sender)) - \old(pendingReturns[msg.sender]);
  function withdraw() public returns (bool) {
    uint256 amount = pendingReturns[msg.sender];
    if (amount > 0) {
      pendingReturns[msg.sender] = 0;
      bool sent = payable(msg.sender).send(amount);
      if (!sent) { pendingReturns[msg.sender] = amount; return false; }
    }
    return true;
  }
// Lean specification: ensures block.timestamp >= auctionEndTime && !\old(ended) && ended;
// Lean specification: ensures beneficiary != this -> net(beneficiary) == \old(net(beneficiary)) - highestBid;
  function auctionEnd() public {
    require(block.timestamp >= auctionEndTime);
    require(!ended);
    ended = true;
    payable(beneficiary).transfer(highestBid);
  }

  // Preparatory editor call; forwards to the retained local callable.
  function editorPerfWithdraw() public returns (bool) { return withdraw(); }
}
