import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.DecideComplete
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers
/-!
# Governance benchmark: DutchAuction
Source: Solidity by Example, DutchAuction, pinned revision:
<https://github.com/Cyfrin/solidity-by-example.github.io/blob/5bcdca0239409d7336a07b66a6fca8d0bcc710e6/contracts/src/app/dutch-auction/DutchAuction.sol>.
The linearly decreasing price, the expiry check, the price check and the
refund of the excess payment are kept. The NFT hand-over (`transferFrom` on an
external ERC721) is modeled by the `sold` flag and the recorded `winner`, and
`selfdestruct(seller)` by an explicit transfer of the price to the seller, so a
second purchase is blocked by the flag instead of by the destroyed code. The
seven-day duration is the constructor's `duration` argument.
Natural @custom:key clauses state the price formula, no purchase after expiry
or below the price, one sale, and that the buyer pays exactly the price net of
the refund (`net` counts the wei an address has paid in).
The verdicts below concern this model only. Complete-original executable
modeling remains an obligation; no full-source verification credit is claimed.
Model verdicts: constructor, getPrice proved; buy unknown (see obligation).
-/
namespace Solidity.Examples.Benchmark.Governance.DutchAuction
def DutchAuction : Contract := contract!{
  address public seller;
  uint256 public startingPrice;
  uint256 public startAt;
  uint256 public expiresAt;
  uint256 public discountRate;
  bool public sold;
  address public winner;
  requires price >= rate * duration;
  ensures seller == msg.sender && startingPrice == price && discountRate == rate;
  ensures startAt == block.timestamp && expiresAt == block.timestamp + duration;
  ensures !sold;
  constructor(uint256 price, uint256 rate, uint256 duration) {
    seller = msg.sender;
    startingPrice = price;
    startAt = block.timestamp;
    expiresAt = block.timestamp + duration;
    discountRate = rate;
    require(price >= rate * duration);
    sold = false;
  }
  ensures \result == startingPrice - discountRate * (block.timestamp - startAt);
  ensures \result <= startingPrice;
  function getPrice() public view returns (uint256) {
    uint256 timeElapsed = block.timestamp - startAt;
    uint256 discount = discountRate * timeElapsed;
    return startingPrice - discount;
  }
  ensures block.timestamp < expiresAt && !\old(sold) && sold && winner == msg.sender;
  ensures msg.value >= startingPrice - discountRate * (block.timestamp - startAt);
  ensures (msg.sender != this && msg.sender != seller) -> net(msg.sender) == \old(net(msg.sender)) + (startingPrice - discountRate * (block.timestamp - startAt));
  function buy() public payable {
    require(block.timestamp < expiresAt);
    require(!sold);
    uint256 price = getPrice();
    require(msg.value >= price);
    sold = true;
    winner = msg.sender;
    uint256 refund = msg.value - price;
    if (refund > 0) { msg.sender.transfer(refund); }
    seller.transfer(price);
  }
}
local instance : InContract := ⟨DutchAuction⟩
open scoped Scoped
/-- `@custom:key` obligation for `constructor`. -/
theorem spec_constructor : ⊢ spec!{ constructor } := by
  sol_prove
/-- `@custom:key` obligation for `getPrice`. -/
theorem spec_getPrice : ⊢ spec!{ getPrice } := by
  sol_auto
/-- Unknown: `sol_auto` closes the no-refund leaf and leaves the refund leaf
(`msg.value - price > 0`, `pay(msg.sender, msg.value - price)`, `pay(seller, price)`).
With `price = startingPrice - discountRate * (block.timestamp - startAt)` that
leaf stays open even for the lone clause `sold`; with a linear price or a plain
product it closes. Missing: nonlinear leaf normalization for a product over a
difference under a guarded payment. -/
def buy_obligation := spec!{ buy }
end Solidity.Examples.Benchmark.Governance.DutchAuction
