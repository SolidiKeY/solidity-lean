import Solidity.TokenSpec.Conservation
import Solidity.TokenSpec.Obligation
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers

/-! # `token COIN balanceOf supply totalSupply`, as clause data -/
namespace Solidity.Examples.TokenSpec
open Solidity.TokenSpec Solidity.MappingSum
open scoped Scoped
def Coin : Contract := contract!{
  uint totalSupply; bool paused; uint reserve; uint asset;
  mapping(address => uint) balanceOf;
  mapping(address => mapping(address => uint)) allowance;
  function transfer(address to, uint amount) public returns (bool) {
    balanceOf[msg.sender] -= amount; balanceOf[to] += amount; return true; }
  function _mint(address to, uint amount) internal {
    balanceOf[to] += amount; totalSupply += amount; }
  function mint(address to, uint amount) external { _mint(to, amount); }
  function burn(uint amount) external {
    balanceOf[msg.sender] -= amount; totalSupply -= amount; }
  function approve(address spender, uint amount) external returns (bool) {
    allowance[msg.sender][spender] = amount; return true; }
}
def token : Token := .own ⟨"COIN", "balanceOf", "totalSupply"⟩
def coin : TokenData := ⟨[token], [
  ⟨"transfer", some .publicFn, [⟨"COIN", .moves spec!(amount) spec!(msg.sender) spec!(to)⟩]⟩,
  ⟨"_mint", none, []⟩, ⟨"approve", some .externalFn, []⟩,
  ⟨"mint", some .externalFn, [⟨"COIN", .mints spec!(amount) spec!(to)⟩]⟩,
  ⟨"burn", some .externalFn, [⟨"COIN", .burns spec!(amount) spec!(msg.sender)⟩]⟩]⟩
/-- The generated clauses. The internal `_mint` owes none. -/
example : (coin.specs Coin).map (fun r => (r.fn, r.spec.ensures)) = [
    ("transfer", [spec!(amount <= \old(balanceOf[msg.sender])),
      spec!(msg.sender != to -> balanceOf[msg.sender] == \old(balanceOf[msg.sender]) - amount &&
        balanceOf[to] == \old(balanceOf[to]) + amount),
      spec!(msg.sender == to -> balanceOf[msg.sender] == \old(balanceOf[msg.sender])),
      spec!(\forall uint a; a != msg.sender && a != to -> balanceOf[a] == \old(balanceOf[a])),
      spec!(totalSupply == \old(totalSupply))]),
    ("approve", [spec!(\forall uint a; balanceOf[a] == \old(balanceOf[a])),
      spec!(totalSupply == \old(totalSupply))]),
    ("mint", [spec!(balanceOf[to] == \old(balanceOf[to]) + amount),
      spec!(\forall uint a; a != to -> balanceOf[a] == \old(balanceOf[a])),
      spec!(totalSupply == \old(totalSupply) + amount)]),
    ("burn", [spec!(amount <= \old(balanceOf[msg.sender])),
      spec!(balanceOf[msg.sender] == \old(balanceOf[msg.sender]) - amount),
      spec!(\forall uint a; a != msg.sender -> balanceOf[a] == \old(balanceOf[a])),
      spec!(totalSupply == \old(totalSupply) - amount)])] := rfl
def Checked : Contract := install Coin (coin.specs Coin)
/-- A generated obligation, proved. -/
theorem mint_obligation : ⊢ spec[Checked]{ mint } := by sol_prove
/-- A mint, a transfer, a burn and an approval, each meeting its clauses, keep the sum. -/
example (s t : Storage Coin) (a x y : Word)
    (h : Changes ⟨"balanceOf", rfl⟩ (.ofRoot "totalSupply" rfl) s
      [.mints a x, .moves a x y, .burns a y, .none] t) :
    equals ⟨"balanceOf", rfl⟩ (.ofRoot "totalSupply" rfl) s →
    equals ⟨"balanceOf", rfl⟩ (.ofRoot "totalSupply" rfl) t := h.keeps
/-! ## One refusal per check -/
def verdict (C : Contract) (s : TokenData) : String :=
  match translate C s with | .ok _ => "ok" | .error e => e
#guard verdict Coin coin == "ok"
/-- `coin` and another contract's token `USD`, with `transfer`'s clauses `cs`. -/
def refusal (cs : List Clause) (own := token) (held := "reserve") (assumes := standard) :=
  verdict Coin ⟨[own, .ext ⟨"USD", "IERC20", spec!(asset), held, assumes⟩],
    ⟨"transfer", some .publicFn, cs⟩ :: coin.fns.tail⟩
def deposit : Clause := ⟨"USD", .moves spec!(amount) spec!(msg.sender) spec!(this)⟩
#guard refusal [⟨"COINS", .mints spec!(amount) spec!(to)⟩] == "transfer: unknown token COINS"
#guard refusal [] (own := .own ⟨"COIN", "allowance", "totalSupply"⟩) ==
  "token COIN: allowance is not a mapping(address => uint) state variable"
#guard refusal [] (own := .own ⟨"COIN", "balanceOf", "paused"⟩) ==
  "token COIN: supply paused is not a uint state variable"
#guard refusal [] (held := "paused") == "token USD: held paused is not a uint state variable"
#guard refusal [⟨"COIN", .mints spec!(paused) spec!(to)⟩] ==
  "transfer, token COIN: the amount is not a uint read on entry"
#guard verdict Coin ⟨[token], ⟨"_mint", none, [⟨"COIN", .mints spec!(amount) spec!(to)⟩]⟩ ::
  coin.fns.eraseIdx 1⟩ == "_mint: a token clause on a function that is not public or external"
#guard refusal [⟨"USD", .moves spec!(amount) spec!(msg.sender) spec!(to)⟩] ==
  "transfer, token USD: a move of another contract's token needs `this` on exactly one side"
#guard refusal [deposit] ==
  "transfer, token USD: this move needs the assumption noFeeOnTransfer on the token's line"
#guard refusal [⟨"COIN", .mints spec!(amount) spec!(to + 1)⟩] ==
  "transfer, token COIN: a party is not an address: write a variable, a literal, this or msg.sender"
#guard verdict { Coin with vars := ("to", .prim .uint) :: Coin.vars }
  { coin with tokens := [.own ⟨"COIN", "balanceOf", "to"⟩] } ==
  "transfer: a parameter or return hides the state variable to of a token"
/-- With `no fee` the deposit is accepted: it owes `safeTransferFrom(msg.sender, this, amount)`. -/
def usd : ExtToken := ⟨"USD", "IERC20", spec!(asset), "reserve", standard ++ [.noFeeOnTransfer]⟩
#guard refusal [deposit] (assumes := usd.assumes) == "ok"
example : (TokenData.specs Coin ⟨[.ext usd], [⟨"transfer", some .publicFn, [deposit]⟩]⟩).map
    (fun r => (r.spec.ensures, r.calls)) = [([spec!(reserve == \old(reserve) + amount)],
      [⟨usd, true, spec!(msg.sender), spec!(amount)⟩])] := rfl
end Solidity.Examples.TokenSpec
