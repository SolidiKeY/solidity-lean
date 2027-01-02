import Solidity.TokenSpec.Conservation
import Solidity.TokenSpec.Obligation
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers

/-! # `token COIN bal supply total`, as clause data -/
namespace Solidity.Examples.TokenSpec
open Solidity.TokenSpec Solidity.MappingSum Scoped
def Coin : Contract := contract!{
  uint total; bool paused; uint reserve; address asset;
  mapping(address => uint) bal; mapping(address => mapping(address => uint)) allowance;
  function transfer(address to, uint v) public returns (bool) {
    bal[msg.sender] -= v; bal[to] += v; return true; }
  function _mint(address to, uint v) internal { bal[to] += v; total += v; }
  function mint(address to, uint v) external { _mint(to, v); }
  function burn(uint v) external { bal[msg.sender] -= v; total -= v; }
  function approve(address spender, uint v) external returns (bool) {
    allowance[msg.sender][spender] = v; return true; }
}
def token : Token := .own ⟨"COIN", "bal", "total"⟩
def coin : TokenData := ⟨[token], [
  ⟨"transfer", some .publicFn, [⟨"COIN", .moves spec!(v) spec!(msg.sender) spec!(to)⟩]⟩,
  ⟨"_mint", none, []⟩, ⟨"approve", some .externalFn, []⟩,
  ⟨"mint", some .externalFn, [⟨"COIN", .mints spec!(v) spec!(to)⟩]⟩,
  ⟨"burn", some .externalFn, [⟨"COIN", .burns spec!(v) spec!(msg.sender)⟩]⟩]⟩
/-- The generated clauses. The internal `_mint` owes none. -/
example : (coin.specs Coin).map (fun r => (r.fn, r.spec.ensures)) = [
    ("transfer", [spec!(v <= \old(bal[msg.sender])),
      spec!(msg.sender != to -> bal[msg.sender] == \old(bal[msg.sender]) - v &&
        bal[to] == \old(bal[to]) + v),
      spec!(msg.sender == to -> bal[msg.sender] == \old(bal[msg.sender])),
      spec!(\forall uint a; a != msg.sender && a != to -> bal[a] == \old(bal[a])),
      spec!(total == \old(total))]),
    ("approve", [spec!(\forall uint a; bal[a] == \old(bal[a])), spec!(total == \old(total))]),
    ("mint", [spec!(bal[to] == \old(bal[to]) + v), spec!(\forall uint a; a != to -> bal[a] == \old(bal[a])),
      spec!(total == \old(total) + v)]),
    ("burn", [spec!(v <= \old(bal[msg.sender])), spec!(bal[msg.sender] == \old(bal[msg.sender]) - v),
      spec!(\forall uint a; a != msg.sender -> bal[a] == \old(bal[a])),
      spec!(total == \old(total) - v)])] := rfl
def Checked : Contract := install Coin (coin.specs Coin)
/-- A generated obligation, proved. -/
theorem mint_obligation : ⊢ spec[Checked]{ mint } := by sol_prove
/-- A mint, a transfer, a burn and an approval, each meeting its clauses, keep the sum. -/
example (s t : Storage Coin) (a x y : Word)
    (h : Changes ⟨"bal", rfl⟩ (.ofRoot "total" rfl) s
      [.mints a x, .moves a x y, .burns a y, .none] t) :
    equals ⟨"bal", rfl⟩ (.ofRoot "total" rfl) s → equals ⟨"bal", rfl⟩ (.ofRoot "total" rfl) t := h.keeps
/-! ## One refusal per check -/
def verdict (C : Contract) (s : TokenData) : String :=
  match translate C s with | .ok _ => "ok" | .error e => e
#guard verdict Coin coin == "ok"
/-- `coin` and another contract's token `USD`, with `transfer`'s clauses `cs`. -/
def refusal (cs : List Clause) (own := token) (held := "reserve") (assumes := standard) :=
  verdict Coin ⟨[own, .ext ⟨"USD", "IERC20", spec!(asset), held, assumes⟩],
    ⟨"transfer", some .publicFn, cs⟩ :: coin.fns.tail⟩
def deposit : Clause := ⟨"USD", .moves spec!(v) spec!(msg.sender) spec!(this)⟩
#guard refusal [⟨"COINS", .mints spec!(v) spec!(to)⟩] == "transfer: unknown token COINS"
#guard refusal [] (own := .own ⟨"COIN", "allowance", "total"⟩) ==
  "token COIN: allowance is not a mapping to uint state variable"
#guard refusal [] (own := .own ⟨"COIN", "bal", "asset"⟩) ==
  "token COIN: supply asset is not a uint state variable"
#guard refusal [] (held := "paused") == "token USD: held paused is not a uint state variable"
#guard refusal [⟨"COIN", .mints spec!(paused) spec!(to)⟩] ==
  "transfer, token COIN: the amount is not a uint read on entry"
#guard verdict { Coin with funs := Coin.funs.map fun (n, d) =>
  (n, { d with sourceDecl := some { callable := .abi .publicFn .selected none } }) } coin ==
  "_mint: not the declared visibility"
/-- `transfer` listed as internal. -/
def unlisted : TokenData := ⟨[token], ⟨"transfer", none, []⟩ :: coin.fns.tail⟩
-- `Coin` is native, so nothing declares `transfer` public, and it is left out.
#guard verdict Coin unlisted == "ok" && (unlisted.specs Coin).map (·.fn) == ["approve", "mint", "burn"]
-- With its source declaration that list is refused (`entered_specified`).
#guard verdict { Coin with funs := Coin.funs.map fun (n, d) => (n, if n == "transfer" then
  { d with sourceDecl := some { callable := .abi .publicFn .selected none } } else d) } unlisted ==
  "transfer: not the declared visibility"
#guard verdict { Coin with funs := Coin.funs ++ Coin.funs } coin == "two functions of one name"
#guard verdict Coin ⟨[token], ⟨"_mint", none, [⟨"COIN", .mints spec!(v) spec!(to)⟩]⟩ ::
  coin.fns.eraseIdx 1⟩ == "_mint: a token clause on a function that is not public or external"
#guard refusal [⟨"USD", .moves spec!(v) spec!(msg.sender) spec!(to)⟩] ==
  "transfer, token USD: a move of another contract's token needs `this` on exactly one side"
#guard refusal [deposit] ==
  "transfer, token USD: this move needs the assumption noFeeOnTransfer on the token's line"
#guard refusal [⟨"COIN", .mints spec!(v) spec!(to + 1)⟩] ==
  "transfer, token COIN: a party is not an address: write a variable, a literal, this or msg.sender"
#guard verdict { Coin with vars := ("to", .prim .uint) :: Coin.vars }
  { coin with tokens := [.own ⟨"COIN", "bal", "to"⟩] } ==
  "transfer: a parameter or return hides the state variable to of a token"
/-- With `no fee` the deposit is accepted: it owes `safeTransferFrom(msg.sender, this, v)`. -/
def usd : ExtToken := ⟨"USD", "IERC20", spec!(asset), "reserve", standard ++ [.noFeeOnTransfer]⟩
#guard refusal [deposit] (assumes := usd.assumes) == "ok"
/-- A move from the vault to itself moves nothing, so each function rules it out. -/
def Vault : Contract := contract!{
  uint reserve; address asset;
  function deposit(uint v) external { require(msg.sender != address(this)); reserve += v; }
  function withdraw(address to, uint v) external { require(to != address(this)); reserve -= v; }
}
def vault : TokenData := ⟨[.ext usd], [⟨"deposit", some .externalFn, [deposit]⟩,
  ⟨"withdraw", some .externalFn, [⟨"USD", .moves spec!(v) spec!(this) spec!(to)⟩]⟩]⟩
#guard verdict Vault vault == "ok"
example : (vault.specs Vault).map (fun r => (r.spec.ensures, r.calls)) =
    [([spec!(msg.sender != this), spec!(reserve == \old(reserve) + v)],
      [⟨usd, true, spec!(msg.sender), spec!(v)⟩]),
    ([spec!(to != this), spec!(reserve == \old(reserve) - v)], [⟨usd, false, spec!(to), spec!(v)⟩])] := rfl
def CheckedVault : Contract := install Vault (vault.specs Vault)
theorem deposit_obligation : ⊢ spec[CheckedVault]{ deposit } := by sol_prove
theorem withdraw_obligation : ⊢ spec[CheckedVault]{ withdraw } := by sol_prove
/-- An operand that names an array or struct parameter is refused, also where a state variable
has its name. -/
def Hidden : Contract := contract!{
  struct P { uint a; }
  uint x; uint total; mapping(address => uint) bal;
  function mint(uint8[] calldata x, uint[] calldata y, P memory p) external { total += 1; }
}
#guard [Clause.mk "COIN" (.mints spec!(1) spec!(x)), ⟨"COIN", .mints spec!(x + 1) spec!(1)⟩,
    ⟨"COIN", .mints spec!(1) spec!(y)⟩, ⟨"COIN", .mints spec!(p.a) spec!(1)⟩].all fun c =>
     verdict Hidden ⟨[token], [⟨"mint", some .externalFn, [c]⟩]⟩ ==
      "mint, token COIN: an array, struct or mapping parameter is not an operand"
end Solidity.Examples.TokenSpec
