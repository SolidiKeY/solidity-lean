import Solidity.Examples.TokenSpec.Coin
import Solidity.Tools.Counterexample

/-!
# Token specification hunt: wrong tokens against the generated clauses

Each token below is wrong in one way, and its data is accepted by `translate` (`#guard`), except for
the unlisted `Drain`. A token is *caught* when the generated obligation of its function is false
(`caught`) and holds once the one clause named in `clause` is dropped (`only`), so that clause alone
catches it. It is *missed* when the obligation of every function that has one holds (`missed`; the
hidden `Drain` has none at all). `wrong` then refutes a property that no landed clause states (for
`Deposit`, `call` is the call owed, which the body does not make).

| Wrong token | Verdict |
|---|---|
| (1) `MintSelf`: a transfer to oneself mints | caught: `src == dst -> M[src]` is kept |
| (2) `Third`: a transfer wipes a third balance | caught: every other `M[a]` is kept |
| (3) `Allowance`: `transferFrom` leaves the allowance | **missed** |
| (4) `MintSupply`: a mint leaves the supply | caught: `S == \old(S) + v` |
| (5) `Fee`: a fee is debited and credited to nobody | caught: `src != dst` moves exactly `v` |
| (5) `Deposit`: the held amount grows with no transfer in | **missed** |
| (6) `Quiet`: `transfer` returns `false` and moves | **missed** |
| (7) `Drain`, not listed | refused: "function drain is not listed" |
| (7) `Drain`, listed as external with no clause | caught: every `M[a]` is kept |
| (7) `Drain`, listed with no visibility | **missed** |

## Findings

**Allowance.** `Solidity/TokenSpec/Clauses.lean`: `Token.vars` names the balances and the supply (or
the held amount) only, and no `Op` speaks of an allowance. The `transferFrom` here moves tokens and
leaves the allowance, and `wrong` shows that for one call; two calls on one approval are not run. *Suggested fix.* Name the allowance on the token
line, and give `moves` by a spender the clause `A[src][msg.sender] == \old(A[src][msg.sender]) - v`.

**Quiet.** No clause mentions `\result`: the `transfer` here returns `false` and moves the tokens
(`wrong`, one call). A caller that pays again on `false` would pay twice; none is modelled. *Suggested fix.*
For a function that returns `bool`, owe `\result` or that nothing changed.

**Drain without visibility.** `FnClauses.abi := none` means that no transaction can enter the
function. A native `FunDecl` drops its visibility, so there the data is trusted, as the docstring
of `FnClauses` says: an external function mislabelled `none` owes nothing. An imported contract is
checked (`FnClauses.rules`). *Suggested fix.* Keep the visibility in `contract!`.

**Deposit.** The owed `safeTransferFrom` is data (`CallOb`), not part of the obligation, as its
docstring says. The body here calls nothing. *Suggested fix.* Compare the calls of the body with
`FnSpec.calls`. A fee taken by the other contract is a different matter: a deposit is refused
without the assumption `noFeeOnTransfer` on the token's line (the last `#guard` of `Deposit`).

The statements are about the formula `spec[D]{ f }`, evaluated from `specObligation D f`. The kernel
cannot repeat that evaluation (`Examples/MachineSpec/PiggyBankProofs.lean`), so `Discharged` itself
is not claimed or denied.
-/

namespace Solidity.HuntTokenSpec

open Solidity.TokenSpec Solidity.Tools Scoped
open Solidity.Examples.TokenSpec (verdict token usd deposit)

/-- The contract with every generated clause. -/
def owed (C : Contract) (s : TokenData) : Contract := install C (s.specs C)

/-- The same without the `k`-th clause of each function. -/
def dropping (k : Nat) (C : Contract) (s : TokenData) : Contract :=
  install C ((s.specs C).map fun r =>
    { r with spec := { r.spec with ensures := r.spec.ensures.eraseIdx k } })

/-- `f` owes `e` alone: a property that no landed clause states. -/
def owing (C : Contract) (f : Name) (e : SpecExpr) : Contract :=
  install C [⟨f, { ensures := [e] }, []⟩]

/-- The `k`-th clause generated for the first function. -/
def clause? (k : Nat) (C : Contract) (s : TokenData) : Option SpecExpr :=
  (s.specs C).head?.bind (·.spec.ensures[k]?)

/-- `¬ ⊨ᶠ spec[D]{ f }` from arguments, a storage and a sender: the ranges of the entry premise are
proved from the declarations, the rest is run by the kernel. -/
local macro "refute_at " args:term ", " st:term ", " sender:term : tactic => `(tactic| (
  refine Fml.not_valid_of_peel $args
    (Cand.tstate _ { st := $st, args := [], tx := { msgSender := uintOfNat $sender } }) ?_
  apply Fml.not_holds_imp_of_eval3 (poolDom [])
  · repeat' first
      | sol_decl_facts
      | refine Fml.holds_and_intro ?_ ?_
      | exact Fml.eval3_tt (dom := poolDom []) (by decide +kernel)
  · decide +kernel))

/-- Total supply `2`, all held by account `1`; the other variables are zero. -/
local macro "funded" : term => `(.cons (.prim (uintOfNat 2)) (.cons (.map
  (.cons (uintOfNat 1) (.prim (uintOfNat 2)) .nil) (.prim (uintOfNat 0))) (SFields.dflt _)))

/-- `transfer(to, v)` declared as a move from the sender. -/
def transfers : TokenData :=
  ⟨[token], [⟨"transfer", some .publicFn, [⟨"COIN", .moves spec!(v) spec!(msg.sender) spec!(to)⟩]⟩]⟩

/-! ## 1. A transfer to oneself mints -/
namespace MintSelf

/-- The receiver's balance is read before the debit. -/
def C : Contract := contract!{
  uint total; mapping(address => uint) bal;
  function transfer(address to, uint v) public returns (bool) {
    require(v <= bal[msg.sender]);
    uint y = bal[to]; bal[msg.sender] -= v; bal[to] = y + v; return true; }
}
#guard verdict C transfers == "ok"
def Owed : Contract := owed C transfers
def Rest : Contract := dropping 2 C transfers
theorem clause : clause? 2 C transfers =
    some spec!(msg.sender == to -> bal[msg.sender] == \old(bal[msg.sender])) := rfl
theorem caught : ¬ (⊨ᶠ spec[Owed]{ transfer }) := by
  refute_at [(.ofName "to", .uint (uintOfNat 1)), (.ofName "v", .uint (uintOfNat 1))], funded, 1
theorem only : ⊢ spec[Rest]{ transfer } := by sol_prove

end MintSelf

/-! ## 2. A transfer changes a third balance -/
namespace Third

/-- Account `1`, which can neither send nor receive, is wiped by every transfer. -/
def C : Contract := contract!{
  uint total; mapping(address => uint) bal;
  function transfer(address to, uint v) public returns (bool) {
    require(v <= bal[msg.sender]); require(msg.sender != 1); require(to != 1);
    bal[1] = 0; bal[msg.sender] -= v; bal[to] += v; return true; }
}
#guard verdict C transfers == "ok"
def Owed : Contract := owed C transfers
def Rest : Contract := dropping 3 C transfers
theorem clause : clause? 3 C transfers =
    some spec!(\forall uint a; a != msg.sender && a != to -> bal[a] == \old(bal[a])) := rfl
theorem caught : ¬ (⊨ᶠ spec[Owed]{ transfer }) := by
  refute_at [(.ofName "to", .uint (uintOfNat 2)), (.ofName "v", .uint (uintOfNat 0))], funded, 2
theorem only : ⊢ spec[Rest]{ transfer } := by sol_prove

end Third

/-! ## 3. `transferFrom` does not lower the allowance -/
namespace Allowance

def C : Contract := contract!{
  uint total; mapping(address => uint) bal;
  mapping(address => mapping(address => uint)) allowance;
  function transferFrom(address src, address to, uint v) public returns (bool) {
    require(v <= allowance[src][msg.sender]); require(v <= bal[src]);
    bal[src] -= v; bal[to] += v; return true; }
}
def data : TokenData :=
  ⟨[token], [⟨"transferFrom", some .publicFn, [⟨"COIN", .moves spec!(v) spec!(src) spec!(to)⟩]⟩]⟩
#guard verdict C data == "ok"
def Owed : Contract := owed C data
theorem missed : ⊢ spec[Owed]{ transferFrom } := by sol_prove
def Spends : Contract := owing C "transferFrom"
  spec!(allowance[src][msg.sender] == \old(allowance[src][msg.sender]) - v)
/-- Account `1` may spend `1` of its own. -/
theorem wrong : ¬ (⊨ᶠ spec[Spends]{ transferFrom }) := by
  refute_at [(.ofName "src", .uint (uintOfNat 1)), (.ofName "to", .uint (uintOfNat 2)),
      (.ofName "v", .uint (uintOfNat 1))],
    (.cons (.prim (uintOfNat 2)) (.cons
      (.map (.cons (uintOfNat 1) (.prim (uintOfNat 2)) .nil) (.prim (uintOfNat 0)))
      (.cons (.map (.cons (uintOfNat 1)
          (.map (.cons (uintOfNat 1) (.prim (uintOfNat 1)) .nil) (.prim (uintOfNat 0))) .nil)
        (.map .nil (.prim (uintOfNat 0)))) .nil))), 1

end Allowance

/-! ## 4. A mint does not raise the supply -/
namespace MintSupply

def C : Contract := contract!{
  uint total; mapping(address => uint) bal;
  function mint(address to, uint v) external { bal[to] += v; }
}
def data : TokenData :=
  ⟨[token], [⟨"mint", some .externalFn, [⟨"COIN", .mints spec!(v) spec!(to)⟩]⟩]⟩
#guard verdict C data == "ok"
def Owed : Contract := owed C data
def Rest : Contract := dropping 2 C data
theorem clause : clause? 2 C data = some spec!(total == \old(total) + v) := rfl
theorem caught : ¬ (⊨ᶠ spec[Owed]{ mint }) := by
  refute_at [(.ofName "to", .uint (uintOfNat 1)), (.ofName "v", .uint (uintOfNat 1))], funded, 1
theorem only : ⊢ spec[Rest]{ mint } := by sol_prove

end MintSupply

/-! ## 5. A fee disappears -/
namespace Fee

/-- Each transfer to another account loses `1`. -/
def C : Contract := contract!{
  uint total; mapping(address => uint) bal;
  function transfer(address to, uint v) public returns (bool) {
    require(v <= bal[msg.sender]);
    if (msg.sender != to) { bal[msg.sender] -= v; bal[to] += v - 1; }
    return true; }
}
#guard verdict C transfers == "ok"
def Owed : Contract := owed C transfers
def Rest : Contract := dropping 1 C transfers
theorem clause : clause? 1 C transfers =
    some spec!(msg.sender != to -> bal[msg.sender] == \old(bal[msg.sender]) - v &&
      bal[to] == \old(bal[to]) + v) := rfl
theorem caught : ¬ (⊨ᶠ spec[Owed]{ transfer }) := by
  refute_at [(.ofName "to", .uint (uintOfNat 2)), (.ofName "v", .uint (uintOfNat 1))], funded, 1
theorem only : ⊢ spec[Rest]{ transfer } := by sol_prove

end Fee

namespace Deposit

/-- The amount held at another contract's token grows, and no token is moved. The clause that the
two sides differ is met by the `require`. -/
def C : Contract := contract!{
  uint reserve; address asset;
  function deposit(uint v) external { require(msg.sender != address(this)); reserve += v; }
}
def data (t : ExtToken) : TokenData := ⟨[.ext t], [⟨"deposit", some .externalFn, [deposit]⟩]⟩
#guard verdict C (data usd) == "ok"
def Owed : Contract := owed C (data usd)
/-- The call the function owes; the body has none. -/
theorem call : ((data usd).specs C).map (·.calls) =
    [[⟨usd, true, spec!(msg.sender), spec!(v)⟩]] := rfl
theorem missed : ⊢ spec[Owed]{ deposit } := by sol_prove
#guard verdict C (data { usd with assumes := standard }) ==
  "deposit, token USD: this move needs the assumption noFeeOnTransfer on the token's line"

end Deposit

/-! ## 6. `false` is returned and the tokens move -/
namespace Quiet

def C : Contract := contract!{
  uint total; mapping(address => uint) bal;
  function transfer(address to, uint v) public returns (bool) {
    require(v <= bal[msg.sender]);
    bal[msg.sender] -= v; bal[to] += v; return false; }
}
#guard verdict C transfers == "ok"
def Owed : Contract := owed C transfers
theorem missed : ⊢ spec[Owed]{ transfer } := by sol_prove
def Failed : Contract := owing C "transfer"
  spec!(\result || bal[msg.sender] == \old(bal[msg.sender]))
theorem wrong : ¬ (⊨ᶠ spec[Failed]{ transfer }) := by
  refute_at [(.ofName "to", .uint (uintOfNat 2)), (.ofName "v", .uint (uintOfNat 1))], funded, 1

end Quiet

/-! ## 7. A function outside the specification changes balances -/
namespace Drain

def C : Contract := contract!{
  uint total; mapping(address => uint) bal;
  function drain(address a) external { bal[a] = 0; }
}
#guard verdict C ⟨[token], []⟩ == "function drain is not listed"

def listed : TokenData := ⟨[token], [⟨"drain", some .externalFn, []⟩]⟩
#guard verdict C listed == "ok"
def Owed : Contract := owed C listed
def Rest : Contract := dropping 0 C listed
theorem clause : clause? 0 C listed = some spec!(\forall uint a; bal[a] == \old(bal[a])) := rfl
theorem caught : ¬ (⊨ᶠ spec[Owed]{ drain }) := by
  refute_at [(.ofName "a", .uint (uintOfNat 1))], funded, 1
theorem only : ⊢ spec[Rest]{ drain } := by sol_prove

/-- `drain` is external, and the data says that no transaction can enter it. -/
def hidden : TokenData := ⟨[token], [⟨"drain", none, []⟩]⟩
#guard verdict C hidden == "ok"
/-- No function has an obligation. -/
theorem missed : hidden.specs C = [] := rfl
def Keeps : Contract := owing C "drain" spec!(bal[a] == \old(bal[a]))
theorem wrong : ¬ (⊨ᶠ spec[Keeps]{ drain }) := by
  refute_at [(.ofName "a", .uint (uintOfNat 1))], funded, 1

end Drain

open Lean Elab Command in
run_elab do
  for target in [``MintSelf.clause, ``MintSelf.caught, ``MintSelf.only, ``Third.clause,
      ``Third.caught, ``Third.only, ``Allowance.missed, ``Allowance.wrong, ``MintSupply.clause,
      ``MintSupply.caught, ``MintSupply.only, ``Fee.clause, ``Fee.caught, ``Fee.only,
      ``Deposit.call, ``Deposit.missed, ``Quiet.missed, ``Quiet.wrong, ``Drain.clause,
      ``Drain.caught, ``Drain.only, ``Drain.missed, ``Drain.wrong] do
    let dependencies ← collectAxioms target
    unless dependencies.all (fun name =>
        [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.HuntTokenSpec
