import Solidity.Examples.Benchmark.SolkeyBench.SimpleAuction
import Solidity.Calculus.CallbackDerive
import Solidity.Examples.Tactics.Callback

/-!
# `SimpleAuction`: the state variable `ended`

`ended` is a `bool`.  `{ old := storage }` is the entry snapshot and
`{ storage := old } φ` reads `φ` in it (`\old(φ)`).  A box speaks of
successful runs only.

| function | transition of `ended` |
|---|---|
| `bid` | unchanged |
| `withdraw` | unchanged |
| `auctionEnd` | `false -> true` |
| `auctionEnd`, from `true` | no successful run |

**The payments.**  `auctionEnd` writes `ended`, then `transfer`s; `withdraw`
`send`s in the middle of its run; `bid` pays nobody.  Under `⊢` (and
`transferSemantics:noCallback`, 2300 gas) a payment moves the ledger and the
contract's funds and keeps its storage (`State.pay`), so the table needs no
premise.  Under `withCallback I` the callee may leave any storage in which `I`
holds: `auctionEnd` then needs `endedKept`, which holds, and `withdraw` also
`openKept`, which a re-entrant `auctionEnd()` breaks (`withdraw_reentered`).

The clauses over the ledger and `pendingReturns` (`bid_obligation`,
`withdraw_obligation`, `auctionEnd_obligation`) stay unknown.
-/

namespace Solidity.Examples.Benchmark.MachineSpec.SimpleAuctionTransitions

open Solidity.Examples.Benchmark.SolkeyBench.SimpleAuction
open Solidity.Examples.Tactics.Callback (execOfRun)

local instance : InContract := ⟨SimpleAuction⟩

open scoped Scoped

/-- `bid()` leaves `ended` unchanged. -/
theorem bid_keeps_ended :
    ⊢ dl!{ { old := storage } [ bid(); ] find(storage, ended) = find(old, ended) } := by sol_prove

/-- `withdraw()` leaves `ended` unchanged. -/
theorem withdraw_keeps_ended :
    ⊢ dl!{ { old := storage } [ bool r = withdraw(); ]
      find(storage, ended) = find(old, ended) } := by sol_prove

/-- `auctionEnd()`: `false -> true`. -/
theorem auctionEnd_transition :
    ⊢ dl!{ { old := storage } [ auctionEnd(); ]
      ({ storage := old } ended == false ∧ ended == true) } := by sol_prove

/-- `auctionEnd()` does not succeed once `ended`. -/
theorem auctionEnd_ended : ⊢ dl!{ ended == true → [ auctionEnd(); ] false } := by sol_prove

/-! ## With callbacks -/

/-- A callee that finds the auction ended leaves it ended: no function writes
`false`. -/
def endedKept : Invariant SimpleAuction := ⟨dl!{ ended == true }, rfl⟩

/-- A callee that finds the auction open leaves it open.  A re-entrant
`auctionEnd()` breaks it. -/
def openKept : Invariant SimpleAuction := ⟨dl!{ ended == false }, rfl⟩

/-- `auctionEnd()` with callbacks: `false -> true`.  `endedKept` is used at
`beneficiary.transfer(highestBid)`. -/
theorem auctionEnd_withCallback :
    ValidT (.withCallback endedKept) dl!{ { old := storage } [ auctionEnd(); ]
      ({ storage := old } ended == false ∧ ended == true) } := by sol_prove

/-- `withdraw()` with callbacks keeps an ended auction ended.  `endedKept` is
used at `msg.sender.send(amount)`. -/
theorem withdraw_ended_withCallback :
    ValidT (.withCallback endedKept) dl!{ ended == true →
      [ bool r = withdraw(); ] ended == true } := by sol_prove

/-- `withdraw()` with callbacks keeps an open auction open, provided the
caller's callback does.  `openKept` is used at `msg.sender.send(amount)`. -/
theorem withdraw_open_withCallback :
    ValidT (.withCallback openKept) dl!{ ended == false →
      [ bool r = withdraw(); ] ended == false } := by sol_prove

/-! ## `openKept` is needed: `auctionEnd()` during `withdraw()` -/

/-- The word `n`. -/
def u (n : Nat) (h : PrimTy.uint.inRange n = true := by decide) : PrimTy.uint.Denote := ⟨n, h⟩

/-- Account `1` calls a contract that holds `2` and owes it `owed`; the
auction's time is over and every other variable is zero. -/
def owing (owed : PrimTy.uint.Denote) (ended : Bool) : State SimpleAuction [] :=
  { storage := .cons (.prim (u 0)) (.cons (.prim (u 0)) (.cons (.prim (u 0)) (.cons (.prim (u 0))
      (.cons (.map (.cons (u 1) (.prim owed) .nil) (.prim (u 0)))
        (.cons (.prim ended) (.cons (.prim (u 0)) .nil))))))
    H := [], heap := Heap.empty, env := (), selfBalance := u 2, tx := { msgSender := u 1 } }

/-- The re-entrant call: in the storage at the `send` (nothing owed any more,
the auction open) `auctionEnd()` succeeds and ends the auction. -/
theorem auctionEnd_reenters :
    ∃ o, Prog.run (owing (u 0) false) (sol{ auctionEnd(); } : Prog _ [] []) = .ok o ∧
      o.st.storage = (owing (u 0) true).storage :=
  ⟨_, rfl, rfl⟩

/-- Two successful runs in sequence. -/
private theorem consOk {C : Contract} {J : StateInv C} {Γ Γ₁ Γ₂ : Ctx} {σ : State C Γ}
    {s : Stmt C Γ Γ₁} {P : Prog C Γ₁ Γ₂} {o₁ : Out C σ.H Γ₁} {o₂ : Out C o₁.st.H Γ₂}
    (h₁ : ExecS J σ s (.ok o₁)) (h₂ : ExecP J o₁.st P (.ok o₂)) :
    ExecP J σ (.cons s P) (.ok (Out.cat o₁ o₂)) := .cons h₁ h₂

/-- A payment the contract can make succeeds. -/
private theorem transferOk {C : Contract} {Γ : Ctx} {σ : State C Γ} {r a : Val C Γ .uint}
    {x y : PrimTy.uint.Denote} (hr : r.evalT σ = .ok x) (ha : a.evalT σ = .ok y)
    (hp : σ.canPay x y = true) :
    TRun.transfer r a σ = .ok ⟨σ.pay x y.1, List.prefix_refl _⟩ := by
  simp only [TRun.transfer, hr, ha, hp, bind, Except.bind, if_true, pure, Except.pure]

local macro "whnf_rfl" : tactic => `(tactic| with_unfolding_all rfl)

/-- **Counterexample**: with a callee that keeps nothing, `withdraw()` entered
with the auction open may end with it ended: the callback leaves the storage
of `auctionEnd_reenters`. -/
theorem withdraw_reentered :
    ¬ ValidT (.withCallback .top) dl!{ ended == false →
      [ bool r = withdraw(); ] ended == false } := by
  intro h
  have H := h (owing (u 2) false) (by with_unfolding_all exact rfl)
  have K := fun o (r : ExecP _ _ _ (.ok o)) => H _ r _ ExecF.nil
  apply (fun a b c => c (a b) : ∀ {p q : Prop}, (p → q) → p → ¬ q → False) (K _)
  · apply consOk (execOfRun rfl (by whnf_rfl))
    apply consOk (h₂ := .nil)
    apply ExecS.callBody (o := .ok _) rfl
    apply consOk (execOfRun rfl (by whnf_rfl))
    apply consOk (h₂ := .nil)
    apply ExecS.iteThen (o := .ok _) (by whnf_rfl)
    iterate 2 apply consOk (execOfRun rfl (by whnf_rfl))
    apply consOk (ExecS.sendResume (st := (owing (u 0) true).storage) (nt := []) (sb := u 0) rfl
      (transferOk (x := u 1) (y := u 2) (by whnf_rfl) (by whnf_rfl) (by whnf_rfl))
      (by exact trivial) (by exact trivial))
    apply consOk (h₂ := .nil)
    apply ExecS.iteElse (o := .ok _) (by whnf_rfl)
    apply consOk (execOfRun rfl (by whnf_rfl)) .nil
  · simp only [COut.after, holdsC, holds]
    with_unfolding_all decide

/-- Every fact above, for one axiom pin. -/
def facts :=
  And.intro bid_keeps_ended <| And.intro withdraw_keeps_ended <| And.intro auctionEnd_transition <|
  And.intro auctionEnd_ended <| And.intro auctionEnd_withCallback <|
  And.intro withdraw_ended_withCallback <| And.intro withdraw_open_withCallback <|
  And.intro auctionEnd_reenters withdraw_reentered

/--
info: 'Solidity.Examples.Benchmark.MachineSpec.SimpleAuctionTransitions.facts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms facts

end Solidity.Examples.Benchmark.MachineSpec.SimpleAuctionTransitions
