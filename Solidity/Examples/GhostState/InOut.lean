import Solidity.Calculus.GhostState.Rules
import Solidity.Calculus.Sum.Syntax
import Solidity.Calculus.SurfaceSpec
import Solidity.Examples.SumInvariants.Accounting

/-!
# Money in, money out: a ghost ledger over two functions

```solidity
contract InOut {
    uint balance;
    // ghost int paidIn; ghost int paidOut;
    function deposit(uint v) public {
        balance += v;
        // ghost paidIn := paidIn + v;
    }
    function withdraw(uint v) public {
        require(v <= balance);
        balance -= v;
        // ghost paidOut := paidOut + v;
    }
}
```

`withdraw(v)` reverts where `v` is larger than the balance (`withdraw_reverts`).
The contract stores one number and forgets how it came about.  The ghost
integers record it: both functions keep `balance == paidIn - paidOut`
(`deposit_keeps`, `withdraw_keeps`).  Erasing the ghost code gives the
contract's own functions (`erase_deposit`, `erase_withdraw`), so the result
holds of the contract without ghost code: after any finite sequence of calls
that return, from deployment, the balance is the sum of the deposits minus the
sum of the withdrawals (`reached_balance`), and the withdrawals never exceed
the deposits (`withdrawn_le`).  A `withdraw` that forgets its ghost assignment
erases to the same function and breaks the invariant (`forgetful_breaks`).
-/

namespace Solidity.Examples.GhostState.InOut

open Solidity.GhostState
open Solidity.MappingSum (Word readWord read_save After)
open Solidity.Examples.SumInvariants

/-- One stored balance, paid into and out of. -/
def InOut : Contract := contract!{
  uint balance;
  function deposit(uint v) public { balance += v; }
  function withdraw(uint v) public { require(v <= balance); balance -= v; }
}

/-- The contract's own call `deposit(v)`, `v` a parameter. -/
def plainDeposit : Prog InOut [.val .uint] [.val .uint] := sumCall[InOut]{ deposit }

/-- The contract's own call `withdraw(v)`. -/
def plainWithdraw : Prog InOut [.val .uint] [.val .uint] := sumCall[InOut]{ withdraw }

/-! ## The annotated programs -/

/-- The ghost fields: `ghost int paidIn; ghost int paidOut;`. -/
abbrev Fields : GCtx := [.int, .int]

/-- `paidIn` -/
abbrev paidIn {Δ : GCtx} : GVar Fields Δ .int := .field .here

/-- `paidOut` -/
abbrev paidOut {Δ : GCtx} : GVar Fields Δ .int := .field (.there .here)

/-- `balance == paidIn - paidOut` -/
abbrev inv {Γ : Ctx} {Δ : GCtx} : GSpec InOut Fields Γ Δ :=
  .eq (.toInt (.read (.val (.app2 .find (.app0 .storage) (.app0 (.root "balance" rfl))))))
    (.op .sub (.var paidIn) (.var paidOut))

/-- `balance += v;` -/
abbrev addV : Stmt InOut [.val .uint] [.val .uint] :=
  .opAssign .add rfl rfl (.root "balance" rfl) (.simple (.local .here))

/-- `v <= balance` -/
abbrev covered : Val InOut [.val .uint] .bool :=
  .binop .le rfl rfl (.simple (.local .here)) (.read (.root "balance" rfl))

/-- `balance -= v;` -/
abbrev subV : Stmt InOut [.val .uint] [.val .uint] :=
  .opAssign .sub rfl rfl (.root "balance" rfl) (.simple (.local .here))

/-- `x + v`, `x` a ghost integer and `v` the runtime parameter. -/
abbrev plusV (x : GVar Fields [] .int) : GExp (Read InOut [.val .uint]) Fields [] .int :=
  .op .add (.var x) (.toInt (.read (.val (.pvV .here))))

/-- A program of one annotated call `f(v)`. -/
abbrev callV (f : Name) (body : GProg InOut Fields [.val .uint] [] [.val .uint] []) :
    GProg InOut Fields [.val .uint] [] [.val .uint] [] :=
  gp{ (.call f (.snoc .nil .uint (.fresh "se" 1) (.simple (.local .here))) (.rets .nil) body) ;
    gp{ } }

/-- The call `deposit(v)`, its body annotated. -/
abbrev deposit : GProg InOut Fields [.val .uint] [] [.val .uint] [] :=
  callV "deposit" gp{ (.code addV) ; gp{ ghost paidIn := plusV paidIn ; gp{ } } }

/-- The call `withdraw(v)`, its body annotated. -/
abbrev withdraw : GProg InOut Fields [.val .uint] [] [.val .uint] [] :=
  callV "withdraw"
    gp{ (.code (.require covered)) ; gp{ (.code subV) ;
      gp{ ghost paidOut := plusV paidOut ; gp{ } } } }

/-- **The erasure of `deposit` is the contract's own function.** -/
theorem erase_deposit : deposit.erase = plainDeposit := rfl

/-- **The erasure of `withdraw` is the contract's own function.** -/
theorem erase_withdraw : withdraw.erase = plainWithdraw := rfl

/-! ## What the functions do -/

/-- The slot `balance`. -/
abbrev balanceAt : SRef InOut (.prim .uint) := .ofRoot "balance" rfl

/-- The ghost state that holds `i` in `paidIn` and `o` in `paidOut`. -/
abbrev ledger (i o : Int) : GSt Fields [] := ⟨(i, o, ()), ()⟩

/-- The invariant, as an equation on the runtime storage and the ghost state. -/
def Balanced {Δ : GCtx} (s : Storage InOut) (g : GSt Fields Δ) : Prop :=
  readWord s balanceAt = (g.fields.1 - g.fields.2.1 : Int)

/-- `inv` holds exactly where the storage and the ghost state balance. -/
theorem inv_sat {Γ : Ctx} {Δ : GCtx} (σ : State InOut Γ) (g : GSt Fields Δ) :
    (inv (Γ := Γ) (Δ := Δ)).sat σ g ↔ Balanced σ.storage g := by
  refine iff_of_eq (congrArg (· = (g.fields.1 - g.fields.2.1 : Int)) ?_)
  show toInt (p := .uint) (((σ.storage.find balanceAt).map SVal.view).getD (PrimTy.dflt .uint)) = _
  unfold readWord
  cases σ.storage.find balanceAt with
  | none => rfl
  | some x => cases x; rfl

/-- `R` of the storage and the ghost state a box run ends in. -/
private abbrev Ends {H : HTy} (R : Storage InOut → GSt Fields [] → Prop)
    (r : TRes (Out InOut H [.val .uint] × GSt Fields [])) : Prop :=
  Modality.box.afterRunTR (fun o => R o.1.st.storage o.2) r

variable {R : Storage InOut → GSt Fields [] → Prop} {σ : State InOut [.val .uint]}
  {g : GSt Fields []}

/-- A runtime statement that cannot panic, by its `After` rule. -/
private theorem code_ends {s : Stmt InOut [.val .uint] [.val .uint]}
    {P : GProg InOut Fields [.val .uint] [] [.val .uint] []} (hs : (s.runR σ).NoPanic)
    (h : After σ s.runR fun τ => Ends R (P.run τ g)) :
    Ends R ((GProg.stmt (.code s) P).run σ g) := by
  refine (Modality.afterRunTR_bind_iff ..).mpr ((afterRunTR_map ..).mpr ?_)
  cases hr : s.runR σ with
  | error e => exact ⟨trivial, hr ▸ hs⟩
  | ok o =>
    exact ⟨(Modality.afterRunTR_bind_iff ..).mpr ((Modality.afterRunTR_congr_iff _ _ _ _ fun _ =>
      ⟨fun h => ⟨h, nofun⟩, And.left⟩).mp (h o hr)), nofun⟩

/-- A call `f(v)` ends in the storage and the ghost fields its body leaves. -/
private theorem call_ends {f : Name} {body : GProg InOut Fields [.val .uint] [] [.val .uint] []}
    (h : Ends R (body.run (σ.withEnv (σ.env.1, ())) g)) : Ends R ((callV f body).run σ g) := by
  show Ends R ((body.run (σ.withEnv (σ.env.1, ())) g >>= _) >>= _)
  refine (Modality.afterRunTR_bind_iff ..).mpr ((Modality.afterRunTR_bind_iff ..).mpr ?_)
  exact (Modality.afterRunTR_congr_iff _ _ _ _ fun _ =>
    ⟨fun h => ⟨⟨h, nofun⟩, nofun⟩, fun h => h.1.1⟩).mp h

/-- Where `deposit(v)` returns it has added `v` to `balance` and to `paidIn`. -/
private theorem deposit_ends (h : ∀ t, readWord t balanceAt =
      readWord σ.storage balanceAt + σ.env.1.val →
      R t (ledger (g.fields.1 + σ.env.1.val) g.fields.2.1)) : Ends R (deposit.run σ g) := by
  refine call_ends (code_ends (Stmt.run_noPanic addV rfl _) (Operations.rootOp fun w t hw hs => ?_))
  rw [run_ghost]
  exact ⟨h t ((read_save hs).trans (Accounting.checked hw)), nofun⟩

/-- Where `withdraw(v)` returns it has taken `v` from `balance` and added it to `paidOut`. -/
private theorem withdraw_ends (h : ∀ t, readWord t balanceAt =
      readWord σ.storage balanceAt - σ.env.1.val →
      R t (ledger g.fields.1 (g.fields.2.1 + σ.env.1.val))) : Ends R (withdraw.run σ g) := by
  refine call_ends (code_ends (Stmt.run_noPanic (.require covered) rfl _) fun o ho => ?_)
  obtain ⟨b, _, ho⟩ := tbind_ok_inv ho
  split at ho <;> cases ho
  refine code_ends (Stmt.run_noPanic subV rfl _) (Operations.rootOp fun w t hw hs => ?_)
  rw [run_ghost]
  exact ⟨h t ((read_save hs).trans (Accounting.checked hw)), nofun⟩

/-! ## The invariant -/

/-- The box of `inv`, read in the storage and the ghost state the run ends in. -/
private theorem after_inv {P : GProg InOut Fields [.val .uint] [] [.val .uint] []} :
    (dl{ ghostRun[.box] P ; inv }).sat σ g ↔ Ends Balanced (P.run σ g) :=
  Modality.afterRunTR_congr_iff _ _ _ _ fun _ => inv_sat _ _

private theorem paid_in {b b' i o v : Int} (h : b = i - o) (h' : b' = b + v) :
    b' = i + v - o := by omega

private theorem paid_out {b b' i o v : Int} (h : b = i - o) (h' : b' = b - v) :
    b' = i - (o + v) := by omega

/-- **`deposit` keeps the ghost invariant**, from every runtime and every
ghost state: a run that returns ends in it, and none panics. -/
theorem deposit_keeps (σ : State InOut [.val .uint]) (g : GSt Fields []) :
    (GSpec.imp inv dl{ ghostRun[.box] deposit ; inv }).sat σ g := fun hi =>
  after_inv.mpr <| deposit_ends (R := Balanced) fun _ ht => paid_in ((inv_sat σ g).mp hi) ht

/-- **`withdraw` keeps the ghost invariant**, in the same sense. -/
theorem withdraw_keeps (σ : State InOut [.val .uint]) (g : GSt Fields []) :
    (GSpec.imp inv dl{ ghostRun[.box] withdraw ; inv }).sat σ g := fun hi =>
  after_inv.mpr <| withdraw_ends (R := Balanced) fun _ ht => paid_out ((inv_sat σ g).mp hi) ht

/-- The state a function body starts in: the argument alone in scope. -/
private abbrev inner (σ : State InOut [.val .uint]) : State InOut [.val .uint] :=
  σ.withEnv (σ.env.1, ())

/-- **`withdraw(v)` reverts where `v` is larger than the balance.** -/
theorem withdraw_reverts (h : readWord σ.storage balanceAt < σ.env.1.val) :
    Prog.run σ plainWithdraw = .error .revert := by
  have hb : covered.evalT (inner σ) = .ok false ∨
      covered.evalT (inner σ) = .error .revert := by
    have hc : covered.evalT (inner σ) =
        ((TRes.ofOpt (σ.storage.find balanceAt) >>= fun v => pure v.view) >>= fun x : Word =>
          TRes.ofOpt (some (show PrimTy.bool.Denote from decide (σ.env.1.val ≤ x.val)))) := rfl
    rw [hc]
    unfold readWord at h
    cases hx : σ.storage.find balanceAt with
    | none => exact .inr rfl
    | some x =>
      cases x with
      | prim x =>
        rw [hx] at h
        exact .inl (congrArg Except.ok (decide_eq_false (Int.not_le.mpr h)))
  have hr : TRun.require covered (inner σ) = .error .revert := by
    unfold TRun.require
    rcases hb with hb | hb <;> rw [hb] <;> rfl
  have hs : Prog.run (inner σ) (.cons (.require covered) (.cons subV .nil)) =
      .error .revert := by
    show TRun.seq (TRun.require covered) _ (inner σ) = _
    unfold TRun.seq; rw [hr]
  show TRun.seq (Stmt.runR (.call "withdraw" (.snoc .nil .uint (.fresh "se" 1)
    (.simple (.local .here))) (.rets .nil) (.cons (.require covered) (.cons subV .nil))))
    TRun.nil σ = _
  unfold TRun.seq
  rw [show Stmt.runR _ σ = .error .revert by
    show (Prog.run (inner σ) (.cons (.require covered) (.cons subV .nil)) >>= _ : TRes _) = _
    rw [hs]; rfl]

/-! ## The contract without ghost code -/

/-- The storages the contract reaches, with the amounts deposited and the
amounts withdrawn, each latest first: deployed, then any calls of the two
functions that return, each from any sender, with any amount. -/
inductive Reached : Storage InOut → List Int → List Int → Prop where
  | deployed : Reached (Storage.init InOut) [] []
  | deposit {σ : State InOut [.val .uint]} {ins outs : List Int} (h : Reached σ.storage ins outs)
      {o : Out InOut σ.H [.val .uint]} (hr : Prog.run σ plainDeposit = .ok o) :
      Reached o.st.storage (σ.env.1.val :: ins) outs
  | withdraw {σ : State InOut [.val .uint]} {ins outs : List Int} (h : Reached σ.storage ins outs)
      {o : Out InOut σ.H [.val .uint]} (hr : Prog.run σ plainWithdraw = .ok o) :
      Reached o.st.storage ins (σ.env.1.val :: outs)

/-- What the box says of an annotated run, at a run of its erasure that returns. -/
private theorem ends_erased {P : GProg InOut Fields [.val .uint] [] [.val .uint] []}
    {o : Out InOut σ.H [.val .uint]} (h : Ends R (P.run σ g))
    (hr : Prog.run σ P.erase = .ok o) : ∃ g', P.run σ g = .ok (o, g') ∧ R o.st.storage g' := by
  have he := (P.run_erase σ g).trans hr
  cases hp : P.run σ g with
  | error e => rw [hp] at he; exact nomatch he
  | ok p =>
    rw [hp] at he h
    cases he
    exact ⟨p.2, rfl, h.1⟩

/-- **The balance is the sum of the deposits minus the sum of the
withdrawals**: a statement about the contract's own runs, proved with the
ghost ledger, which holds just those two sums. -/
theorem reached_balance {s : Storage InOut} {ins outs : List Int} (h : Reached s ins outs) :
    readWord s balanceAt = ins.sum - outs.sum := by
  induction h with
  | deployed => rfl
  | @deposit σ ins outs _ o hr ih =>
    have hi := deposit_keeps σ (ledger ins.sum outs.sum) ((inv_sat ..).mpr ih)
    obtain ⟨g', hg, rfl⟩ := ends_erased (g := ledger ins.sum outs.sum)
      (R := fun _ g' => g' = ledger (ins.sum + σ.env.1.val) outs.sum)
      (deposit_ends fun _ _ => rfl) hr
    have hi := after_inv.mp hi
    rw [hg] at hi
    simpa [Int.add_comm, Balanced] using hi.1
  | @withdraw σ ins outs _ o hr ih =>
    have hi := withdraw_keeps σ (ledger ins.sum outs.sum) ((inv_sat ..).mpr ih)
    obtain ⟨g', hg, rfl⟩ := ends_erased (g := ledger ins.sum outs.sum)
      (R := fun _ g' => g' = ledger ins.sum (outs.sum + σ.env.1.val))
      (withdraw_ends fun _ _ => rfl) hr
    have hi := after_inv.mp hi
    rw [hg] at hi
    simpa [Int.add_comm, Balanced] using hi.1

/-- **The withdrawals never exceed the deposits.** -/
theorem withdrawn_le {s : Storage InOut} {ins outs : List Int} (h : Reached s ins outs) :
    outs.sum ≤ ins.sum := by
  have := reached_balance h
  have := (MappingSum.bounds s balanceAt).1
  omega

/-! ## Control: a forgotten ghost assignment -/

/-- `withdraw(v)` without `ghost paidOut := paidOut + v;`. -/
abbrev forgetful : GProg InOut Fields [.val .uint] [] [.val .uint] [] :=
  callV "withdraw" gp{ (.code (.require covered)) ; gp{ (.code subV) ; gp{ } } }

/-- It is the same function of the contract. -/
theorem erase_forgetful : forgetful.erase = plainWithdraw := rfl

/-- A call with the amount `v` from the storage `s`. -/
def entry (s : Storage InOut) (v : Word) : State InOut [.val .uint] :=
  ((State.init InOut).withStorage s).push (t := .val .uint) v

/-- The storage `deposit(5)` leaves, from deployment. -/
def five : Storage InOut :=
  match Prog.run (entry (Storage.init InOut) ⟨5, rfl⟩) plainDeposit with
  | .ok o => o.st.storage
  | .error _ => Storage.init InOut

/-- `five` is reached by that one deposit. -/
theorem five_reached : Reached five [5] [] := by
  have h : ∃ o, Prog.run (entry (Storage.init InOut) ⟨5, rfl⟩) plainDeposit = .ok o := ⟨_, rfl⟩
  obtain ⟨o, h⟩ := h
  unfold five
  rw [h]
  exact Reached.deposit (σ := entry (Storage.init InOut) ⟨5, rfl⟩) .deployed h

/-- The annotated `deposit(5)`, from deployment with both ghost integers `0`, ends in the
storage `five` with `paidIn == 5` and `paidOut == 0`. -/
theorem five_ledger : ∃ o,
    deposit.run (entry (Storage.init InOut) ⟨5, rfl⟩) (ledger 0 0) = .ok o ∧
      o.1.st.storage = five ∧ o.2 = ledger 5 0 := ⟨_, rfl, rfl, rfl⟩

/-- `withdraw(3)` at a balance of `5`. -/
def takeThree : State InOut [.val .uint] := entry five ⟨3, rfl⟩

/-- Calls of both functions do return: `deposit(5); withdraw(3);` leaves `2`. -/
example : ∃ s, Reached s [5] [3] ∧ readWord s balanceAt = 2 := by
  have h : ∃ o, Prog.run takeThree plainWithdraw = .ok o := ⟨_, rfl⟩
  obtain ⟨o, h⟩ := h
  have hr := Reached.withdraw (σ := takeThree) five_reached h
  exact ⟨_, hr, reached_balance hr⟩

/-- **Without the ghost assignment the invariant breaks**: `withdraw(3)`, from
the storage and the ghost state that `deposit(5)` leaves (`five_ledger`), returns with
`balance == 2`, `paidIn == 5` and `paidOut == 0`. -/
theorem forgetful_breaks : inv.sat takeThree (ledger 5 0) ∧
    ∃ o, forgetful.run takeThree (ledger 5 0) = .ok o ∧
      readWord o.1.st.storage balanceAt = 2 ∧ o.2 = ledger 5 0 ∧ ¬ inv.sat o.1.st o.2 := by
  refine ⟨(inv_sat ..).mpr (reached_balance five_reached), ?_⟩
  refine ⟨_, rfl, by rfl, by rfl, fun h => ?_⟩
  exact absurd (show (2 : Int) = 5 - 0 from (inv_sat ..).mp h) (by decide)

/-- So the statement `withdraw_keeps` proves is false of it. -/
theorem forgetful_not_keeps :
    ¬ (GSpec.imp inv dl{ ghostRun[.box] forgetful ; inv }).sat takeThree (ledger 5 0) := by
  obtain ⟨hi, o, hr, _, _, hn⟩ := forgetful_breaks
  intro h
  have h : Modality.box.afterRunTR _ _ := h hi
  rw [hr] at h
  exact hn h.1

/-! ## Axioms -/

/-- info: 'Solidity.Examples.GhostState.InOut.erase_deposit' depends on axioms: [propext] -/
#guard_msgs in #print axioms erase_deposit
/-- info: 'Solidity.Examples.GhostState.InOut.erase_withdraw' depends on axioms: [propext] -/
#guard_msgs in #print axioms erase_withdraw
/-- info: 'Solidity.Examples.GhostState.InOut.deposit_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms deposit_keeps
/-- info: 'Solidity.Examples.GhostState.InOut.withdraw_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms withdraw_keeps
/-- info: 'Solidity.Examples.GhostState.InOut.withdraw_reverts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms withdraw_reverts
/-- info: 'Solidity.Examples.GhostState.InOut.reached_balance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reached_balance
/-- info: 'Solidity.Examples.GhostState.InOut.withdrawn_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms withdrawn_le
/-- info: 'Solidity.Examples.GhostState.InOut.forgetful_breaks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms forgetful_breaks
/-- info: 'Solidity.Examples.GhostState.InOut.forgetful_not_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms forgetful_not_keeps

end Solidity.Examples.GhostState.InOut
