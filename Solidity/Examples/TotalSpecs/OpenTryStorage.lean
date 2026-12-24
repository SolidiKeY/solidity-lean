import Solidity.Calculus.FunContract
import Solidity.Examples.SolkeyOpen.SolcPayments
import Solidity.Semantics.TryConditions
import Solidity.Taclets.Loops.LoopRun

/-!
# Three open `try` calls that write storage

`trySuccessRunsCallee`, `trySuccessKeepsStorageUnsound` and `tryMultipleCatchClausesSuccess` of
`Examples/SolkeyOpen/SolcPayments.lean` each `require(p == 0x…DeaDBeef)`, write `ix` and then
`try SolcPayments(payable(p)).setIx()`, where `setIx` is `ix = 42;`.  All three obligations are
false, and here they are refuted (`…_refuted`), each at a state where the call succeeds:

* `trySuccessRunsCallee_obligation` at `foreign`: `p != this`, so `ix` stays `0` and
  `assert(r == 42)` fails;
* `trySuccessKeepsStorageUnsound_obligation` at `itself`: `p == this`, so `setIx` writes `42` and
  `assert(r == 0)` fails;
* `tryMultipleCatchClausesSuccess_obligation` at `foreign`: `p != this`, so `ix` stays `1` and
  `assert(r == 42)` fails.

The positive half is `…_self` and `…_foreign`, derived in the calculus, and the exact split is
`…_iff`: in every state and for every `p`, when no assert fails.  `split_of_success` reads it on a
successful call.  These are box statements, as the obligations are: a run that reverts fails no
assert.  That the functions return is shown by example, at the two witness states only.

**What this decides.** The model without callbacks, not the EVM. A `try` on the contract's own
address runs the callee; a `try` on another address takes the answer the state records for the
call, reverts where it records none, and keeps the caller's storage, whatever code is there. So
the verdicts say nothing of a callee that calls back into the contract, of an address without
code, or of gas.
-/

namespace Solidity.Examples.TotalSpecs.OpenTryStorage

open SolkeyOpen.SolcPayments Tools Semantics
open Taclets.LoopRun (run_cons_error)

local instance : InContract := ⟨SolcPayments⟩
open scoped Scoped

/-! ## A `try` without returned values, at the box -/

section Run

variable {C : Contract} {Γ Γ' Γ'' : Ctx}

/-- A call and nothing after it, at the box: the body, entered as the call enters it, does not
panic. -/
theorem box_call_iff {ps rs Γf : Ctx} (σ : State C Γ) (f : Name) (args : Args C Γ ps)
    (ret : CallRet Γ rs Γ') (body : Prog C (rs ++ ps) Γf) {a : TEnv C σ.H ps}
    (ha : args.evalT σ = .ok a) :
    holds σ (.modal .box (.cons (.call f args ret body) .nil) .nil .tt) ↔
      Prog.run (ret.enterT (σ.withEnv a)).st body ≠ .error .panic := by
  have e : Prog.runFrames σ (.cons (.call f args ret body) .nil) .nil =
      (TRun.callFrom ret body.ext body.runR σ (ret.enterT (σ.withEnv a))).map (·.st) := by
    show (TRun.seq (TRun.call args ret body.ext body.runR) TRun.nil σ >>= _) = _
    unfold TRun.seq
    rw [TRun.call_eq, ha]
    show (match TRun.callFrom ret body.ext body.runR σ (ret.enterT (σ.withEnv a)) with
      | .ok _ => _ | .error _ => _) >>= _ = _
    cases TRun.callFrom ret body.ext body.runR σ (ret.enterT (σ.withEnv a)) <;> rfl
  show Modality.afterRunTR _ _ (Prog.runFrames σ _ _) ↔ _
  rw [e]
  unfold TRun.callFrom
  show _ ↔ body.runR _ ≠ _
  cases body.runR (ret.enterT (σ.withEnv a)).st with
  | ok o => exact ⟨fun _ => nofun, fun _ => ⟨trivial, nofun⟩⟩
  | error e =>
    exact ⟨fun h he => h.2 (by cases he; rfl), fun h => ⟨trivial, fun he => h (by cases he; rfl)⟩⟩

/-- A statement that returns: the rest decides whether the program panics. -/
theorem run_cons_ne_panic_iff {σ : State C Γ} {s : Stmt C Γ Γ'} {P : Prog C Γ' Γ''} {o : Out C σ.H Γ'}
    (h : Stmt.run σ s = .ok o) :
    Prog.run σ (.cons s P) ≠ .error .panic ↔ Prog.run o.st P ≠ .error .panic := by
  rw [Prog.run_cons_ok h]
  cases Prog.run o.st P with
  | ok _ => exact ⟨fun _ => nofun, fun _ => nofun⟩
  | error e => exact not_congr ⟨fun h => by cases h; rfl, fun h => by cases h; rfl⟩

/-- The clause `P` a `try` selects, its locals popped by `x`, then the rest: no panic. -/
def ClauseSafe (σ : State C Γ) (P : Prog C Γ Γ') (x : Ext Γ Γ') (rest : Prog C Γ Γ'') : Prop :=
  match Prog.run σ P with
  | .ok o => Prog.run (o.st.drop x) rest ≠ .error .panic
  | .error e => e ≠ .panic

/-- A statement that runs as the clause `P` does. -/
theorem clause_iff {σ : State C Γ} {s : Stmt C Γ Γ} (P : Prog C Γ Γ') (x : Ext Γ Γ')
    (rest : Prog C Γ Γ'')
    (h : Stmt.run σ s = (Prog.run σ P).map fun o => ⟨o.st.drop x, o.ext⟩) :
    Prog.run σ (.cons s rest) ≠ .error .panic ↔ ClauseSafe σ P x rest := by
  unfold ClauseSafe
  cases hP : Prog.run σ P with
  | ok o => exact run_cons_ne_panic_iff (h.trans (by rw [hP]; rfl))
  | error e =>
    rw [run_cons_error (h.trans (by rw [hP]; rfl))]
    exact not_congr ⟨fun h => by cases h; rfl, fun h => by cases h; rfl⟩

/-- **Another address**: the answer recorded for the call (`TTx.ext`) selects the clause, which
starts from the caller's own state; no answer reverts.  Where the success block and then the
rest panic, and no `catch` and then the rest does, the program panics exactly on a success. -/
theorem foreign_try_iff {Γ₁ Γ₂ Γ₃ Γ₄ ps Γf : Ctx} (call : ExtCall C Γ)
    (ok : Prog C Γ Γ₁) (err : Prog C Γ Γ₂) (pnc : Prog C Γ Γ₃) (other : Prog C Γ Γ₄)
    (sargs : Args C Γ ps) (sbody : Prog C ps Γf) (rest : Prog C Γ Γ'') (σ : State C Γ)
    (hz : (call.addr.evalT σ).1 ≠ 0) (hs : (call.addr.evalT σ).1 ≠ σ.tx.selfAddress.1)
    (hok : ¬ ClauseSafe σ ok ((Ext.append Γ []).trans ok.ext) rest)
    (herr : ClauseSafe σ err err.ext rest)
    (hpnc : ClauseSafe σ pnc ((Ext.append Γ []).trans pnc.ext) rest)
    (hother : ClauseSafe σ other other.ext rest) :
    Prog.run σ (.cons (.tryCall (ρ := []) (κ := []) call .nil ok err .none pnc other sargs sbody
        true) rest) ≠ .error .panic ↔
      ¬ ∃ vs, lookupBy (call.keyT σ) σ.tx.ext = some (.ok vs) := by
  have e : ∀ r, TRun.tryCondition call .nil ok err .none pnc other sargs sbody true σ r →
      Stmt.run σ (.tryCall (ρ := []) (κ := []) call .nil ok err .none pnc other sargs sbody true) =
        r :=
    fun r => (TRun.tryCall_eq_iff call .nil ok err .none pnc other sargs sbody true σ r).2
  unfold TRun.tryCondition at e
  simp only [hz, hs, decide_false, Bool.and_false, Bool.false_eq_true, if_false] at e
  cases ho : lookupBy (call.keyT σ) σ.tx.ext with
  | none =>
    rw [ho] at e
    rw [run_cons_error (e _ rfl)]
    exact iff_of_true nofun nofun
  | some r =>
    rw [ho] at e
    cases r with
    | ok vs => exact (clause_iff ok _ rest (e _ rfl)).trans (iff_of_false hok fun h => h ⟨vs, rfl⟩)
    | error _ => exact (clause_iff err _ rest (e _ rfl)).trans (iff_of_true herr nofun)
    | panic _ => exact (clause_iff pnc _ rest (e _ rfl)).trans (iff_of_true hpnc nofun)
    | other _ => exact (clause_iff other _ rest (e _ rfl)).trans (iff_of_true hother nofun)

/-- **The contract itself**: the callee runs, and the success block starts from the
state it leaves. -/
theorem self_try_iff {Γ₁ Γ₂ Γ₃ Γ₄ ps Γf : Ctx} (call : ExtCall C Γ)
    (ok : Prog C Γ Γ₁) (err : Prog C Γ Γ₂) (pnc : Prog C Γ Γ₃) (other : Prog C Γ Γ₄)
    (sargs : Args C Γ ps) (sbody : Prog C ps Γf) (rest : Prog C Γ Γ'') (σ : State C Γ)
    {o : Out C σ.H Γ} (hz : (call.addr.evalT σ).1 ≠ 0)
    (hs : (call.addr.evalT σ).1 = σ.tx.selfAddress.1)
    (hc : TRun.call (rs := []) sargs (.rets Binders.nil.toRet) sbody.ext sbody.runR σ = .ok o) :
    Prog.run σ (.cons (.tryCall (ρ := []) (κ := []) call .nil ok err .none pnc other sargs sbody
        true) rest) ≠ .error .panic ↔ ClauseSafe o.st ok ((Ext.append Γ []).trans ok.ext) rest := by
  have e : Stmt.run σ (.tryCall (ρ := []) (κ := []) call .nil ok err .none pnc other sargs sbody
      true) =
      (Prog.run o.st ok).map fun o' =>
        ⟨o'.st.drop ((Ext.append Γ []).trans ok.ext), o.ext.trans o'.ext⟩ := by
    refine (TRun.tryCall_eq_iff call .nil ok err .none pnc other sargs sbody true σ _).2 ?_
    unfold TRun.tryCondition
    rw [if_neg hz, if_pos (by rw [Bool.true_and]; exact decide_eq_true hs), hc]
  unfold ClauseSafe
  cases hP : Prog.run o.st ok with
  | ok o' => exact run_cons_ne_panic_iff (e.trans (by rw [hP]; rfl))
  | error x =>
    rw [run_cons_error (e.trans (by rw [hP]; rfl))]
    exact not_congr ⟨fun h => by cases h; rfl, fun h => by cases h; rfl⟩

/-- What a modality says with a postcondition, it says with `true`. -/
theorem holds_true {m : Modality} {Γ₀ : Ctx} {σ : State C Γ} {P : Prog C Γ Γ'} {κ : Frames C Γ' Γ₀}
    {φ : Fml C Γ₀} (h : holds σ (.modal m P κ φ)) : holds σ (.modal m P κ .tt) :=
  Modality.afterRunTR_imp h fun _ _ => trivial

end Run

/-! ## The states -/

/-- `0x00000000000000000000000000000000DeaDBeef`, the address each `require` asks for. -/
abbrev callee : PrimTy.uint.Denote := PrimTy.ofIntD .uint 0xDeaDBeef

/-- The state `σ` records a successful answer to `SolcPayments(callee).setIx()`. -/
def Answers (σ : State SolcPayments []) : Prop :=
  ∃ vs, lookupBy (⟨callee, "setIx", []⟩ : ExtKey) σ.tx.ext = some (.ok vs)

/-- `σ` with the parameter `p`. -/
abbrev atArg (σ : State SolcPayments []) (p : PrimTy.uint.Denote) : State SolcPayments [.val .uint] :=
  σ.push (t := .val .uint) p

/-- The initial storage, the contract deployed at `self`, the answers `ext`. -/
def stateAt (self : PrimTy.uint.Denote) (ext : List (ExtKey × ExtResult)) : State SolcPayments [] :=
  { State.init SolcPayments with tx := { selfAddress := self, ext := ext } }

/-- **Witness**, `p != this`: the contract at address `1`, the callee at `0xDeaDBeef` succeeding. -/
def foreign : State SolcPayments [] :=
  stateAt (PrimTy.ofIntD .uint 1) [(⟨callee, "setIx", []⟩, .ok [])]

/-- **Witness**, `p == this`: the contract itself at `0xDeaDBeef`. -/
def itself : State SolcPayments [] := stateAt callee []

/-- `¬ ⊢ φ` from a state where `φ`, its parameter `p` bound to `callee`, evaluates to false: the
certificate and the soundness theorem of `sol_refute`. -/
private theorem refuted {φ : Fml SolcPayments []} (σ : State SolcPayments [])
    (h : Fml.eval3Peel (poolDom []) [(.ofName "p", .uint callee)] σ φ = .ff) : ¬ (⊢ φ) :=
  Proves.not_of_not_valid (Fml.not_valid_of_eval3Peel _ σ h)

/-! ## The verdicts -/

/-- `trySuccessRunsCallee`: **refuted** at `foreign`.  The callee succeeds, the caller keeps
`ix == 0`, and `assert(r == 42)` fails. -/
theorem trySuccessRunsCallee_refuted : ¬ (⊢ trySuccessRunsCallee_obligation) :=
  refuted foreign (by decide +kernel)

/-- `trySuccessKeepsStorageUnsound`: **refuted** at `itself`.  The callee runs in the contract and
writes `ix = 42`, and `assert(r == 0)` fails. -/
theorem trySuccessKeepsStorageUnsound_refuted : ¬ (⊢ trySuccessKeepsStorageUnsound_obligation) :=
  refuted itself (by decide +kernel)

/-- `tryMultipleCatchClausesSuccess`: **refuted** at `foreign`.  The callee succeeds, the caller
keeps `ix == 1`, and `assert(r == 42)` fails. -/
theorem tryMultipleCatchClausesSuccess_refuted :
    ¬ (⊢ tryMultipleCatchClausesSuccess_obligation) :=
  refuted foreign (by decide +kernel)

/-! ## The positive halves, derived -/

/-- Where `p == this`, `trySuccessRunsCallee(p)` ends in `ix == 42` if it returns, and no assert
fails. -/
theorem trySuccessRunsCallee_self :
    ⊢ dl!{ ∀ uint p; p = this → [ trySuccessRunsCallee(p); ] ix = 42 } := by sol_prove

/-- Where `p != this`, `trySuccessKeepsStorageUnsound(p)` ends in `ix == 0` if it returns, and no
assert fails. -/
theorem trySuccessKeepsStorageUnsound_foreign :
    ⊢ dl!{ ∀ uint p; p != this → [ trySuccessKeepsStorageUnsound(p); ] ix = 0 } := by sol_prove

/-- Where `p == this`, `tryMultipleCatchClausesSuccess(p)` ends in `ix == 42` if it returns, and no
assert fails. -/
theorem tryMultipleCatchClausesSuccess_self :
    ⊢ dl!{ ∀ uint p; p = this → [ tryMultipleCatchClausesSuccess(p); ] ix = 42 } := by sol_prove

/-- The three do return: at `itself`, `trySuccessRunsCallee(p)` does, with `ix == 42`; -/
example : holds (atArg itself callee) cdlIn![uint p]{ ⟨ trySuccessRunsCallee(p); ⟩ ix = 42 } :=
  Fml.eval3_tt (dom := poolDom []) (by decide +kernel)

/-- at `foreign`, `trySuccessKeepsStorageUnsound(p)` does, with `ix == 0`; -/
example : holds (atArg foreign callee)
    cdlIn![uint p]{ ⟨ trySuccessKeepsStorageUnsound(p); ⟩ ix = 0 } :=
  Fml.eval3_tt (dom := poolDom []) (by decide +kernel)

/-- and at `itself`, `tryMultipleCatchClausesSuccess(p)` does, with `ix == 42`. -/
example : holds (atArg itself callee)
    cdlIn![uint p]{ ⟨ tryMultipleCatchClausesSuccess(p); ⟩ ix = 42 } :=
  Fml.eval3_tt (dom := poolDom []) (by decide +kernel)

/-- `require(p == 0x…DeaDBeef)` reverts at every other address. -/
theorem trySuccessRunsCallee_reverts :
    ⊢ dl!{ ∀ uint p; p != 0x00000000000000000000000000000000DeaDBeef →
      [ trySuccessRunsCallee(p); ] false } := by sol_prove

/-- `require(p == 0x…DeaDBeef)` reverts at every other address. -/
theorem tryMultipleCatchClausesSuccess_reverts :
    ⊢ dl!{ ∀ uint p; p != 0x00000000000000000000000000000000DeaDBeef →
      [ tryMultipleCatchClausesSuccess(p); ] false } := by sol_prove

/-- `require(p == 0x…DeaDBeef)` reverts at every other address. -/
theorem trySuccessKeepsStorageUnsound_reverts :
    ⊢ dl!{ ∀ uint p; p != 0x00000000000000000000000000000000DeaDBeef →
      [ trySuccessKeepsStorageUnsound(p); ] false } := by sol_prove

/-! ## The exact split, in every state -/

/-- `[ trySuccessRunsCallee(p); ] true`: no assert fails. -/
abbrev runsBox : Fml SolcPayments [.val .uint] :=
  cdlIn![uint p]{ [ trySuccessRunsCallee(p); ] true }

/-- `[ trySuccessKeepsStorageUnsound(p); ] true`: no assert fails. -/
abbrev keepsBox : Fml SolcPayments [.val .uint] :=
  cdlIn![uint p]{ [ trySuccessKeepsStorageUnsound(p); ] true }

/-- `[ tryMultipleCatchClausesSuccess(p); ] true`: no assert fails. -/
abbrev multipleBox : Fml SolcPayments [.val .uint] :=
  cdlIn![uint p]{ [ tryMultipleCatchClausesSuccess(p); ] true }

/-- A storage of `SolcPayments`, member by member: `ix` is the fourth. -/
private theorem storage_eq (st : Storage SolcPayments) : ∃ s₀ s₁ s₂ s₃ r,
    st = .cons s₀ (.cons s₁ (.cons s₂ (.cons s₃ r))) := by
  cases st with | cons s₀ r => cases r with | cons s₁ r => cases r with | cons s₂ r =>
  cases r with | cons s₃ r => exact ⟨s₀, s₁, s₂, s₃, r, rfl⟩

/-- The value of `ix`. -/
private abbrev ix (k : Int) : SVal Ty.int := .prim (PrimTy.ofIntD .int k)

/-- A state with `p = callee` whose storage is `s₀, s₁, s₂, i, r`: `ix` is `i`. -/
private abbrev withIx {H : HTy} (hp : Heap H) (net : Ledger) (sb : PrimTy.uint.Denote) (tx : TTx)
    (s₀ s₁ s₂ : SVal Ty.uint) (r : SFields [("lock", Ty.bool), ("recipient", Ty.uint)])
    (i : SVal Ty.int) : State SolcPayments [.val .uint] :=
  ⟨.cons s₀ (.cons s₁ (.cons s₂ (.cons i r))), H, hp, (callee, ()), net, sb, tx⟩

private theorem callee_ne : callee.1 ≠ 0 := by decide

private theorem runs_foreign {σ : State SolcPayments []} (hs : callee ≠ σ.tx.selfAddress) :
    holds (atArg σ callee) runsBox ↔ ¬ Answers σ := by
  have hs : callee.1 ≠ σ.tx.selfAddress.1 := fun h => hs (Subtype.ext h)
  obtain ⟨st, H, hp, env, net, sb, tx⟩ := σ
  obtain ⟨s₀, s₁, s₂, s₃, r, rfl⟩ := storage_eq st
  let W := withIx hp net sb tx s₀ s₁ s₂ r
  refine (box_call_iff _ _ _ _ _ rfl).trans ?_
  refine (run_cons_ne_panic_iff (σ := W s₃) (o := ⟨W s₃, List.prefix_refl _⟩) rfl).trans ?_
  refine (run_cons_ne_panic_iff (σ := W s₃) (o := ⟨W (ix 0), List.prefix_refl _⟩) rfl).trans ?_
  refine foreign_try_iff _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · exact callee_ne
  · exact hs
  · exact fun h => h rfl
  all_goals exact fun h => nomatch h

private theorem multiple_foreign {σ : State SolcPayments []} (hs : callee ≠ σ.tx.selfAddress) :
    holds (atArg σ callee) multipleBox ↔ ¬ Answers σ := by
  have hs : callee.1 ≠ σ.tx.selfAddress.1 := fun h => hs (Subtype.ext h)
  obtain ⟨st, H, hp, env, net, sb, tx⟩ := σ
  obtain ⟨s₀, s₁, s₂, s₃, r, rfl⟩ := storage_eq st
  let W := withIx hp net sb tx s₀ s₁ s₂ r
  refine (box_call_iff _ _ _ _ _ rfl).trans ?_
  refine (run_cons_ne_panic_iff (σ := W s₃) (o := ⟨W s₃, List.prefix_refl _⟩) rfl).trans ?_
  refine (run_cons_ne_panic_iff (σ := W s₃) (o := ⟨W (ix 1), List.prefix_refl _⟩) rfl).trans ?_
  refine (run_cons_ne_panic_iff (σ := W (ix 1))
    (o := ⟨(W (ix 1)).push (t := .val .bool) false, List.prefix_refl _⟩) rfl).trans ?_
  refine foreign_try_iff _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_
  · exact callee_ne
  · exact hs
  · exact fun h => h rfl
  all_goals exact fun h => nomatch h

private theorem keeps_self {σ : State SolcPayments []} (hs : callee = σ.tx.selfAddress) :
    ¬ holds (atArg σ callee) keepsBox := by
  have hs : callee.1 = σ.tx.selfAddress.1 := congrArg _ hs
  obtain ⟨st, H, hp, env, net, sb, tx⟩ := σ
  obtain ⟨s₀, s₁, s₂, s₃, r, rfl⟩ := storage_eq st
  let W := withIx hp net sb tx s₀ s₁ s₂ r
  intro h
  have h := (box_call_iff _ _ _ _ _ rfl).1 h
  have h := (run_cons_ne_panic_iff (σ := W s₃) (o := ⟨W s₃, List.prefix_refl _⟩) rfl).1 h
  have h := (run_cons_ne_panic_iff (σ := W s₃) (o := ⟨W (ix 0), List.prefix_refl _⟩) rfl).1 h
  refine absurd ((self_try_iff _ _ _ _ _ _ _ _ (W (ix 0))
    (o := ⟨W (ix 42), List.prefix_refl _⟩) ?_ ?_ rfl).1 h) ?_
  · exact callee_ne
  · exact hs
  · exact fun h => h rfl

/-- The split of a `try` whose assert wants the callee's write: where `p == this` no assert
fails, at another address than the required one the call reverts, and at the required one, not
`this`, an assert fails exactly on a success. -/
private theorem split {φ : Fml SolcPayments [.val .uint]} {σ : State SolcPayments []}
    {p : PrimTy.uint.Denote} (hself : p = σ.tx.selfAddress → holds (atArg σ p) φ)
    (hrev : p ≠ callee → holds (atArg σ p) φ)
    (hfor : callee ≠ σ.tx.selfAddress → (holds (atArg σ callee) φ ↔ ¬ Answers σ)) :
    holds (atArg σ p) φ ↔ ¬ (p = callee ∧ p ≠ σ.tx.selfAddress ∧ Answers σ) := by
  by_cases hs : p = σ.tx.selfAddress
  · exact iff_of_true (hself hs) fun h => h.2.1 hs
  · by_cases hp : p = callee
    · subst hp
      exact (hfor hs).trans ⟨fun h h' => h h'.2.2, fun h h' => h ⟨rfl, hs, h'⟩⟩
    · exact iff_of_true (hrev hp) fun h => hp h.1

/-- **`trySuccessRunsCallee`, exactly**: no assert fails iff not (`p` is the required address,
`p != this`, and the callee there succeeds). -/
theorem trySuccessRunsCallee_iff (σ : State SolcPayments []) (p : PrimTy.uint.Denote) :
    holds (atArg σ p) runsBox ↔ ¬ (p = callee ∧ p ≠ σ.tx.selfAddress ∧ Answers σ) := by
  have h₁ := trySuccessRunsCallee_self.fmlValid σ p
  have h₂ := trySuccessRunsCallee_reverts.fmlValid σ p
  exact split (fun h => holds_true (h₁ (congrArg some h)))
    (fun h => holds_true (h₂ fun e => h (Option.some.inj e))) runs_foreign

/-- **`trySuccessKeepsStorageUnsound`, exactly**: no assert fails iff not (`p` is the required
address and `p == this`). -/
theorem trySuccessKeepsStorageUnsound_iff (σ : State SolcPayments []) (p : PrimTy.uint.Denote) :
    holds (atArg σ p) keepsBox ↔ ¬ (p = callee ∧ p = σ.tx.selfAddress) := by
  by_cases hs : p = σ.tx.selfAddress
  · by_cases hp : p = callee
    · subst hp
      exact iff_of_false (keeps_self hs) fun h => h ⟨rfl, hs⟩
    · have h := trySuccessKeepsStorageUnsound_reverts.fmlValid σ p fun h => hp (Option.some.inj h)
      exact iff_of_true (holds_true h) fun h => hp h.1
  · have h := trySuccessKeepsStorageUnsound_foreign.fmlValid σ p fun h => hs (Option.some.inj h)
    exact iff_of_true (holds_true h) fun h => hs h.2

/-- **`tryMultipleCatchClausesSuccess`, exactly**: no assert fails iff not (`p` is the required
address, `p != this`, and the callee there succeeds). -/
theorem tryMultipleCatchClausesSuccess_iff (σ : State SolcPayments []) (p : PrimTy.uint.Denote) :
    holds (atArg σ p) multipleBox ↔ ¬ (p = callee ∧ p ≠ σ.tx.selfAddress ∧ Answers σ) := by
  have h₁ := tryMultipleCatchClausesSuccess_self.fmlValid σ p
  have h₂ := tryMultipleCatchClausesSuccess_reverts.fmlValid σ p
  exact split (fun h => holds_true (h₁ (congrArg some h)))
    (fun h => holds_true (h₂ fun e => h (Option.some.inj e))) multiple_foreign

/-- **On a successful call** (`setIx` run in the contract itself, or answered by another) the
asserts of the three functions hold exactly where `p == this`, `p != this` and `p == this`: no
assert fails there, and one does elsewhere. -/
theorem split_of_success (σ : State SolcPayments [])
    (h : callee = σ.tx.selfAddress ∨ Answers σ) :
    (holds (atArg σ callee) runsBox ↔ callee = σ.tx.selfAddress) ∧
      (holds (atArg σ callee) keepsBox ↔ callee ≠ σ.tx.selfAddress) ∧
      (holds (atArg σ callee) multipleBox ↔ callee = σ.tx.selfAddress) := by
  rw [trySuccessRunsCallee_iff, trySuccessKeepsStorageUnsound_iff,
    tryMultipleCatchClausesSuccess_iff]
  by_cases hs : callee = σ.tx.selfAddress
  · simp only [← hs, ne_eq, not_true, false_and, and_false, not_false_iff, and_self, iff_self]
  · simp only [hs, h.resolve_left hs, ne_eq, not_false_iff, and_self, not_true, and_false, iff_self]

/-! ## Axioms -/

/-- info: 'Solidity.Examples.TotalSpecs.OpenTryStorage.trySuccessRunsCallee_refuted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms trySuccessRunsCallee_refuted
/-- info: 'Solidity.Examples.TotalSpecs.OpenTryStorage.trySuccessKeepsStorageUnsound_refuted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms trySuccessKeepsStorageUnsound_refuted
/-- info: 'Solidity.Examples.TotalSpecs.OpenTryStorage.tryMultipleCatchClausesSuccess_refuted' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tryMultipleCatchClausesSuccess_refuted
/-- info: 'Solidity.Examples.TotalSpecs.OpenTryStorage.trySuccessRunsCallee_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms trySuccessRunsCallee_iff
/-- info: 'Solidity.Examples.TotalSpecs.OpenTryStorage.trySuccessKeepsStorageUnsound_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms trySuccessKeepsStorageUnsound_iff
/-- info: 'Solidity.Examples.TotalSpecs.OpenTryStorage.tryMultipleCatchClausesSuccess_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tryMultipleCatchClausesSuccess_iff
/-- info: 'Solidity.Examples.TotalSpecs.OpenTryStorage.split_of_success' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms split_of_success

end Solidity.Examples.TotalSpecs.OpenTryStorage
