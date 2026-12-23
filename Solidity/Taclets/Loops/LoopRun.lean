import Solidity.Tools.Counterexample

/-!
# Typed loop runs, step by step

Equations of the typed run (`Semantics/Run.lean`) for refuting an obligation
whose loop never ends, or fails only after about `2^256` iterations: a loop
whose step returns its own state diverges (`run_of_fixed`), and statements run
one at a time (`run_ite`, `ite_of_false`, `run_two`, …), so that a long loop is
run along a closed form (`TLoop.run_of_steps`) with each piece a lemma of its
own.
-/

namespace Solidity.Taclets.LoopRun

open Solidity

variable {C : Contract} {Γ Γ₁ Γ₂ : Ctx}

/-- A loop whose step goes on in the state it started from never ends. -/
theorem run_of_fixed {α : Type} {body : α → TRes α} {c : α → TRes Bool} {s : α}
    (h : TLoop.step body c s = .inl s) : TLoop.run body c s = .error .diverge := by
  refine TLoop.run_induct (P := fun τ => τ = s) (Q := fun r => r = .error .diverge) rfl ?_ rfl
  intro τ hτ
  subst hτ
  rw [h]

/-- A step that goes on: the condition holds and the body returns. -/
theorem step_of {α : Type} {body : α → TRes α} {c : α → TRes Bool} {x y : α}
    (hc : c x = .ok true) (hb : body x = .ok y) : TLoop.step body c x = .inl y := by
  simp only [TLoop.step, hc, hb]

/-- A sequence whose first statement halts halts so. -/
theorem run_cons_error {σ : State C Γ} {e : THalt} {s : Stmt C Γ Γ₁} {P : Prog C Γ₁ Γ₂}
    (h : s.run σ = .error e) : Prog.run σ (.cons s P) = .error e := by
  show TRun.seq s.runR P.runR σ = _
  simp only [TRun.seq, Stmt.run] at h ⊢
  rw [h]

/-- Two statements that return run as a sequence. -/
theorem run_two {σ σ₁ σ₂ : State C Γ} {s₁ s₂ : Stmt C Γ Γ}
    {e₁ : σ.H <+: σ₁.H} {e₂ : σ₁.H <+: σ₂.H}
    (h₁ : s₁.run σ = .ok ⟨σ₁, e₁⟩) (h₂ : s₂.run σ₁ = .ok ⟨σ₂, e₂⟩) :
    Prog.run σ (.cons s₁ (.cons s₂ .nil)) = .ok ⟨σ₂, e₁.trans e₂⟩ := by
  rw [Prog.run_cons_ok h₁, Prog.run_cons_ok h₂]
  rfl

theorem run_ite (σ : State C Γ) (c : Val C Γ .bool) (thn : Prog C Γ Γ₁) (els : Prog C Γ Γ₂) :
    Stmt.run σ (.ite c thn els) = TRun.ite c thn.ext (Prog.runR thn) els.ext (Prog.runR els) σ :=
  rfl

theorem runR_cons (s : Stmt C Γ Γ₁) (P : Prog C Γ₁ Γ₂) :
    Prog.runR (.cons s P) = TRun.seq s.runR P.runR := rfl

theorem runR_nil : Prog.runR (.nil : Prog C Γ Γ) = TRun.nil := rfl

theorem runR_assignLocal {p : PrimTy} (i : Idx Γ (.val p)) (r : Val C Γ p) :
    Stmt.runR (.assignLocal i r) = TRun.assignLocal i r := rfl

theorem runR_incDec {p : PrimTy} (op : IncDec) (hp : p.isNumeric = true) (l : OpLoc C Γ p) :
    Stmt.runR (.incDec op hp l) = TRun.incDec op l := rfl

/-- An `if` whose condition is false runs its `else`. -/
theorem ite_of_false {c : Val C Γ .bool} {h₁ : Ext Γ Γ₁} {thn : TStep C Γ Γ₁} {h₂ : Ext Γ Γ₂}
    {els : TStep C Γ Γ₂} {σ : State C Γ} (h : c.evalT σ = .ok false) :
    TRun.ite c h₁ thn h₂ els σ = (els σ).map fun o => ⟨o.st.drop h₂, o.ext⟩ := by
  simp only [TRun.ite, h, bind, Except.bind, boolT, Bool.false_eq_true, if_false]

/-- An `if` whose condition is true runs its `then`. -/
theorem ite_of_true {c : Val C Γ .bool} {h₁ : Ext Γ Γ₁} {thn : TStep C Γ Γ₁} {h₂ : Ext Γ Γ₂}
    {els : TStep C Γ Γ₂} {σ : State C Γ} (h : c.evalT σ = .ok true) :
    TRun.ite c h₁ thn h₂ els σ = (thn σ).map fun o => ⟨o.st.drop h₁, o.ext⟩ := by
  simp only [TRun.ite, h, bind, Except.bind, boolT, if_true]

/-- Popping no local leaves the state. -/
theorem drop_self (e : Ext Γ Γ) (σ : State C Γ) : σ.drop e = σ := by
  rw [Ext.self_eq_refl e]; rfl

theorem ofInt_uint_val {n : Int} {w : PrimTy.uint.Denote} (h : PrimTy.ofInt? .uint n = some w) :
    w.1 = n := by
  simp only [PrimTy.ofInt?] at h
  split at h
  · cases h; rfl
  · cases h

theorem ofLit_one (h) : (PrimTy.ofLit .uint 1 h).val = 1 := rfl

/-- `k + 1` as a `uint`, below the bound. -/
theorem ofInt_succ (k : Nat)
    (hk : k + 1 < 115792089237316195423570985008687907853269984665640564039457584007913129639936) :
    PrimTy.ofInt? .uint ((uintD k).1 + 1) = some (uintD ((k + 1 : Nat) : Int)) := by
  have hr : PrimTy.uint.inRange ((k : Int) + 1) = true := by
    simp only [PrimTy.inRange, decide_eq_true_eq]; omega
  rw [uintD_val (by omega) (by omega), show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega]
  simp only [uintD, PrimTy.ofInt?, hr, dite_true, Option.getD_some]

end Solidity.Taclets.LoopRun
