import Solidity.Examples.Stress.EcdsaLib.Forms
import Solidity.Semantics.NoPanic
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Lands
import Solidity.Taclets.Loops.LoopRun
import Solidity.Taclets.Remaining.ComposedCallReceiver.Cut
namespace Solidity.Examples.Stress.EcdsaLib
open Taclets.LoopRun
noncomputable section
local instance : InContract := ⟨EcdsaLib⟩
open scoped Scoped
def tail {C : Contract} {Γ' : Ctx} : Nat → {Γ : Ctx} → Prog C Γ Γ' → (Δ : Ctx) × Prog C Δ Γ'
  | 0, Γ, P => ⟨Γ, P⟩
  | _ + 1, Γ, .nil => ⟨Γ, .nil⟩
  | n + 1, _, .cons _ P => tail n P
theorem tail_ok {C : Contract} {Γ' : Ctx} : (n : Nat) → {Γ : Ctx} → (P : Prog C Γ Γ') → (σ : State C Γ) →
    (o : Out C σ.H Γ') → Prog.run σ P = .ok o →
    ∃ (τ : State C (tail n P).1) (o' : Out C τ.H Γ'), Prog.run τ (tail n P).2 = .ok o' ∧ o'.st = o.st
  | 0, _, _, σ, o, h => ⟨σ, o, h, rfl⟩
  | _ + 1, _, .nil, σ, o, h => ⟨σ, o, h, rfl⟩
  | n + 1, _, .cons s P, σ, o, h => by
    change TRun.seq s.runR P.runR σ = _ at h
    unfold TRun.seq at h
    split at h
    · rename_i o₁ _
      cases hP : P.runR o₁.st with
      | error e => rw [hP] at h; cases h
      | ok o₂ =>
        rw [hP] at h; cases h
        obtain ⟨τ, o', h', e⟩ := tail_ok n P o₁.st o₂ hP
        exact ⟨τ, o', h', e⟩
    · cases h
/-- `if (signer == address(0)) revert InvalidSignature();`, the end of the library's `recover`. -/
def zeroCheck {Δ : Ctx} (e : Ext (Words 5) Δ) : Prog EcdsaLib Δ Δ :=
  .cons (.ite (.binop .eqB rfl rfl (.simple (.local (Idx.ext (Γ := Words 5) .here e)))
    (.simple (.lit (p := .uint) 0 rfl))) (.cons .revert .nil) .nil) .nil
theorem tail_last : tail 207 recoverBody = ⟨_, zeroCheck recoverBody.ext⟩ := by
  open Taclets.Remaining.ComposedCallReceiver in kernel_eq
/-- An `if` that can only revert, passed. -/
theorem run_guard {C : Contract} {Γ Γ₁ Γ' : Ctx} {σ : State C Γ} {c : Val C Γ .bool} {T : Prog C Γ Γ₁}
    {P : Prog C Γ Γ'} {o : Out C σ.H Γ'} {e : THalt} (hT : T.runR σ = .error e)
    (h : Prog.run σ (.cons (.ite c T .nil) P) = .ok o) :
    c.evalT σ = .ok false ∧ Prog.run σ P = .ok o := by
  cases hc : c.evalT σ with
  | error e =>
    have : Stmt.run σ (.ite c T .nil) = .error e := by
      rw [run_ite]; unfold TRun.ite; rw [hc]; rfl
    rw [run_cons_error this] at h; cases h
  | ok b =>
    cases b with
    | true =>
      have e := (run_ite σ c T .nil).trans (ite_of_true hc)
      rw [hT] at e
      rw [run_cons_error e] at h
      cases h
    | false =>
      have e := (run_ite σ c T .nil).trans (ite_of_false hc)
      rw [Prog.run_cons_ok e] at h
      refine ⟨rfl, ?_⟩
      change (Prog.run σ P).map _ = _ at h
      cases hp : Prog.run σ P <;> rw [hp] at h <;> cases h
      rfl

theorem and_false {C : Contract} {Γ : Ctx} {σ : State C Γ} {a b : Val C Γ .bool} {x y : Bool}
    (ha : a.evalT σ = .ok x) (hb : b.evalT σ = .ok y)
    (h : (Val.binop .and rfl rfl a b : Val C Γ .bool).evalT σ = .ok false) : (x && y) = false := by
  simp only [Val.evalT, ha, hb, bind, Except.bind] at h
  cases x <;> cases y <;> first | rfl | exact nomatch h
theorem guards {τ : State EcdsaLib (Words 5)} {o} (h : Prog.run τ recoverBody = .ok o) :
    τ.env.2.1.1 ≤ 57896044618658097711785492504343953926418782139537452191302581570759080747168 ∧
      (τ.env.2.2.2.1.1 = 27 ∨ τ.env.2.2.2.1.1 = 28) := by
  unfold recoverBody at h
  rw [run_decl (v := U 57896044618658097711785492504343953926418782139537452191302581570759080747168) rfl,
    run_decl (v := τ.env.2.1) rfl] at h
  obtain ⟨h₁, h⟩ := run_guard (e := .revert) rfl h
  obtain ⟨h₂, -⟩ := run_guard (e := .revert) rfl h
  clear h
  have g₁ : decide (τ.env.2.1.1 > 57896044618658097711785492504343953926418782139537452191302581570759080747168) = false := Except.ok.inj h₁
  have g₂ : (!decide (τ.env.2.2.2.1.1 = 27) && !decide (τ.env.2.2.2.1.1 = 28)) = false :=
    and_false rfl rfl h₂
  simp only [decide_eq_false_iff_not, Bool.and_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq] at g₁ g₂
  omega
theorem zeroCheck_ok {Δ : Ctx} {e : Ext (Words 5) Δ} {τ : State EcdsaLib Δ} {o : Out EcdsaLib τ.H Δ}
    (h : Prog.run τ (zeroCheck e) = .ok o) : (TEnv.drop e o.st.env).1.1 ≠ 0 := by
  obtain ⟨hc, hn⟩ := run_guard (e := .revert) rfl h
  cases hn
  change (TEnv.get .here (TEnv.drop e τ.env)).1 ≠ 0
  rw [TEnv.get_drop_ext]
  exact of_decide_eq_false (Except.ok.inj hc)
theorem result_ne {Δ : Ctx} {P : Prog EcdsaLib (Words 5) Δ} {n : Nat}
    (hP : tail n P = ⟨Δ, zeroCheck P.ext⟩) {τ : State EcdsaLib (Words 5)} {o}
    (h : Prog.run τ P = .ok o) : (left (Γ := Words 4) P.ext o).1.1 ≠ 0 := by
  have T := tail_ok n P τ o h
  rw [hP] at T
  obtain ⟨τ', o', h', e⟩ := T
  have z := zeroCheck_ok h'
  rw [e] at z
  exact z
theorem frame {τ : State EcdsaLib (Words 5)} {o} (h : Prog.run τ recoverBody = .ok o) :
    o.st.storage = τ.storage ∧ o.st.net = τ.net :=
  (Prog.run_frameW (μ := .view) recoverBody (by decide +kernel) 0 τ.H.length h (Nat.le_refl _)
    (TEnv.Own.memFree rfl τ.env) (Heap.ownAbove_length τ.heap)).1.keepsSt (by decide)

/-- What a run of `recover(d, v, r, s)` that returns has checked and leaves. -/
theorem callRecover_ok {σ : State EcdsaLib []} {d v r s : W} {x}
    (h : callRecover σ d v r s = .ok x) :
    s.1 ≤ 57896044618658097711785492504343953926418782139537452191302581570759080747168 ∧
      (v.1 = 27 ∨ v.1 = 28) ∧ x.1.1 ≠ 0 ∧ x.2.1 = σ.storage ∧ x.2.2.1 = σ.net := by
  rw [callRecover_eq] at h
  cases hr : Prog.run (σ.withEnv (Δ := Words 5) (PrimTy.dflt .uint, s, r, v, d, ())) recoverBody with
  | error e => rw [hr] at h; cases h
  | ok o =>
    rw [hr] at h
    have hx : left (Γ := Words 4) recoverBody.ext o = x := Except.ok.inj h
    subst hx
    exact ⟨(guards hr).1, (guards hr).2, result_ne tail_last hr, (frame hr).1, (frame hr).2⟩
#print axioms callRecover_ok

end

end Solidity.Examples.Stress.EcdsaLib
