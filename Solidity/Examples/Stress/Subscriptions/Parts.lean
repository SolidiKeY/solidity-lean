import Solidity.Examples.Stress.Subscriptions

/-!
# `subscribe` and `createPlan`, and how to prove an obligation in parts

`⊢ spec!{ subscribe }` as one goal does not finish within the standard budget. `owed` keeps some
conjuncts of what is owed after the call and drops the premises, `valid_split` puts two such parts
together, and each part is proved by `sol_prove` on its own budget.
-/

namespace Solidity.Examples.Stress.Subscriptions
open scoped Scoped
local instance inParts : InContract := ⟨Subscriptions⟩

/-- The first `n` conjuncts of a right-nested conjunction. -/
def firsts {C : Contract} {Γ : Ctx} : Nat → Fml C Γ → Fml C Γ
  | 0, _ => .tt
  | n + 1, .and φ ψ => .and φ (firsts n ψ)
  | _ + 1, φ => φ
/-- The conjuncts after the first `n`. -/
def rests {C : Contract} {Γ : Ctx} : Nat → Fml C Γ → Fml C Γ
  | 0, φ => φ
  | n + 1, .and _ ψ => rests n ψ
  | _ + 1, _ => .tt
/-- An obligation without its premises, `f` applied to what is owed after its call. -/
def owed {C : Contract} (f : {Γ : Ctx} → Fml C Γ → Fml C Γ) : {Γ : Ctx} → Fml C Γ → Fml C Γ
  | _, .all x p φ => .all x p (owed f φ)
  | _, .bind m x t φ => .bind m x t (owed f φ)
  | _, .imp _ ψ => owed f ψ
  | _, .upd m U φ => .upd m U (owed f φ)
  | _, .modal m P κ φ => .modal m P κ (f φ)
  | _, φ => φ

theorem firsts_rests {C : Contract} {Γ : Ctx} {σ : State C Γ} : (n : Nat) → {φ : Fml C Γ} →
    holds σ (firsts n φ) → holds σ (rests n φ) → holds σ φ
  | 0, _, _, h => h
  | n + 1, .and _ _, h, k => ⟨h.1, firsts_rests n h.2 k⟩
  | _ + 1, .tt, h, _ | _ + 1, .eq .., h, _ | _ + 1, .wellFormed .., h, _ | _ + 1, .not .., h, _
  | _ + 1, .imp .., h, _ | _ + 1, .upd .., h, _ | _ + 1, .modal .., h, _ | _ + 1, .havoc .., h, _
  | _ + 1, .all .., h, _ | _ + 1, .bind .., h, _ | _ + 1, .anon .., h, _
  | _ + 1, .allocAll .., h, _ | _ + 1, .grow .., h, _ => h

theorem owed_split {C : Contract} (n : Nat) : {Γ : Ctx} → {φ : Fml C Γ} → {σ : State C Γ} →
    holds σ (owed (firsts n) φ) → holds σ (owed (rests n) φ) → holds σ φ
  | _, .all .., _, h, k => fun v => owed_split n (h v) (k v)
  | _, .bind .box .., _, h, k | _, .bind .diamond .., _, h, k => fun v => owed_split n (h v) (k v)
  | _, .imp .., _, h, k => fun _ => owed_split n h k
  | _, .upd _ _ _, _, h, k =>
    Upd.afterT_and h k fun _ a b => owed_split n a b
  | _, .modal _ P κ _, σ, h, k => by
    unfold owed holds Modality.afterRunTR at *
    revert h k
    cases Prog.runFrames σ P κ with
    | error e => exact fun h _ => h
    | ok a => exact fun h k => ⟨firsts_rests n h.1 k.1, h.2⟩
  | _, .tt, _, h, _ | _, .eq .., _, h, _ | _, .wellFormed .., _, h, _ | _, .not .., _, h, _
  | _, .and .., _, h, _ | _, .havoc .., _, h, _ | _, .anon .., _, h, _
  | _, .allocAll .., _, h, _ | _, .grow .., _, h, _ => h

/-- **An obligation from two of its parts**, each proved on its own budget. -/
theorem valid_split {C : Contract} {φ : Fml C []} (n : Nat) (h : ⊨ᶠ owed (firsts n) φ)
    (k : ⊨ᶠ owed (rests n) φ) : ⊨ᶠ φ := fun σ => owed_split n (h σ) (k σ)
/-- The premises of an obligation are only assumptions. -/
theorem holds_unowed {C : Contract} : {Γ : Ctx} → {φ : Fml C Γ} → {σ : State C Γ} →
    holds σ (owed (fun φ => φ) φ) → holds σ φ
  | _, .all .., _, h => fun v => holds_unowed (h v)
  | _, .bind .box .., _, h | _, .bind .diamond .., _, h => fun v => holds_unowed (h v)
  | _, .imp .., _, h => fun _ => holds_unowed h
  | _, .upd _ _ _, _, h => Upd.afterT_and h h fun _ a _ => holds_unowed a
  | _, .modal .., _, h => h
  | _, .tt, _, h | _, .eq .., _, h | _, .wellFormed .., _, h | _, .not .., _, h
  | _, .and .., _, h | _, .havoc .., _, h | _, .anon .., _, h
  | _, .allocAll .., _, h | _, .grow .., _, h => h

/-- An obligation from the one without its premises. -/
theorem valid_unowed {C : Contract} {φ : Fml C []} (h : ⊨ᶠ owed (fun φ => φ) φ) : ⊨ᶠ φ :=
  fun σ => holds_unowed (h σ)

theorem createPlan_spec : ⊢ spec!{ createPlan } := by sol_prove

/-- Guards, effect and schedule of `subscribe`. -/
theorem subscribe_effect : ⊢ owed (firsts 4) spec!{ subscribe } := by
  dsimp only [owed, firsts, rests]
  sol_prove
/-- What `subscribe` keeps. -/
theorem subscribe_frame : ⊢ owed (rests 4) spec!{ subscribe } := by
  dsimp only [owed, firsts, rests]
  sol_prove
/-- **Every clause of `subscribe`.** -/
theorem subscribe_spec : ⊨ᶠ spec!{ subscribe } :=
  valid_split 4 subscribe_effect.fmlValid subscribe_frame.fmlValid

/-- info: 'Solidity.Examples.Stress.Subscriptions.subscribe_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms subscribe_spec
/-- info: 'Solidity.Examples.Stress.Subscriptions.createPlan_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms createPlan_spec
/-- info: 'Solidity.Examples.Stress.Subscriptions.valid_unowed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms valid_unowed

end Solidity.Examples.Stress.Subscriptions
