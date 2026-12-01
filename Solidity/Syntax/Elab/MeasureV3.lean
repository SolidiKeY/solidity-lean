import Solidity.Syntax.Elab.MeasureV2
import Solidity.Syntax.Elab.CallMeasure
import Solidity.Syntax.Elab.CallOutput
import Solidity.Syntax.Elab.MeasureV3.Foundation
import Solidity.Syntax.Elab.MeasureV3.Narrow

/-!
# Weighted elaborator measure

Reexports the weighted expression foundation and the Stmt-free narrowing
bounds. The concrete rank and its every-call decrease proof remain open.
-/

namespace Solidity.ElabV3

open Semantics

private theorem bind_success {α β : Type} {x : Except String α}
    {f : α → Except String β} {b : β} (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error err => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- The actual external receiver has smaller weighted height than its member.
The special spelling `this` becomes the equally high self-address leaf. -/
theorem extMember_height {C : Contract} {Γ : ECtx} {e r : RawExpr} {g : String}
    (h : extMember? C Γ e = some (r, g)) :
    ElabCallHeight.height r < ElabCallHeight.height e := by
  unfold extMember? at h
  split at h
  · split at h
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨r', hr, rfl, rfl⟩ := h
      unfold extRecv? at hr
      split at hr
      · cases hr; simp only [ElabCallHeight.height]; omega
      · cases hr; simp only [ElabCallHeight.height]; omega
      · split at hr
        · cases hr; simp only [ElabCallHeight.height]; omega
        · cases hr
    · cases h
  · cases h

/-- Rebuilding an external receiver adds one field level. Only the actual
receiver or unchanged input needs a recursive-output bound. -/
theorem fnPure_receiver_limit (C : Contract) (Γ : ECtx) (e out : RawExpr) (lim : Nat)
    (he : extMember? C Γ e = none → ∀ b,
      fnPure C Γ e = .ok b → ElabCallHeight.height b ≤ lim)
    (hr : ∀ r g, extMember? C Γ e = some (r, g) → ∀ b,
      fnPure C Γ r = .ok b → ElabCallHeight.height b ≤ lim)
    (h : (match extMember? C Γ e with
      | some (r, g) => do pure (RawExpr.field (← fnPure C Γ r) g)
      | none => fnPure C Γ e) = .ok out) :
    ElabCallHeight.height out ≤ lim + 1 := by
  split at h
  · rename_i r g hm
    obtain ⟨b, hb, h⟩ := bind_success h
    have := hr r g hm b hb
    cases h
    simp only [ElabCallHeight.height]
    omega
  · rename_i hm; have := he hm out h; omega

/-- Member preprocessing adds at most three levels over the actual recursive
outputs. No bound on unrelated smaller-node expressions is assumed. -/
theorem fnPure_field_limit (C : Contract) (Γ : ECtx) (e out : RawExpr) (m : String)
    (lim : Nat)
    (he : ∀ b, fnPure C Γ e = .ok b → ElabCallHeight.height b ≤ lim)
    (hr : ∀ r g, (extMember? C Γ e = some (r, g) ∨
        extMember? C Γ (.field e m) = some (r, g)) → ∀ b,
      fnPure C Γ r = .ok b → ElabCallHeight.height b ≤ lim)
    (h : fnPure C Γ (.field e m) = .ok out) :
    ElabCallHeight.height out ≤ lim + 3 := by
  rw [fnPure_field] at h
  extract_lets base typed at h
  have hbase (u : PUnit) (hb : base u = .ok out) :
      ElabCallHeight.height out ≤ lim + 3 := by
    dsimp -zeta only [base] at hb
    split at hb
    · rename_i r g hm
      split at hb
      · obtain ⟨b, eb, hb⟩ := bind_success hb
        have hn := hr r g (Or.inr hm) b eb
        cases hb
        simp only [ElabCallHeight.height]
        omega
      · cases hb
    · obtain ⟨b, eb, hb⟩ := bind_success hb
      have hn := he b eb
      cases hb
      simp only [ElabCallHeight.height]
      omega
  have htyped (u : Unit) (hb : typed u = .ok out) :
      ElabCallHeight.height out ≤ lim + 3 := by
    dsimp -zeta only [typed] at hb
    split at hb
    · split at hb
      · obtain ⟨b, eb, hb⟩ := bind_success hb
        have hn := he b eb
        have hp := ElabCallHeight.height_pos b
        split at hb <;> cases hb <;> simp only [ElabCallHeight.height] <;> omega
      · simp only [pure_bind] at hb
        exact hbase PUnit.unit hb
    · simp only [pure_bind] at hb
      exact hbase PUnit.unit hb
  split at h
  · split at h
    · rename_i r g hm
      extract_lets selector at h
      have hselector (u : PUnit) (hb : selector u = .ok out) :
          ElabCallHeight.height out ≤ lim + 3 := by
        dsimp -zeta only [selector] at hb
        split at hb
        · cases hb; simp only [ElabCallHeight.height]; omega
        · cases hb
      split at h
      · obtain ⟨b, eb, h⟩ := bind_success h
        have hn := hr r g (Or.inl hm) b eb
        cases h
        omega
      · simp only [pure_bind] at h
        exact hselector PUnit.unit h
    · simp only [pure_bind] at h
      exact htyped () h
  · simp only [pure_bind] at h
    exact hbase PUnit.unit h

/-- An ABI argument's optional fixed-byte marker adds two levels after
preprocessing the actual successful conversion, not every smaller expression. -/
theorem fnPure_encodeArg_limit (C : Contract) (Γ : ECtx) (T : String)
    (a out : RawExpr) (lim : Nat)
    (ih : ∀ a', encodeCallArg C Γ T a = .ok a' → ∀ b,
      fnPure C Γ a' = .ok b → ElabCallHeight.height b ≤ lim)
    (h : (do
      let a' ← encodeCallArg C Γ T a
      let lowered ← fnPure C Γ a'
      if ((rawFnTyOfExpr? C Γ a').bind fnParts?).any (fun (x : List String × List String × Bool) => x.2.2) then
        return RawExpr.call "bytes24" [lowered]
      return lowered) = .ok out) : ElabCallHeight.height out ≤ lim + 2 := by
  obtain ⟨a', ea, h⟩ := bind_success h
  obtain ⟨b, eb, h⟩ := bind_success h
  have hn := ih a' ea b eb
  have hc := bytes24_cost_le
  split at h <;> cases h
  all_goals
    try simp only [ElabCallHeight.height, ElabCallHeight.heights]
    omega


/-- The member arm consumes a height-based structural induction hypothesis.
It only instantiates that hypothesis at its operand or actual receiver. -/
theorem fnPure_field_height_step (C : Contract) (Γ : ECtx) (e out : RawExpr)
    (m : String) (k : Nat) (hk : 3 ≤ k)
    (ih : ∀ a, a.nodes < (RawExpr.field e m).nodes → ∀ b,
      fnPure C Γ a = .ok b → ElabCallHeight.height b ≤ k * ElabCallHeight.height a)
    (h : fnPure C Γ (.field e m) = .ok out) :
    ElabCallHeight.height out ≤ k * ElabCallHeight.height (.field e m) := by
  have he (b : RawExpr) (hb : fnPure C Γ e = .ok b) :=
    ih e (by simp only [RawExpr.nodes]; omega) b hb
  have hr (r : RawExpr) (g : String)
      (hm : extMember? C Γ e = some (r, g) ∨
        extMember? C Γ (.field e m) = some (r, g)) (b : RawExpr)
      (hb : fnPure C Γ r = .ok b) : ElabCallHeight.height b ≤ k * ElabCallHeight.height e := by
    have hs : r.nodes < (RawExpr.field e m).nodes := by
      rcases hm with hm | hm <;> have hn := extMember?_nodes hm
      all_goals simp only [RawExpr.nodes] at *; omega
    have hh : ElabCallHeight.height r ≤ ElabCallHeight.height e := by
      rcases hm with hm | hm <;> have hh := extMember_height hm
      all_goals simp only [ElabCallHeight.height] at *; omega
    exact Nat.le_trans (ih r hs b hb) (Nat.mul_le_mul_left k hh)
  have := fnPure_field_limit C Γ e out m (k * ElabCallHeight.height e) he hr h
  simp only [ElabCallHeight.height, Nat.mul_add, Nat.mul_one]
  omega


/-- Every inserted ABI argument cast has a recognized primitive conversion name. -/
theorem encodeCallArg_primitive {C : Contract} {Γ : ECtx} {T : String}
    {a out : RawExpr} (h : encodeCallArg C Γ T a = .ok out) :
    out = a ∨ (out = .call T [a] ∧
      ((bytesTy? T).isSome ∨ (castTy? T).isSome ∨ T = "bool" ∨ T = "address")) := by
  unfold encodeCallArg at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals cases h; first
    | done
    | exact Or.inl rfl
    | exact Or.inr ⟨rfl, by
        by_cases hb : T = "bool" <;> by_cases ha : T = "address" <;> simp_all⟩

end Solidity.ElabV3
