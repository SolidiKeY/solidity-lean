import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr

/-!
One-step ordinary assignment inference for retained reference capture clients.
The context and both intrinsic children are kept exactly as supplied. In particular,
clients may instantiate Γ with their actual retained Source context without
reconstructing or normalizing its bindings. Retained local rows and capture state
remain the client's data: this module neither imports Capture nor proves a
capture/freshCapture composition. Every guard branch, including refusal, is present.
-/
namespace Solidity.Correctness.Lowering.Total.Decode.CaptureReferenceAssignment

open Source (Syn STy Typed LVal)
open SuccessfulExpr

variable {Γ : Source.Ctx} {n : Nat} {a b : Syn .expr} {τ σ : STy}
  {l : LVal Γ a τ} {d : Typed Γ b σ}

/-- A failed destination child prevents ordinary assignment inference. -/
theorem inferN_lval_none (hl : LVal.inferN n Γ a = none) :
    Typed.inferN (n + 1) Γ (.assign .assign a b) = none :=
  show (LVal.inferN n Γ a >>= _) = _ from by simp [hl]

/-- A failed source child is retained as a refusal after destination inference. -/
theorem inferN_rhs_none (hl : LVal.inferN n Γ a = some ⟨τ, l⟩)
    (hr : Typed.inferN n Γ b = none) :
    Typed.inferN (n + 1) Γ (.assign .assign a b) = none :=
  show (LVal.inferN n Γ a >>= _) = _ from by simp [hl, hr]

/-- Successful conversion does not fall back to copying when assignRefused holds. -/
theorem inferN_assign_refused (hl : LVal.inferN n Γ a = some ⟨τ, l⟩)
    (hr : Typed.inferN n Γ b = some ⟨σ, d⟩)
    (hi : σ.implicit Γ.isBase Γ.mapFree τ = true)
    (hm : Γ.assignRefused τ a = true) :
    Typed.inferN (n + 1) Γ (.assign .assign a b) = none :=
  show (LVal.inferN n Γ a >>= _) = _ from by simp [hl, hr, hi, hm]

/-- Failed conversion and failed copying refuse regardless of local naming. -/
theorem inferN_copy_unavailable (hl : LVal.inferN n Γ a = some ⟨τ, l⟩)
    (hr : Typed.inferN n Γ b = some ⟨σ, d⟩)
    (hi : σ.implicit Γ.isBase Γ.mapFree τ = false)
    (hc : σ.copiesTo τ = false) :
    Typed.inferN (n + 1) Γ (.assign .assign a b) = none :=
  show (LVal.inferN n Γ a >>= _) = _ from by simp [hl, hr, hi, hc]

/-- Copying into a named local is refused, even when copiesTo succeeds. -/
theorem inferN_copy_local_refused (hl : LVal.inferN n Γ a = some ⟨τ, l⟩)
    (hr : Typed.inferN n Γ b = some ⟨σ, d⟩)
    (hi : σ.implicit Γ.isBase Γ.mapFree τ = false)
    (hc : σ.copiesTo τ = true) (hn : Γ.namesLocal a = true) :
    Typed.inferN (n + 1) Γ (.assign .assign a b) = none :=
  show (LVal.inferN n Γ a >>= _) = _ from by
    simp [hl, hr, hi, hc]
    exact hn

/-- Exhaustive conditional result, preserving destination type and exact children.
The successful branches reuse the base equations; no admission exclusion is added. -/
theorem inferN_partition (hl : LVal.inferN n Γ a = some ⟨τ, l⟩)
    (hr : Typed.inferN n Γ b = some ⟨σ, d⟩) :
    Typed.inferN (n + 1) Γ (.assign .assign a b) =
      if hi : σ.implicit Γ.isBase Γ.mapFree τ = true then
        if hm : Γ.assignRefused τ a = false then some ⟨τ, .assign l d hi hm⟩
        else none
      else if hc : σ.copiesTo τ = true then
        if hn : Γ.namesLocal a = false then some ⟨τ, .assignCopy l d hc hn⟩
        else none
      else none := by
  split
  · rename_i hi
    split
    · rename_i hm
      exact inferN_assign hl hr hi hm
    · rename_i hm
      exact inferN_assign_refused hl hr hi (by simpa using hm)
  · rename_i hi
    have hi' : σ.implicit Γ.isBase Γ.mapFree τ = false := by simpa using hi
    split
    · rename_i hc
      split
      · rename_i hn
        exact inferN_assignCopy hl hr hi' hc hn
      · rename_i hn
        exact inferN_copy_local_refused hl hr hi' hc (by simpa using hn)
    · rename_i hc
      exact inferN_copy_unavailable hl hr hi' (by simpa using hc)

/-- Exact refusal characterization, without discarding any successful-child input. -/
theorem inferN_none_iff (hl : LVal.inferN n Γ a = some ⟨τ, l⟩)
    (hr : Typed.inferN n Γ b = some ⟨σ, d⟩) :
    Typed.inferN (n + 1) Γ (.assign .assign a b) = none ↔
      (σ.implicit Γ.isBase Γ.mapFree τ = true ∧ Γ.assignRefused τ a = true) ∨
      (σ.implicit Γ.isBase Γ.mapFree τ = false ∧
        (σ.copiesTo τ = false ∨ Γ.namesLocal a = true)) := by
  cases hi : σ.implicit Γ.isBase Γ.mapFree τ <;>
    cases hm : Γ.assignRefused τ a <;> cases hc : σ.copiesTo τ <;>
      cases hn : Γ.namesLocal a <;> rw [inferN_partition hl hr] <;>
        simp [hi, hm, hc, hn]

end Solidity.Correctness.Lowering.Total.Decode.CaptureReferenceAssignment
