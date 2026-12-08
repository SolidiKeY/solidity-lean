import Solidity.Correctness.Lowering.Total.OperationOverflowReference.ValueConversions
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.Literals

/-! Explicit integer-cast leaf controls; no general conversion or parent correspondence claim. -/
namespace Solidity.Examples.Lowering.Total.OperationOverflowReference.ValueConversions

open Solidity.Source
open Solidity.Correctness.Lowering.Total.OperationOverflowReference
open Candidate

/-- Explicit casting produces a projectable target scalar even when the input's declared projection fails. -/
theorem pending_256_cast {D : Layout} :
    let v : Candidate.SVal D (.int IntTy.u8) := .wideInt false (intWrap IntTy.u256 256)
    project v = none ∧ explicitInteger IntTy.u8 v = embed (intWrap IntTy.u8 0) ∧
      (project (explicitInteger IntTy.u8 v)).isSome = true := by
  exact ⟨project_wide_out_of_range IntTy.u8 false 256 (by decide) (by decide),
    rfl, explicitInteger_projectable _ _⟩

/-- A literal is not silently reclassified as an already evaluated integer. -/
theorem literal_value_dispatch {D : Layout} :
    explicitRational (D := D) (Q.ofInt 256) (.int IntTy.u8) =
      .error (.stuck "constant explicit integer") ∧
    explicitInteger IntTy.u8 (embed (intWrap (D := D) IntTy.u256 256)) =
      embed (intWrap IntTy.u8 0) := ⟨rfl, rfl⟩

/-- The original evaluated-value branch retains every returned state field at any helper horizon. -/
theorem original_integer_state {E : Env} {Γ : RCtx} (F : Fr) (n : Nat) (s : EMState E Γ) :
    let (r, after) := (convExplicitRV F n (.int IntTy.u8)
      (.val (intWrap (D := E.layout) IntTy.u256 256))).run s
    (r.map embedR, after) = (.ok (.val (embed (intWrap IntTy.u8 0))), s) :=
  explicitInteger_source F n IntTy.u8 (intWrap IntTy.u256 256) s

/-- The explicit target wraps the unsigned high bit to a signed negative value.
This proves no implicit cross-signedness transport rule. -/
theorem unsigned_high_bit_explicit {D : Layout} :
    explicitInteger (native256 true)
      (.wideInt (D := D) (declared := IntTy.u8) false
        (intWrap IntTy.u256 ((2 ^ 255 : Nat) : Int))) =
      embed (.int (-((2 ^ 255 : Nat) : Int)) (by decide)) := rfl

end Solidity.Examples.Lowering.Total.OperationOverflowReference.ValueConversions
