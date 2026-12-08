import Solidity.Correctness.Lowering.Total.OperationOverflowReference.Writes

/-! Candidate carrier controls only, not reached-write or parent correctness laws. -/
namespace Solidity.Examples.Lowering.Total.OperationOverflowReference.Writes

open Solidity.Source
open Solidity.Correctness.Lowering.Total.OperationOverflowReference
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

/-- The compatibility leaf preserves the original declared-width overflow payload. -/
theorem checked_add_payload {D : Layout} :
    (Operation.binary .add (intWrap (D := D) IntTy.u8 255)
      (intWrap IntTy.u8 1)).source true = .error (.revert (panicData .arithmetic)) := rfl

/-- Unchecked original-width addition wraps at that width, not native width. -/
theorem unchecked_add_wraps {D : Layout} :
    (Operation.binary .add (intWrap (D := D) IntTy.u8 255)
      (intWrap IntTy.u8 1)).source false = .ok (intWrap IntTy.u8 0) := rfl

/-- An invalid operator remains an exact Source failure, not annotation refusal. -/
theorem invalid_boolean_operation {D : Layout} (checked : Bool) :
    (Operation.binary .add (Val.bool (D := D) true) (.bool false)).source checked =
      .error (.stuck "not a boolean operation") := rfl

/-- The original helper's shift-shaped path also retains exponentiation. -/
theorem shift_power {D : Layout} :
    (Operation.shift .exp 3 (intWrap (D := D) IntTy.u8 2)).source true =
      .ok (intWrap IntTy.u8 8) := rfl

/-- A noncommutative operand pair survives embedding without an operand swap. -/
theorem subtraction_embedding {D : Layout} (a b : Source.Val D (.int IntTy.u8)) :
    (Operation.binary .sub a b).embed.project = some (.binary .sub a b) :=
  Operation.project_embed _

/-- Lifting the checked compatibility leaf retains the exact panic and all state fields. -/
theorem checked_add_full_state {E : Env} {Γ : RCtx} (s : EMState E Γ) :
    (EM.lift ((Operation.binary .add (intWrap (D := E.layout) IntTy.u8 255)
      (intWrap IntTy.u8 1)).source true)).run s =
      (.error (.revert (panicData .arithmetic)), s) :=
  Operation.source_lift true _ s

/-- Boolean ordinary receipts need no numeric metadata. -/
theorem ordinary_boolean {E : Env} {Γ : RCtx} (b : Bool) :
    let r : WriteResult E Γ .bool := .ordinary (embed (.bool b))
    r.storedValue = embed (.bool b) ∧ r.selectedStage = none := WriteResult.ordinary_fields _

/-- Reference rebinding and copying use separate constructors with the same accessor;
this does not assert that either branch executes or that copying changes memory. -/
theorem reference_constructors {E : Env} {Γ : RCtx} (a : Nat) :
    let v : Candidate.SVal E.layout (.bytes .memory) := embed (.memRef rfl a)
    let rebinding : WriteResult E Γ (.bytes .memory) := .ordinary v
    let copying : WriteResult E Γ (.bytes .memory) := .referenceCopy v rfl
    rebinding.storedValue = v ∧ copying.storedValue = v ∧
      rebinding.selectedStage = none ∧ copying.selectedStage = none :=
  ⟨(WriteResult.ordinary_fields _).1, (WriteResult.referenceCopy_fields _ rfl).1,
    (WriteResult.ordinary_fields _).2, (WriteResult.referenceCopy_fields _ rfl).2⟩

/-- Stored-value extraction retains a pending value even when original projection fails. -/
theorem pending_write_value {E : Env} {Γ : RCtx} :
    let v : Candidate.SVal E.layout (.int IntTy.u8) := .wideInt false (intWrap IntTy.u256 256)
    let r : WriteResult E Γ (.int IntTy.u8) := .ordinary v
    r.storedValue = v ∧ project r.storedValue = none := by
  constructor
  · rfl
  · exact project_wide_out_of_range IntTy.u8 false 256 (by decide) (by decide)

/-- Narrow-only metadata permits no arithmetic operation, and capture stored type
need not equal either the original Boolean index or the selected numeric check type.
This deliberately proves only carrier inhabitation, never execution of this record. -/
theorem narrow_only_capture_shape {E : Env} {Γ : RCtx} (F : Fr) :
    let prepared : PreparedValue E Γ .bool :=
      ⟨⟨[], "carrier control"⟩, 0, F, .bool true, embed (.bool true), none⟩
    let site : PendingSite E Γ .bool := .capture [.int IntTy.u256] (.int IntTy.u256) .here
    let stage : ReachedStage E Γ .bool :=
      ⟨prepared, site, IntTy.u8, ⟨intWrap IntTy.u256 256, none, false⟩⟩
    let r := WriteResult.numericSelected (embed (.bool true)) stage
    stage.prepared.arithmetic = none ∧ stage.site.placement = .afterCapture ∧
      r.selectedStage = some stage ∧ r.storedValue = embed (.bool true) :=
  ⟨rfl, rfl, (WriteResult.numericSelected_fields _ _).2,
    (WriteResult.numericSelected_fields _ _).1⟩

/-- Plain write metadata can omit an old value; this accessor performs no read. -/
theorem write_site_without_old {E : Env} {Γ : RCtx} {τ : STy}
    (destination : Source.Loc E.layout Γ τ) :
    (PendingSite.write destination none).placement = .afterWrite := rfl

end Solidity.Examples.Lowering.Total.OperationOverflowReference.Writes
