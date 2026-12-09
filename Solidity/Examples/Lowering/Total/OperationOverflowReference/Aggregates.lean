import Solidity.Correctness.Lowering.Total.OperationOverflowReference.Aggregates

namespace Solidity.Examples.Lowering.Total.OperationOverflowReference.Aggregates
open Solidity.Source
open Solidity.Correctness.Lowering.Total.OperationOverflowReference
open Candidate

private def u8 : IntTy := ⟨false, 8, by decide⟩
private def pending (D : Layout) : Candidate.SVal D (.int u8) :=
  .wideInt false (.int 256 (by decide))

/-- A pending scalar is extractable even though its declared-width projection fails. -/
example (D : Layout) : project (pending D) = none ∧
    (SData.val (pending D)).asVal = .ok (pending D) := by
  constructor
  · exact project_wide_out_of_range u8 false 256 (by decide) (by decide)
  · rfl

/-- Looking up a pending field retains its native value without narrowing. -/
example (D : Layout) :
    (SDataList.cons (.val (pending D)) .nil).nth 0 (.int u8) =
      .ok (.val (pending D)) := rfl

/-- Reading a later field does not project an unrelated pending field. -/
example (D : Layout) :
    (SDataList.cons (.val (pending D)) (.cons (.val (.original (.bool true))) .nil)).nth
      1 .bool = .ok (.val (.original (.bool true))) := rfl

/-- Updating a later field retains the earlier pending value exactly. -/
example (D : Layout) :
    (SDataList.cons (.val (pending D)) (.cons (.val (.original (.bool true))) .nil)).setNth
      1 (.val (.original (.bool false))) =
      .ok (.cons (.val (pending D)) (.cons (.val (.original (.bool false))) .nil)) := rfl

/-- Original field lookup and update use their universal embedding laws. -/
example (xs : DataList D τs) (i : Nat) (d : Data D τ) :
    (embedDataList xs).nth i τ = (xs.nth i τ).map embedData ∧
    (embedDataList xs).setNth i (embedData d) = (xs.setNth i d).map embedDataList :=
  ⟨nth_embedDataList xs i τ, setNth_embedDataList xs i d⟩

/-- Missing fields and mismatched field types keep distinct Source errors. -/
example (D : Layout) :
    (SDataList.nil (D := D)).nth 0 .bool = .error (.stuck "no field") ∧
    (SDataList.cons (.val (pending D)) .nil).nth 0 .bool = .error (.stuck "field type") :=
  ⟨rfl, rfl⟩

/-- Retaining original mapping data does not turn it into a scalar value. -/
example (m : KeyOf D k → Data D v) :
    (embedData (.mapping m)).asVal = .error (.stuck "inline aggregate element") := rfl

/-- Original extraction is governed by the unchanged Source helper. -/
example (d : Data D τ) : (embedData d).asVal = d.asVal.map embed := asVal_embedData d

end Solidity.Examples.Lowering.Total.OperationOverflowReference.Aggregates
