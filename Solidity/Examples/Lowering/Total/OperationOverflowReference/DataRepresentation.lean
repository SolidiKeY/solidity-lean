import Solidity.Correctness.Lowering.Total.OperationOverflowReference.DataRepresentation

namespace Solidity.Examples.Lowering.Total.OperationOverflowReference.DataRepresentation
open Solidity.Source
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
open Solidity.Correctness.Lowering.Unchecked (ResultRel)

example (D : Layout) (d : Source.Data D τ) : DataRep D (embedData d) d := dataRep_embed d

example (D : Layout) (ds : Source.DataList D τs) :
    DataListRep D (embedDataList ds) ds := dataListRep_embed ds

example (D : Layout) (x : SData D τ) (d : Source.Data D τ) (h : DataRep D x d) :
    DataRep D x.outer d := dataRep_outer h

/-- Extraction compares exact errors and projected successful values. -/
example (D : Layout) (x : SData D τ) (d : Source.Data D τ) (h : DataRep D x d) :
    x.asVal.map project = d.asVal.map some := dataRep_asVal h

/-- Original and staged scalar constructors can represent the same original data. -/
example (D : Layout) (v : Source.Val D τ) :
    DataRep D (embedData (.val v)) (.val v) ∧ DataRep D (.val (embed v)) (.val v) :=
  ⟨dataRep_embed _, (dataRep_value_iff _ _).mpr (project_embed v)⟩

/-- In-range wide carriers can have ordinary representation correspondence. -/
example (D : Layout) :
    let t : IntTy := ⟨false, 8, by decide⟩
    DataRep D (.val (.wideInt (declared := t) false (.int 42 (by decide))))
      (.val (.int 42 (by decide))) :=
  .value _ _ (project_wide_in_range _ _ _ _ _)

/-- Failure of this local relation is not an exclusion from the reference input domain. -/
example (D : Layout) :
    let t : IntTy := ⟨false, 8, by decide⟩
    let v : SVal D (.int t) := .wideInt false (.int 256 (by decide))
    ¬ DataRep D (.val v) (.val (.int 0 (by decide))) := by
  dsimp only
  intro h
  have hp := (dataRep_value_iff _ _).mp h
  cases hp

/-- Every original field update is compared, including missing/wrongly typed fields. -/
example (D : Layout) (ds : Source.DataList D σs) (i : Nat) (v : Source.Val D τ) :
    ResultRel (DataListRep D) ((embedDataList ds).setNth i (.val (embed v)))
      (ds.setNth i (.val v)) :=
  dataListRep_setNth (dataListRep_embed ds) i (embed v) v (project_embed v)

/-- The actual staged write on an original array yields related replacement data. -/
example (D : Layout) (len : Nat) (hl : ∀ m, n = some m → m = len)
    (xs : Fin len → Source.Data D τ) (i : Nat) (hi : i < len) (v : Source.Val D τ) :
    ResultRel (DataRep D) ((embedData (.array (l := .memory) len hl xs)).setElement i (embed v))
      (.ok (.array len hl (fun j => if j.val = i then .val v else xs j))) :=
  dataRep_array_write len hl (fun j => embedData (xs j)) xs
    (fun j => dataRep_embed (xs j)) i hi (embed v) v (project_embed v)

/-- Inline contents are not silently identified with a reference value. -/
example (D : Layout) (bs : List UInt8) (a : Nat) :
    ¬ DataRep D (.bytes (l := .memory) bs) (.val (.memRef rfl a)) := by
  intro h
  cases h

example (D : Layout) (m : KeyOf D k → Source.Data D v) :
    DataRep D (embedData (.mapping m)) (.mapping m) := dataRep_embed _

end Solidity.Examples.Lowering.Total.OperationOverflowReference.DataRepresentation
