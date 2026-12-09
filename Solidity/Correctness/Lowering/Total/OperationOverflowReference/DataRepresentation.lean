import Solidity.Correctness.Lowering.Unchecked.Relation
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.MemoryWrites

/-! Local representation correspondence for ordinary Source aggregate helper proofs.
This is not a parent input condition or a relation covering every pending value. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
mutual
inductive DataRep (D : Source.Layout) : {τ : Source.STy} → SData D τ → Source.Data D τ → Prop where
  | original (d : Source.Data D τ) : DataRep D (.original d) d
  | value (v : SVal D τ) (w : Source.Val D τ) (h : project v = some w) :
      DataRep D (.val v) (.val w)
  | bytes (bs : List UInt8) : DataRep D (.bytes (l := l) bs) (.bytes bs)
  | string (bs : List UInt8) : DataRep D (.string (l := l) bs) (.string bs)
  | array (len : Nat) (hl : ∀ m, n = some m → m = len)
      (xs : Fin len → SData D τ) (ys : Fin len → Source.Data D τ)
      (h : ∀ i, DataRep D (xs i) (ys i)) :
      DataRep D (.array (l := l) len hl xs) (.array len hl ys)
  | struct (xs : SDataList D (D.fields d)) (ys : Source.DataList D (D.fields d))
      (h : DataListRep D xs ys) : DataRep D (.struct (l := l) xs) (.struct ys)
inductive DataListRep (D : Source.Layout) : {τs : List Source.STy} →
    SDataList D τs → Source.DataList D τs → Prop where
  | nil : DataListRep D .nil .nil
  | cons (x : SData D τ) (y : Source.Data D τ)
      (xs : SDataList D τs) (ys : Source.DataList D τs)
      (h : DataRep D x y) (hs : DataListRep D xs ys) :
      DataListRep D (.cons x xs) (.cons y ys)
end

theorem dataRep_embed (d : Source.Data D τ) : DataRep D (embedData d) d := .original d

theorem dataListRep_embed (ds : Source.DataList D τs) : DataListRep D (embedDataList ds) ds := by
  induction τs with
  | nil => cases ds; exact .nil
  | cons τ τs ih =>
    cases ds with
    | cons d ds => exact .cons _ _ _ _ (dataRep_embed d) (ih ds)

theorem dataRep_outer {x : SData D τ} {d : Source.Data D τ}
    (h : DataRep D x d) : DataRep D x.outer d := by
  cases h with
  | original d =>
    cases d with
    | val v => cases τ <;> exact .original _
    | bytes bs => exact .original _
    | string bs => exact .original _
    | mapping m => exact .original _
    | array len hl xs => exact .array _ _ _ _ (fun i => dataRep_embed (xs i))
    | struct fs => exact .struct _ _ (dataListRep_embed fs)
  | value v w h => exact .value v w h
  | bytes bs => exact .bytes bs
  | string bs => exact .string bs
  | array len hl xs ys h => exact .array len hl xs ys h
  | struct xs ys h => exact .struct xs ys h

/-- Scalar extraction preserves exact errors and the ordinary projected result. -/
theorem dataRep_asVal {x : SData D τ} {d : Source.Data D τ} (h : DataRep D x d) :
    x.asVal.map project = d.asVal.map some := by
  cases h with
  | original d =>
    simp only [SData.asVal]
    cases hd : d.asVal with
    | error e => rfl
    | ok v => exact congrArg Except.ok (project_embed v)
  | value v w h => exact congrArg Except.ok h
  | bytes bs => rfl
  | string bs => rfl
  | array len hl xs ys h => rfl
  | struct xs ys h => rfl

/-- Ordinary scalar correspondence is exactly projection, not raw representation equality. -/
theorem dataRep_value_iff (v : SVal D τ) (w : Source.Val D τ) :
    DataRep D (.val v) (.val w) ↔ project v = some w := by
  constructor
  · intro h
    cases h with
    | value _ _ hp => exact hp
  · exact .value v w

/-- Actual original field updates retain exact errors or related complete field lists. -/
theorem dataListRep_setNth {xs : SDataList D σs} {ys : Source.DataList D σs}
    (h : DataListRep D xs ys) (i : Nat) (v : SVal D τ) (w : Source.Val D τ)
    (hv : project v = some w) :
    Unchecked.ResultRel (DataListRep D) (xs.setNth i (.val v)) (ys.setNth i (.val w)) := by
  induction i generalizing σs with
  | zero =>
    cases h with
    | nil => rfl
    | cons x y xs ys hx hs =>
      simp only [SDataList.setNth, Source.DataList.setNth]
      split <;> rename_i ht
      · cases ht
        exact .cons _ _ _ _ (.value v w hv) hs
      · rfl
  | succ i ih =>
    cases h with
    | nil => rfl
    | cons x y xs ys hx hs =>
      simp only [SDataList.setNth, Source.DataList.setNth]
      apply Unchecked.resultRel_bind _ _ _ _ (ih hs)
      intro xs' ys' hr
      exact .cons _ _ _ _ hx hr

/-- Prepared array replacement preserves every child under ordinary correspondence.
The right side is the explicit replacement data, not a Source execution oracle. -/
theorem dataRep_array_write {l τ n} (len : Nat) (hl : ∀ m, n = some m → m = len)
    (xs : Fin len → SData D τ) (ys : Fin len → Source.Data D τ)
    (hxy : ∀ j, DataRep D (xs j) (ys j)) (i : Nat) (hi : i < len)
    (v : SVal D τ) (w : Source.Val D τ) (hv : project v = some w) :
    Unchecked.ResultRel (DataRep D) ((SData.array (l := l) len hl xs).setElement i v)
      (.ok (.array len hl (fun j => if j.val = i then .val w else ys j))) := by
  rw [setElement_array_value _ _ _ _ _ hi]
  apply DataRep.array
  intro j
  by_cases hj : j.val = i
  · simp only [if_pos hj]
    exact .value v w hv
  · simp only [if_neg hj]
    exact hxy j

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
