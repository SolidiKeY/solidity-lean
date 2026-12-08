import Solidity.Correctness.Lowering.Total.OperationOverflowReference.Values
import Solidity.Source.Machine

/-! Staged aggregate contents and field helpers; no heap or storage transition claim. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

mutual
inductive SData (D : Source.Layout) : Source.STy → Type where
  | original {τ} : Source.Data D τ → SData D τ
  | val {τ} : SVal D τ → SData D τ
  | bytes {l} : List UInt8 → SData D (.bytes l)
  | string {l} : List UInt8 → SData D (.string l)
  | array {l τ n} (len : Nat) (hl : ∀ m, n = some m → m = len)
      (xs : Fin len → SData D τ) : SData D (.array l τ n)
  | struct {l d} : SDataList D (D.fields d) → SData D (.struct l d)
inductive SDataList (D : Source.Layout) : List Source.STy → Type where
  | nil : SDataList D []
  | cons {τ τs} : SData D τ → SDataList D τs → SDataList D (τ :: τs)
end

def embedData (d : Source.Data D τ) : SData D τ := .original d

def embedDataList : Source.DataList D τs → SDataList D τs
  | .nil => .nil
  | .cons x xs => .cons (embedData x) (embedDataList xs)

def SData.asVal : SData D τ → Source.R (SVal D τ)
  | .original d => d.asVal.map embed
  | .val v => .ok v
  | _ => Source.stuck "inline aggregate element"

def SDataList.nth : {τs : List Source.STy} → SDataList D τs →
    Nat → (τ : Source.STy) → Source.R (SData D τ)
  | _, .nil, _, _ => Source.stuck "no field"
  | _, .cons (τ := σ) x _, 0, τ =>
      if h : σ = τ then .ok (h ▸ x) else Source.stuck "field type"
  | _, .cons _ xs, i + 1, τ => xs.nth i τ

def SDataList.setNth : {τs : List Source.STy} → SDataList D τs →
    Nat → {τ : Source.STy} → SData D τ → Source.R (SDataList D τs)
  | _, .nil, _, _, _ => Source.stuck "no field"
  | _, .cons (τ := σ) _ xs, 0, τ, y =>
      if h : τ = σ then .ok (.cons (h ▸ y) xs) else Source.stuck "field type"
  | _, .cons x xs, i + 1, _, y => do pure (.cons x (← xs.setNth i y))

/-- Scalar extraction preserves the exact original aggregate-kind error. -/
theorem asVal_embedData (d : Source.Data D τ) :
    (embedData d).asVal = d.asVal.map embed := rfl

/-- Original field lookup retains the requested type, index and exact errors. -/
theorem nth_embedDataList (xs : Source.DataList D τs) (i : Nat) (τ : Source.STy) :
    (embedDataList xs).nth i τ = (xs.nth i τ).map embedData := by
  induction i generalizing τs with
  | zero =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [embedDataList, SDataList.nth, Source.DataList.nth]
      split <;> rename_i h
      · cases h; rfl
      · rfl
  | succ i ih =>
    cases xs with
    | nil => rfl
    | cons x xs => exact ih xs

/-- Updating an original field preserves the entire resulting indexed field list. -/
theorem setNth_embedDataList (xs : Source.DataList D τs) (i : Nat)
    (d : Source.Data D τ) :
    (embedDataList xs).setNth i (embedData d) =
      (xs.setNth i d).map embedDataList := by
  induction i generalizing τs with
  | zero =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [embedDataList, SDataList.setNth, Source.DataList.setNth]
      split <;> rename_i h
      · cases h; rfl
      · rfl
  | succ i ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      simp only [embedDataList, SDataList.setNth, Source.DataList.setNth, ih]
      cases xs.setNth i d <;> rfl

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
