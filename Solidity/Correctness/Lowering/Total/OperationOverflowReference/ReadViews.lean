import Solidity.Correctness.Lowering.Total.OperationOverflowReference.Aggregates

/-! Pure effective reads. No mutation, allocation, ownership or cleanup claim. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

variable {E : Source.Env}

abbrev CellPatch (E : Source.Env) :=
  Σ p : Source.SPath, Option (SVal E.layout (E.cellTy p))

/-- Outer absence means no patch; an inner absence is an explicit clearing. -/
def lookupPatch (p : Source.SPath) : List (CellPatch E) →
    Option (Option (SVal E.layout (E.cellTy p)))
  | [] => none
  | ⟨q, v⟩ :: rest => if h : q = p then some (h ▸ v) else lookupPatch p rest

structure StoreView (E : Source.Env) where
  base : Source.Storage E.layout E.cellTy
  patches : List (CellPatch E)

def StoreView.cell (s : StoreView E) (p : Source.SPath) :
    Option (SVal E.layout (E.cellTy p)) :=
  match lookupPatch p s.patches with
  | some v => v
  | none => (s.base.cell p).map embed

def StoreView.read (s : StoreView E) (p : Source.SPath) :
    Option (SVal E.layout (E.cellTy p)) :=
  match s.cell p with
  | some v => some v
  | none => (Source.Val.default E.layout (E.cellTy p)).map embed

theorem lookupPatch_head (p : Source.SPath)
    (v : Option (SVal E.layout (E.cellTy p))) (rest : List (CellPatch E)) :
    lookupPatch p (⟨p, v⟩ :: rest) = some v := by simp only [lookupPatch, dite_true]

theorem lookupPatch_other (p q : Source.SPath) (h : q ≠ p)
    (v : Option (SVal E.layout (E.cellTy q))) (rest : List (CellPatch E)) :
    lookupPatch p (⟨q, v⟩ :: rest) = lookupPatch p rest := by simp only [lookupPatch, dif_neg h]

theorem cell_original (s : Source.Storage E.layout E.cellTy) (p : Source.SPath) :
    (StoreView.mk s []).cell p = (s.cell p).map embed := rfl

theorem read_original (s : Source.Storage E.layout E.cellTy) (p : Source.SPath) :
    (StoreView.mk s []).read p = (s.read p).map embed := by
  cases h : s.cell p <;> simp only [StoreView.read, StoreView.cell, lookupPatch,
    Source.Storage.read, h, Option.map_none, Option.map_some]

theorem cell_head (s : Source.Storage E.layout E.cellTy) (p : Source.SPath)
    (v : Option (SVal E.layout (E.cellTy p))) (rest : List (CellPatch E)) :
    (StoreView.mk s (⟨p, v⟩ :: rest)).cell p = v := by
  simp only [StoreView.cell, lookupPatch_head]

theorem read_cleared (s : Source.Storage E.layout E.cellTy) (p : Source.SPath)
    (rest : List (CellPatch E)) :
    (StoreView.mk s (⟨p, none⟩ :: rest)).read p =
      (Source.Val.default E.layout (E.cellTy p)).map embed := by
  simp only [StoreView.read, cell_head]

abbrev HeapObject (E : Source.Env) := Σ τ, SData E.layout τ

def lookupObject (a : Nat) : List (Nat × HeapObject E) → Option (HeapObject E)
  | [] => none
  | (b, x) :: rest => if b = a then some x else lookupObject a rest

structure HeapView (E : Source.Env) where
  base : Source.Heap E.layout
  objects : List (Nat × HeapObject E)
  next : Nat

def HeapView.get (s : HeapView E) (a : Nat) : Option (HeapObject E) :=
  match lookupObject a s.objects with
  | some x => some x
  | none => (s.base.get a).map fun ⟨τ, d⟩ => ⟨τ, embedData d⟩

def HeapView.at (s : HeapView E) (a : Nat) (τ : Source.STy) :
    Source.R (SData E.layout τ) :=
  match s.get a with
  | none => Source.stuck "dangling memory reference"
  | some ⟨σ, x⟩ =>
      if h : σ = τ then .ok (h ▸ x) else Source.stuck "memory object type"

theorem heap_original (s : Source.Heap E.layout) (a next : Nat) :
    (HeapView.mk s [] next).get a =
      (s.get a).map (fun ⟨τ, d⟩ => ⟨τ, embedData d⟩) := rfl

theorem heap_head (s : Source.Heap E.layout) (a next : Nat) (x : HeapObject E)
    (rest : List (Nat × HeapObject E)) :
    (HeapView.mk s ((a, x) :: rest) next).get a = some x := by
  simp only [HeapView.get, lookupObject, ite_true]

theorem lookupObject_other (a b : Nat) (h : b ≠ a) (x : HeapObject E)
    (rest : List (Nat × HeapObject E)) :
    lookupObject a ((b, x) :: rest) = lookupObject a rest := by
  simp only [lookupObject, if_neg h]

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
