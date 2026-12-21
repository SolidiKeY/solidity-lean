import Solidity.Correctness.Lowering.Total.OperationOverflowElementCopy

/-! Constructor-only correspondence for `Source.loadFields` over heterogeneous
field-type lists. The child law is a local helper premise, not a parent
admissibility condition or a closed evaluator. No concrete loadElem/loadMem
recursion, struct layout or struct-copy binding is supplied. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate.FieldCopy

open ElementCopy

variable {E : Source.Env} {Γ : Source.RCtx}

/-- The actual field-list constructor: field `i` is loaded at its own dependent
type before the tail at `i + 1`, retaining all staged values and states. -/
def loadFields (child : (n : Nat) → (σ : Source.STy) → Source.SPath → SM E Γ (SVal E.layout σ)) :
    Nat → (τs : List Source.STy) → Source.SPath → Nat → SM E Γ (SDataList E.layout τs)
  | 0, _, _, _ => SM.halt (.source .timeout)
  | _ + 1, [], _, _ => pure .nil
  | n + 1, τ :: τs, p, i => do
    let x ← child n τ (p.go (.field i))
    let xs ← loadFields child n τs p (i + 1)
    pure (.cons (.val x) xs)

/-- Fuel is Source's constructor fuel, not an asserted evaluator horizon. The
callback law is required at every related state reached recursively; `R` carries
frame, heap and history invariants only as far as the child law preserves them. -/
theorem loadFields_source
    (child : (n : Nat) → (σ : Source.STy) → Source.SPath → SM E Γ (SVal E.layout σ))
    (F : Source.Fr) (R : StageState E Γ → Source.EMState E Γ → Prop)
    (law : ∀ n σ p, RunsRep R (fun x y => project x = some y)
      (child n σ p) (Source.loadElem F n σ p)) :
    ∀ n τs p i, RunsRep R (DataListRep E.layout)
      (loadFields child n τs p i) (Source.loadFields F n τs p i) := by
  intro n
  induction n with
  | zero =>
    intro τs p i s t h
    cases τs <;> exact ⟨rfl, h⟩
  | succ n ih =>
    intro τs p i
    cases τs with
    | nil =>
      intro s t h
      exact ⟨.nil, h⟩
    | cons τ τs =>
      simp only [loadFields, Source.loadFields]
      apply runsRep_bind (law n τ (p.go (.field i)))
      intro x y hx
      apply runsRep_bind (ih τs p (i + 1))
      intro xs ys hs s t h
      exact ⟨.cons _ _ _ _ (.value x y hx) hs, h⟩

/-- Struct wrapping uses the landed representation constructor, without claiming
struct layout or a complete struct-copy binding. -/
theorem struct_rep {d : Source.DeclName} {l : Source.DataLoc}
    {xs : SDataList E.layout (E.layout.fields d)}
    {ys : Source.DataList E.layout (E.layout.fields d)}
    (h : DataListRep E.layout xs ys) :
    DataRep E.layout (.struct (l := l) xs) (.struct ys) :=
  .struct xs ys h

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate.FieldCopy
