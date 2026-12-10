import Solidity.Correctness.Lowering.Total.OperationOverflowReference.Outcomes
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.DataRepresentation
import Solidity.Source.Hoare

/-! Constructor-only correspondence for `Source.loadElems`. The child law is a
local helper premise, not a parent admissibility condition or a closed evaluator.
No concrete loadElem/loadMem recursion or array-length acquisition is supplied. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate.ElementCopy

variable {E : Source.Env} {Γ : Source.RCtx}

/-- The actual indexed constructor, retaining all staged values and states. -/
def loadElems (child : (n : Nat) → (σ : Source.STy) → Source.SPath → SM E Γ (SVal E.layout σ)) :
    Nat → (σ : Source.STy) → Source.SPath → Nat → (m : Nat) →
      SM E Γ (Fin m → SData E.layout σ)
  | 0, _, _, _, _ => SM.halt (.source .timeout)
  | _ + 1, _, _, _, 0 => pure Fin.elim0
  | n + 1, σ, p, i, m + 1 => do
    let x ← child n σ (p.go (.index i))
    let xs ← loadElems child n σ p (i + 1) m
    pure (Source.finCons (.val x) xs)

/-- Exact source errors, including payloads; staged-only failures are not erased. -/
def ResultRep (V : α → β → Prop) : Except (StageHalt E) α → Source.R β → Prop
  | .ok x, .ok y => V x y
  | .error e, .error f => e = .source f
  | _, _ => False

/-- Both returned states are constrained, including on failure. `R` may carry
frame, heap and history invariants, but those must be established by the child. -/
def RunsRep (R : StageState E Γ → Source.EMState E Γ → Prop)
    (V : α → β → Prop) (left : SM E Γ α) (right : Source.EM E Γ β) : Prop :=
  ∀ s t, R s t → ResultRep V (left.run s).1 (right.run t).1 ∧
    R (left.run s).2 (right.run t).2

/-- Compose through the actual returned states, using the landed bind equations. -/
theorem runsRep_bind {R : StageState E Γ → Source.EMState E Γ → Prop}
    {V : α → β → Prop} {W : γ → δ → Prop}
    {left : SM E Γ α} {right : Source.EM E Γ β}
    {next : α → SM E Γ γ} {next' : β → Source.EM E Γ δ}
    (first : RunsRep R V left right)
    (rest : ∀ x y, V x y → RunsRep R W (next x) (next' y)) :
    RunsRep R W (left >>= next) (right >>= next') := by
  intro s t h
  obtain ⟨hv, hs⟩ := first s t h
  simp only [sm_bind_run, Source.Hoare.run_bind]
  generalize hl : left.run s = l at hv hs ⊢
  generalize hr : right.run t = r at hv hs ⊢
  rcases l with ⟨l, s'⟩
  rcases r with ⟨r, t'⟩
  cases l <;> cases r <;> simp only [ResultRep] at hv
  · exact ⟨hv, hs⟩
  · exact rest _ _ hv s' t' hs

/-- Elementwise representation is inherited from the existing value law. -/
theorem finCons_rep {σ : Source.STy} {m : Nat}
    {x : SVal E.layout σ} {y : Source.Val E.layout σ}
    {xs : Fin m → SData E.layout σ} {ys : Fin m → Source.Data E.layout σ}
    (hx : project x = some y) (hs : ∀ j, DataRep E.layout (xs j) (ys j)) :
    ∀ j, DataRep E.layout (Source.finCons (.val x) xs j)
      (Source.finCons (.val y) ys j) := by
  intro j
  unfold Source.finCons
  split
  · exact .value x y hx
  · exact hs _

/-- Fuel is the constructor fuel used by Source, not an asserted evaluator
horizon. The callback law is required at every related state reached recursively. -/
theorem loadElems_source
    (child : (n : Nat) → (σ : Source.STy) → Source.SPath → SM E Γ (SVal E.layout σ))
    (F : Source.Fr) (R : StageState E Γ → Source.EMState E Γ → Prop)
    (law : ∀ n σ p, RunsRep R (fun x y => project x = some y)
      (child n σ p) (Source.loadElem F n σ p)) :
    ∀ n σ p i m, RunsRep R (fun xs ys => ∀ j, DataRep E.layout (xs j) (ys j))
      (loadElems child n σ p i m) (Source.loadElems F n σ p i m) := by
  intro n
  induction n with
  | zero =>
    intro σ p i m s t h
    cases m <;> exact ⟨rfl, h⟩
  | succ n ih =>
    intro σ p i m
    cases m with
    | zero =>
      intro s t h
      exact ⟨fun j => Fin.elim0 j, h⟩
    | succ m =>
      simp only [loadElems, Source.loadElems]
      apply runsRep_bind (law n σ (p.go (.index i)))
      intro x y hx
      apply runsRep_bind (ih σ p (i + 1) m)
      intro xs ys hs s t h
      exact ⟨finCons_rep hx hs, h⟩

/-- Array wrapping uses the landed representation constructor, without claiming
length acquisition or a complete array-copy binding. -/
theorem collection_rep {σ : Source.STy} {len : Nat} {n : Option Nat}
    {xs : Fin len → SData E.layout σ} {ys : Fin len → Source.Data E.layout σ}
    (hl : ∀ m, n = some m → m = len)
    (h : ∀ j, DataRep E.layout (xs j) (ys j)) :
    DataRep E.layout (.array (l := l) len hl xs) (.array len hl ys) :=
  .array len hl xs ys h

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate.ElementCopy
