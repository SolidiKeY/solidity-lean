import Solidity.Correctness.Lowering.Total.OperationOverflowReference.Outcomes
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.DataRepresentation

namespace Solidity.Examples.Lowering.Total.OperationOverflowElementCopy
open Solidity.Source
open Solidity.Correctness.Lowering.Total.OperationOverflowReference
open Candidate
open ElementCopy

variable {E : Env} {Γ : RCtx}
variable (child : (n : Nat) → (σ : STy) → Source.SPath → SM E Γ (Candidate.SVal E.layout σ))

/-- Even an empty element copy times out at zero fuel. -/
theorem zero_empty (σ : STy) (p : Source.SPath) (i : Nat) (s : StageState E Γ) :
    (ElementCopy.loadElems child 0 σ p i 0).run s = (.error (.source .timeout), s) := rfl

/-- Positive-fuel empty copies do not call the child and retain the whole state. -/
theorem positive_empty (n : Nat) (σ : STy) (p : Source.SPath) (i : Nat) (s : StageState E Γ) :
    (ElementCopy.loadElems child (n + 1) σ p i 0).run s = (.ok Fin.elim0, s) := rfl

/-- The first failed child skips all later indices and keeps its returned state,
including staged refusal/assertion payloads, with no projection or cleanup. -/
theorem first_failure (n m i : Nat) (σ : STy) (p : Source.SPath)
    (s reached : StageState E Γ) (err : StageHalt E)
    (failure : (child n σ (p.go (.index i))).run s = (.error err, reached)) :
    (ElementCopy.loadElems child (n + 1) σ p i (m + 1)).run s =
      (.error err, reached) := by
  simp only [ElementCopy.loadElems, sm_bind_run, failure]

/-- Two indices are visited in order with decreasing fuel, and the second child
receives exactly the first child's state. The final state is the second's. -/
theorem ordered_two (i : Nat) (σ : STy) (p : Source.SPath)
    (s first last : StageState E Γ) (x y : Candidate.SVal E.layout σ)
    (one : (child 2 σ (p.go (.index i))).run s = (.ok x, first))
    (two : (child 1 σ (p.go (.index (i + 1)))).run first = (.ok y, last)) :
    (ElementCopy.loadElems child 3 σ p i 2).run s =
      (.ok (finCons (.val x) (finCons (.val y) Fin.elim0)), last) := by
  simp only [ElementCopy.loadElems, sm_bind_run, one, two, sm_pure_run]

/-- A later failure retains prior child effects and its exact revert bytes. -/
theorem second_revert (i : Nat) (σ : STy) (p : Source.SPath)
    (s first last : StageState E Γ) (x : Candidate.SVal E.layout σ) (bytes : Solidity.Roadmap.Bytes)
    (one : (child 2 σ (p.go (.index i))).run s = (.ok x, first))
    (two : (child 1 σ (p.go (.index (i + 1)))).run first =
      (.error (.source (.revert bytes)), last)) :
    (ElementCopy.loadElems child 3 σ p i 2).run s =
      (.error (.source (.revert bytes)), last) := by
  simp only [ElementCopy.loadElems, sm_bind_run, one, two]

/-- A successful child at the final available fuel is followed by tail timeout;
even the zero-element tail needs positive fuel. Its reached state is retained. -/
theorem tail_timeout (i : Nat) (σ : STy) (p : Source.SPath)
    (s reached : StageState E Γ) (x : Candidate.SVal E.layout σ)
    (one : (child 0 σ (p.go (.index i))).run s = (.ok x, reached)) :
    (ElementCopy.loadElems child 1 σ p i 1).run s =
      (.error (.source .timeout), reached) := by
  simp only [ElementCopy.loadElems, sm_bind_run, one, sm_halt_run]

/-- Raw traversal retains a complete value even when it has no Source projection.
This control uses no local correspondence premise. -/
theorem nonprojectable_retained (i : Nat) (σ : STy) (p : Source.SPath)
    (s reached : StageState E Γ) (x : Candidate.SVal E.layout σ)
    (pending : project x = none)
    (one : (child 1 σ (p.go (.index i))).run s = (.ok x, reached)) :
    (ElementCopy.loadElems child 2 σ p i 1).run s =
      (.ok (finCons (.val x) Fin.elim0), reached) ∧ project x = none := by
  constructor
  · simp only [ElementCopy.loadElems, sm_bind_run, one, sm_pure_run]
  · exact pending

/-- Successful constructor runs supply array representation and the relation on
both actual returned states. Length and the child law remain explicit inputs;
this is representation packaging, not array-length acquisition or allocation. -/
theorem successful_collection (F : Fr)
    (R : StageState E Γ → EMState E Γ → Prop)
    (law : ∀ n σ p, RunsRep R (fun x y => project x = some y)
      (child n σ p) (Source.loadElem F n σ p))
    (fuel i len : Nat) (σ : STy) (p : Source.SPath) (l : DataLoc)
    (bound : Option Nat) (hl : ∀ m, bound = some m → m = len)
    (s reached : StageState E Γ) (t returned : EMState E Γ) (initial : R s t)
    (xs : Fin len → SData E.layout σ) (ys : Fin len → Source.Data E.layout σ)
    (left : (ElementCopy.loadElems child fuel σ p i len).run s = (.ok xs, reached))
    (right : (Source.loadElems F fuel σ p i len).run t = (.ok ys, returned)) :
    DataRep E.layout (.array (l := l) len hl xs) (.array len hl ys) ∧ R reached returned := by
  have related := loadElems_source child F R law fuel σ p i len s t initial
  rw [left, right] at related
  exact ⟨collection_rep hl related.1, related.2⟩

end Solidity.Examples.Lowering.Total.OperationOverflowElementCopy
