import Solidity.Correctness.Lowering.Total.OperationOverflowReference.Outcomes
import Solidity.Correctness.Lowering.Total.OperationOverflowReference.DataRepresentation

namespace Solidity.Examples.Lowering.Total.OperationOverflowFieldCopy
open Solidity.Source
open Solidity.Correctness.Lowering.Total.OperationOverflowReference
open Candidate
open ElementCopy
open FieldCopy

variable {E : Env} {Γ : RCtx}
variable (child : (n : Nat) → (σ : STy) → Source.SPath → SM E Γ (Candidate.SVal E.layout σ))

/-- Even an empty field list times out at zero fuel, at any starting offset. -/
theorem zero_empty (p : Source.SPath) (i : Nat) (s : StageState E Γ) :
    (FieldCopy.loadFields child 0 [] p i).run s = (.error (.source .timeout), s) := rfl

/-- Zero fuel on a nonempty list times out before calling the child. -/
theorem zero_cons (τ : STy) (τs : List STy) (p : Source.SPath) (i : Nat) (s : StageState E Γ) :
    (FieldCopy.loadFields child 0 (τ :: τs) p i).run s = (.error (.source .timeout), s) := rfl

/-- Positive-fuel empty traversal returns nil and retains the whole state. -/
theorem positive_empty (n : Nat) (p : Source.SPath) (i : Nat) (s : StageState E Γ) :
    (FieldCopy.loadFields child (n + 1) [] p i).run s = (.ok .nil, s) := rfl

/-- A heterogeneous two-field list from a nonzero offset: field `i` is loaded at
its own type `τ`, field `i + 1` at `σ`, with decreasing fuel. The second child
receives exactly the first child's state; the final state is the second's. -/
theorem heterogeneous_two (i : Nat) (τ σ : STy) (p : Source.SPath)
    (s first last : StageState E Γ)
    (x : Candidate.SVal E.layout τ) (y : Candidate.SVal E.layout σ)
    (one : (child 2 τ (p.go (.field (i + 3)))).run s = (.ok x, first))
    (two : (child 1 σ (p.go (.field (i + 4)))).run first = (.ok y, last)) :
    (FieldCopy.loadFields child 3 [τ, σ] p (i + 3)).run s =
      (.ok (.cons (.val x) (.cons (.val y) .nil)), last) := by
  simp only [FieldCopy.loadFields, sm_bind_run, one, two, sm_pure_run]

/-- Concrete heterogeneous types: a `bool` then a `uint256` field from offset 2. -/
theorem bool_then_uint (p : Source.SPath) (s first last : StageState E Γ)
    (x : Candidate.SVal E.layout .bool) (y : Candidate.SVal E.layout (.int .u256))
    (one : (child 2 .bool (p.go (.field 2))).run s = (.ok x, first))
    (two : (child 1 (.int .u256) (p.go (.field 3))).run first = (.ok y, last)) :
    (FieldCopy.loadFields child 3 [.bool, .int .u256] p 2).run s =
      (.ok (.cons (.val x) (.cons (.val y) .nil)), last) := by
  simp only [FieldCopy.loadFields, sm_bind_run, one, two, sm_pure_run]

/-- The first failed child skips every later field and keeps its returned state,
including staged-only failure payloads, with no projection or cleanup. -/
theorem first_failure (n i : Nat) (τ : STy) (τs : List STy) (p : Source.SPath)
    (s reached : StageState E Γ) (err : StageHalt E)
    (failure : (child n τ (p.go (.field i))).run s = (.error err, reached)) :
    (FieldCopy.loadFields child (n + 1) (τ :: τs) p i).run s = (.error err, reached) := by
  simp only [FieldCopy.loadFields, sm_bind_run, failure]

/-- A later failure retains prior child effects and its exact revert bytes. -/
theorem second_revert (i : Nat) (τ σ : STy) (p : Source.SPath)
    (s first last : StageState E Γ) (x : Candidate.SVal E.layout τ) (bytes : Solidity.Roadmap.Bytes)
    (one : (child 2 τ (p.go (.field i))).run s = (.ok x, first))
    (two : (child 1 σ (p.go (.field (i + 1)))).run first =
      (.error (.source (.revert bytes)), last)) :
    (FieldCopy.loadFields child 3 [τ, σ] p i).run s =
      (.error (.source (.revert bytes)), last) := by
  simp only [FieldCopy.loadFields, sm_bind_run, one, two]

/-- A successful child at the last available fuel is followed by tail timeout;
even the empty tail needs positive fuel. Its reached state is retained. -/
theorem tail_timeout (i : Nat) (τ : STy) (p : Source.SPath)
    (s reached : StageState E Γ) (x : Candidate.SVal E.layout τ)
    (one : (child 0 τ (p.go (.field i))).run s = (.ok x, reached)) :
    (FieldCopy.loadFields child 1 [τ] p i).run s = (.error (.source .timeout), reached) := by
  simp only [FieldCopy.loadFields, sm_bind_run, one, sm_halt_run]

/-- Raw traversal retains a complete value even when it has no Source projection.
This control uses no local correspondence premise. -/
theorem nonprojectable_retained (i : Nat) (τ : STy) (p : Source.SPath)
    (s reached : StageState E Γ) (x : Candidate.SVal E.layout τ)
    (pending : project x = none)
    (one : (child 1 τ (p.go (.field i))).run s = (.ok x, reached)) :
    (FieldCopy.loadFields child 2 [τ] p i).run s = (.ok (.cons (.val x) .nil), reached) ∧
      project x = none :=
  ⟨by simp only [FieldCopy.loadFields, sm_bind_run, one, sm_pure_run], pending⟩

/-- Successful related runs supply struct representation and the relation on
both actual returned states; failures carry the exact Source error. The child
law remains an explicit input; this is not struct layout or a struct-copy binding. -/
theorem successful_struct (F : Fr)
    (R : StageState E Γ → EMState E Γ → Prop)
    (law : ∀ n σ p, RunsRep R (fun x y => project x = some y)
      (child n σ p) (Source.loadElem F n σ p))
    (fuel i : Nat) (d : DeclName) (l : DataLoc) (p : Source.SPath)
    (s reached : StageState E Γ) (t returned : EMState E Γ) (initial : R s t)
    (xs : SDataList E.layout (E.layout.fields d)) (ys : Source.DataList E.layout (E.layout.fields d))
    (left : (FieldCopy.loadFields child fuel (E.layout.fields d) p i).run s = (.ok xs, reached))
    (right : (Source.loadFields F fuel (E.layout.fields d) p i).run t = (.ok ys, returned)) :
    DataRep E.layout (.struct (l := l) xs) (.struct ys) ∧ R reached returned := by
  have related := loadFields_source child F R law fuel (E.layout.fields d) p i s t initial
  rw [left, right] at related
  exact ⟨struct_rep related.1, related.2⟩

/-- A related staged failure is the exact Source error, and the state relation
is transported to both returned states. -/
theorem failure_transport (F : Fr)
    (R : StageState E Γ → EMState E Γ → Prop)
    (law : ∀ n σ p, RunsRep R (fun x y => project x = some y)
      (child n σ p) (Source.loadElem F n σ p))
    (fuel i : Nat) (τs : List STy) (p : Source.SPath)
    (s reached : StageState E Γ) (t returned : EMState E Γ) (initial : R s t)
    (err : StageHalt E) (f : Source.Halt)
    (left : (FieldCopy.loadFields child fuel τs p i).run s = (.error err, reached))
    (right : (Source.loadFields F fuel τs p i).run t = (.error f, returned)) :
    err = .source f ∧ R reached returned := by
  have related := loadFields_source child F R law fuel τs p i s t initial
  rw [left, right] at related
  exact related

/-- A related staged success never pairs with a Source failure. -/
theorem no_mixed (F : Fr)
    (R : StageState E Γ → EMState E Γ → Prop)
    (law : ∀ n σ p, RunsRep R (fun x y => project x = some y)
      (child n σ p) (Source.loadElem F n σ p))
    (fuel i : Nat) (τs : List STy) (p : Source.SPath)
    (s reached : StageState E Γ) (t returned : EMState E Γ) (initial : R s t)
    (xs : SDataList E.layout τs) (f : Source.Halt)
    (left : (FieldCopy.loadFields child fuel τs p i).run s = (.ok xs, reached))
    (right : (Source.loadFields F fuel τs p i).run t = (.error f, returned)) : False := by
  have related := loadFields_source child F R law fuel τs p i s t initial
  rw [left, right] at related
  exact related.1

end Solidity.Examples.Lowering.Total.OperationOverflowFieldCopy
