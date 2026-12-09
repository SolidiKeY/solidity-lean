import Solidity.Correctness.Lowering.Total.OperationOverflowReference.MemoryElements

namespace Solidity.Examples.Lowering.Total.OperationOverflowReference.MemoryElements
open Solidity.Source
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

/-- Actual Source execution agrees at every address/index/type and complete original state. -/
example {E : Env} {Γ : RCtx} (s : EMState E Γ) (a i : Nat) (τ : STy) :
    let r := (Source.memElem a i τ : EM E Γ _).run s
    (r.1.map embed, r.2) = ((HeapView.ofHeap s.2.heap).element a i τ, s) :=
  element_original_run s a i τ

/-- Bounds failure precedes a wrong element type. -/
example (D : Layout) :
    (SData.array (D := D) (l := .memory) (n := none) 0 (by simp only [reduceCtorEq, false_implies, implies_true])
      (Fin.elim0 : Fin 0 → SData D .bool)).element 0 (.int IntTy.u256) =
        .error (.revert (panicData .index)) :=
  element_array_bounds _ _ _ _ _ (by decide)

/-- An in-bounds wrong type does not extract the element. -/
example (D : Layout) :
    (SData.array (D := D) (l := .memory) (n := some 1) 1 (by intro m h; cases h; rfl)
      (fun _ => .val (.original (.bool true)))).element 0 (.int IntTy.u256) =
        .error (.stuck "element type") :=
  element_array_type _ _ _ _ _ (by decide) (by decide)

/-- Correctly typed inline aggregate children still fail scalar extraction. -/
example (D : Layout) :
    (SData.array (D := D) (l := .memory) (n := some 1) 1 (by intro m h; cases h; rfl)
      (fun _ => SData.bytes (l := .memory) [])).element 0 (.bytes .memory) =
        .error (.stuck "inline aggregate element") := rfl

/-- Pending scalars are returned verbatim without narrowing or projection. -/
example (D : Layout) (v : SVal D τ) :
    (SData.array (l := .memory) (n := some 1) 1 (by intro m h; cases h; rfl)
      (fun _ => .val v)).element 0 τ = .ok v := by
  rw [element_array_value _ _ _ _ (by decide)]
  rfl

/-- A newest nonaggregate shadows even an older readable array. -/
example (E : Env) (s : HeapView E) (a i : Nat) (τ : STy) :
    ({ s with objects := (a, ⟨.bytes .memory, SData.bytes []⟩) :: s.objects } : HeapView E).element a i τ =
      .error (.stuck "not an aggregate") := by
  rw [element_found _ a i τ (SData.bytes []) (heap_head _ _ _ _ _)]
  rfl

/-- Struct lookup errors are retained before extraction. -/
example (D : Layout) (d : DeclName) (fs : SDataList D (D.fields d)) (i : Nat)
    (τ : STy) (h : fs.nth i τ = .error e) :
    (SData.struct (l := .memory) fs).element i τ = .error e := by
  simp only [SData.element, SData.outer, h]
  rfl

/-- Mapping contents are not traversed or treated as array elements. -/
example (D : Layout) (m : KeyOf D k → Data D v) (i : Nat) (τ : STy) :
    (embedData (.mapping m)).element i τ = .error (.stuck "not an aggregate") := rfl

example (D : Layout) (bs : List UInt8) (i : Nat) (τ : STy) :
    (embedData (Data.bytes (D := D) (l := .memory) bs)).element i τ =
      .error (.stuck "not an aggregate") := rfl

example (D : Layout) (bs : List UInt8) (i : Nat) (τ : STy) :
    (embedData (Data.string (D := D) (l := .memory) bs)).element i τ =
      .error (.stuck "not an aggregate") := rfl

/-- A dangling address fails before any bounds or type question. -/
example (E : Env) (s : HeapView E) (a i : Nat) (τ : STy) (h : s.get a = none) :
    s.element a i τ = .error (.stuck "dangling memory reference") := element_missing s a i τ h

end Solidity.Examples.Lowering.Total.OperationOverflowReference.MemoryElements
