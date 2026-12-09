import Solidity.Correctness.Lowering.Total.OperationOverflowReference.MemoryWrites

namespace Solidity.Examples.Lowering.Total.OperationOverflowReference.MemoryWrites
open Solidity.Source
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate

example (E : Env) (s : HeapView E) (a i : Nat) (v : SVal E.layout τ)
    (h : s.get a = none) :
    s.setElement a i v = (.error (.stuck "dangling memory reference"), s) :=
  setElement_missing s a i v h

/-- Failure preserves the entire effective heap, including older pending contents. -/
example (E : Env) (s : HeapView E) (a i : Nat) (v : SVal E.layout τ)
    (x : SData E.layout σ) (h : s.get a = some ⟨σ, x⟩)
    (he : x.setElement i v = .error e) : s.setElement a i v = (.error e, s) :=
  setElement_failure s a i v x h he

example (E : Env) (s : HeapView E) (a i : Nat) (v : SVal E.layout τ)
    (x y : SData E.layout σ) (h : s.get a = some ⟨σ, x⟩)
    (hy : x.setElement i v = .ok y) :
    s.setElement a i v = (.ok (), { s with objects := (a, ⟨σ, y⟩) :: s.objects }) :=
  setElement_success s a i v x y h hy

example (E : Env) (s : HeapView E) (a i : Nat) (v : SVal E.layout τ) :
    (s.setElement a i v).2.next = s.next := setElement_next s a i v

example (E : Env) (s : HeapView E) (a i b : Nat) (v : SVal E.layout τ) (h : b ≠ a) :
    (s.setElement a i v).2.get b = s.get b := setElement_other s a i b v h

/-- No independent reachability premise is added by the element operation. -/
example (E : Env) (s : HeapView E) (hs : HeapReachable s) (a i : Nat) (v : SVal E.layout τ) :
    HeapReachable (s.setElement a i v).2 := setElement_reachable s hs a i v

/-- Bounds win even when the supplied value has the wrong type. -/
example (D : Layout) :
    (SData.array (D := D) (l := .memory) (n := some 0) 0 (by intro m h; cases h; rfl)
      (Fin.elim0 : Fin 0 → SData D (.int IntTy.u256))).setElement 0 (.original (.bool true)) =
        .error (.revert (panicData .index)) := setElement_array_bounds _ _ _ _ _ (by decide)

example (D : Layout) :
    (SData.array (D := D) (l := .memory) (n := some 1) 1 (by intro m h; cases h; rfl)
      (fun _ => .val (.original (.bool false)))).setElement 0
        (.wideInt (declared := IntTy.u256) false (.int 256 (by decide))) = .error (.stuck "element type") :=
  setElement_array_type _ _ _ _ _ (by decide) (by decide)

/-- Both the pending replacement and an untouched pending sibling survive. -/
example (D : Layout) (v w : SVal D τ) :
    (SData.array (l := .memory) (n := some 2) 2 (by intro m h; cases h; rfl)
      (fun _ => .val w)).setElement 0 v =
        .ok (.array 2 (by intro m h; cases h; rfl)
          (fun j => if j.val = 0 then .val v else .val w)) :=
  setElement_array_value _ _ _ _ _ (by decide)

example (D : Layout) (v : SVal D τ) (xs : Fin 1 → SData D τ) :
    ((SData.array (l := .memory) (n := some 1) 1 (by intro m h; cases h; rfl) xs).setElement 0 v
      >>= fun y => y.element 0 τ) = .ok v := setElement_array_readback _ _ _ _ _ (by decide)

/-- Replacement never extracts an old inline aggregate value. -/
example (D : Layout) :
    ((SData.array (D := D) (l := .memory) (n := some 1) 1 (by intro m h; cases h; rfl)
      (fun _ => SData.bytes (l := .memory) [1])).setElement 0 (.original (.memRef (τ := .bytes .memory) rfl 7))
        >>= fun y => y.element 0 (.bytes .memory)) = .ok (.original (.memRef (τ := .bytes .memory) rfl 7)) :=
  setElement_array_readback _ _ _ _ _ (by decide)

/-- Newest nonaggregate data prevents access to any older writable aggregate. -/
example (E : Env) (s : HeapView E) (a i : Nat) (v : SVal E.layout τ) :
    let t : HeapView E := { s with objects := (a, ⟨.bytes .memory, SData.bytes []⟩) :: s.objects }
    t.setElement a i v = (.error (.stuck "not an aggregate"), t) := by
  apply setElement_failure _ _ _ _ (SData.bytes []) (heap_head _ _ _ _ _)
  rfl

/-- Original field failures agree despite different replacement representations. -/
example (D : Layout) (fs : Source.DataList D σs) (i : Nat) (v : SVal D τ)
    (w : Source.Data D τ) (e : Halt) :
    (embedDataList fs).setNth i (.val v) = .error e ↔ fs.setNth i w = .error e :=
  setNth_original_error fs i v w e

/-- The actual Source helper retains all locals/global state on the same preparation error. -/
example (E : Env) (s : EMState E Γ) (a i : Nat) (v : Source.Val E.layout τ)
    (d : Source.Data E.layout σ) (e : Halt) (hg : s.2.heap.get a = some ⟨σ, d⟩)
    (he : (embedData d).setElement i (embed v) = .error e) :
    (Source.memSet a i v : EM E Γ Unit).run s = (.error e, s) :=
  setElement_original_failure s a i v d e hg he

/-- A genuinely unprojectable u8 replacement remains readable as the same pending scalar. -/
example (D : Layout) :
    let t : IntTy := ⟨false, 8, by decide⟩
    let v : SVal D (.int t) := .wideInt false (.int 256 (by decide))
    ((SData.array (l := .memory) (n := some 1) 1 (by intro m h; cases h; rfl)
      (fun _ => .val (.original (.int (t := t) 0 (by decide))))).setElement 0 v
        >>= fun y => y.element 0 (.int t)) = .ok v ∧ project v = none := by
  constructor
  · exact setElement_array_readback _ _ _ _ _ (by decide)
  · rfl

private def fieldLayout : Layout := ⟨fun _ => [.bool], fun _ => 0, fun _ => .bool⟩

example (d : DeclName) :
    (SData.struct (D := fieldLayout) (l := .memory) (d := d)
      (.cons (.val (.original (.bool false))) .nil)).setElement 1 (.original (.bool true)) =
        .error (.stuck "no field") := rfl

example (d : DeclName) :
    (SData.struct (D := fieldLayout) (l := .memory) (d := d)
      (.cons (.val (.original (.bool false))) .nil)).setElement 0
        (.original (.int (t := IntTy.u256) 0 (by decide))) =
          .error (.stuck "field type") := rfl

end Solidity.Examples.Lowering.Total.OperationOverflowReference.MemoryWrites
