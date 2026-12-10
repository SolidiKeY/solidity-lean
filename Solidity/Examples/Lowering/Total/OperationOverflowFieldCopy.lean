import Solidity.Correctness.Lowering.Total.OperationOverflowFieldCopy

namespace Solidity.Examples.Lowering.Total.OperationOverflowFieldCopy
open Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
open Solidity.Correctness.Lowering.Total.OperationOverflowReference
open FieldCopy
variable {E : Source.Env} {Γ : Source.RCtx}

/-- Even an empty Solidity struct-field traversal exhausts fuel at zero. -/
theorem empty_zero (child : Child E Γ) (p : Source.SPath) (i : Nat)
    (s : StageState E Γ) :
    (loadFields child 0 [] p i).run s = (.error (.source .timeout), s) := rfl

/-- Positive-fuel empty traversal returns the complete unchanged state. -/
theorem empty_positive (child : Child E Γ) (n : Nat) (p : Source.SPath)
    (i : Nat) (s : StageState E Γ) :
    (loadFields child (n + 1) [] p i).run s = (.ok .nil, s) := rfl

private def path : Source.SPath := ⟨⟨none, "fields"⟩, []⟩
private def reset (s : StageState E Γ) : StageState E Γ :=
  { s with core := { s.core with nextInvocation := 0 } }
private def tick (s : StageState E Γ) : StageState E Γ :=
  { s with core := { s.core with nextInvocation := s.core.nextInvocation + 1 } }

/-- A fixture checks actual dependent type, fuel, nonzero offset and reached
state before each load. Its two field values have different types. -/
private def observedChild : Child E Γ
  | n, .bool, p => ExceptT.mk fun s =>
      (.ok (.original (.bool (n == 2 && decide (p = path.go (.field 5)) &&
        s.core.nextInvocation == 0))), tick s)
  | n, .address false, p => ExceptT.mk fun s =>
      if n == 1 && decide (p = path.go (.field 6)) && s.core.nextInvocation == 1 then
        (.ok (.original (.address ⟨7, by decide⟩)), tick s)
      else (.error (.source (.stuck "wrong second field")), tick s)
  | _, _, _ => SM.halt (.source (.stuck "wrong field type"))

/-- bool/address fields at offsets 5 and 6 retain order, types and both effects;
the second callback observes the first callback's modified state. -/
theorem heterogeneous_nonzero_offset (s : StageState E Γ) :
    (loadFields observedChild 3 [.bool, .address false] path 5).run (reset s) =
      (.ok (.cons (.val (.original (.bool true)))
        (.cons (.val (.original (.address ⟨7, by decide⟩))) .nil)), tick (tick (reset s))) := by
  rfl

private def failingChild : Child E Γ
  | _, _, _ => ExceptT.mk fun s =>
      (.error (.source (.revert [0xde, 0xad])), tick s)

/-- A revert preserves all payload bytes and the failed child's state effect. -/
theorem failure_short_circuits (s : StageState E Γ) :
    (loadFields failingChild 9 [.bool, .address false] path 5).run s =
      (.error (.source (.revert [0xde, 0xad])), tick s) :=
  loadFields_child_failure failingChild 8 .bool [.address false] path 5 s (tick s)
    (.source (.revert [0xde, 0xad])) rfl

private def pending : Candidate.SVal E.layout (.int Source.IntTy.u8) :=
  .wideInt false (Source.intWrap Source.IntTy.u256 256)

private def pendingChild : Child E Γ
  | _, .int _, _ => ExceptT.mk fun s =>
      (.ok (.wideInt false (Source.intWrap Source.IntTy.u256 256)), tick s)
  | _, _, _ => SM.halt (.source (.stuck "not integer"))

/-- The traversal retains a pending value that ordinary projection cannot represent. -/
theorem pending_retained (s : StageState E Γ) :
    project (pending (E := E)) = none ∧
    (loadFields pendingChild 2 [.int Source.IntTy.u8] path 4).run s =
      (.ok (.cons (.val pending) .nil), tick s) := by
  constructor <;> rfl

/-- A successful child followed by zero-fuel empty tail retains the child effect. -/
theorem tail_timeout_keeps_effect (s : StageState E Γ) :
    (loadFields pendingChild 1 [.int Source.IntTy.u8] path 4).run s =
      (.error (.source .timeout), tick s) := rfl

/-- The relation's state facts are transported to the full actual Source result
at a nonzero offset, including on failure. They are supplied by the child law. -/
theorem state_transport (F : Source.Fr) (child : Child E Γ)
    (R : StageState E Γ → Source.EMState E Γ → Prop)
    (law : ∀ n τ p, Corresponds R (fun v w => project v = some w)
      (child n τ p) (Source.loadElem F n τ p))
    (s : StageState E Γ) (t : Source.EMState E Γ) (h : R s t) :
    ResultRel (DataListRep E.layout)
      ((loadFields child 3 [.bool, .address false] path 5).run s).1
      ((Source.loadFields F 3 [.bool, .address false] path 5).run t).1 ∧
    R ((loadFields child 3 [.bool, .address false] path 5).run s).2
      ((Source.loadFields F 3 [.bool, .address false] path 5).run t).2 :=
  loadFields_corresponds F child R law 3 _ path 5 s t h

/-- Transport through the heterogeneous fields needs no correspondence promise
at the outer horizon or beyond it, as required in the parent's mutual induction. -/
theorem bounded_state_transport (F : Source.Fr) (child : Child E Γ)
    (R : StageState E Γ → Source.EMState E Γ → Prop)
    (law : ∀ n, n < 3 → ∀ τ p, Corresponds R (fun v w => project v = some w)
      (child n τ p) (Source.loadElem F n τ p))
    (s : StageState E Γ) (t : Source.EMState E Γ) (h : R s t) :
    R ((loadFields child 3 [.bool, .address false] path 5).run s).2
      ((Source.loadFields F 3 [.bool, .address false] path 5).run t).2 :=
  (loadFields_corresponds_below F child R 3 law _ path 5 s t h).2

end Solidity.Examples.Lowering.Total.OperationOverflowFieldCopy
