import Solidity.Correctness.Lowering.Total.OperationOverflowReference.LocalFrames

namespace Solidity.Examples.Lowering.Total.OperationOverflowReference.LocalFrames
open Solidity.Source
open Solidity.Correctness.Lowering.Total.OperationOverflowReference
open Candidate

example (E : Env) (f : CaptureFrame E) (v : SVal E.layout τ) (i : Idx f.types σ) :
    (f.push v).values.get .here = v ∧ (f.push v).values.get (.there i) = f.values.get i ∧
      (f.push v).values.drop 1 = f.values :=
  ⟨capture_head f v, capture_old f v i, capture_drop f v⟩

example (E : Env) (n : Nat) (l : Locals E.layout Γ) :
    projectLocals (LocalFrame.ofLocals n l).values = some l := frame_original n l

example (E : Env) (f : LocalFrame E Γ) (l : SLocals E.layout Δ) :
    (f.withValues l).invocation = f.invocation ∧ (f.withValues l).values = l ∧
      (f.withValues l).captures = f.captures := frame_withValues f l

example (E : Env) (f : LocalFrame E Γ) : f.withValues f.values = f := frame_withValues_self f

example (E : Env) (f : LocalFrame E Γ) (l : SLocals E.layout Δ) (l' : SLocals E.layout Ξ) :
    (f.withValues l).withValues l' = f.withValues l' := frame_withValues_twice f l l'

example (E : Env) (f : LocalFrame E Γ) (i : Idx Γ τ) (v : SVal E.layout τ) :
    (f.set i v).invocation = f.invocation ∧ (f.set i v).captures = f.captures ∧
      (f.set i v).values.get i = v := frame_set f i v

example (E : Env) (f : LocalFrame E Γ) (v : SVal E.layout τ) :
    (f.capture v).invocation = f.invocation ∧ (f.capture v).values = f.values ∧
      (f.capture v).captures.values.get .here = v := frame_capture f v

example (E : Env) (f : LocalFrame E Γ) (v : SVal E.layout τ) (l : SLocals E.layout Δ) :
    (f.capture v).withValues l = (f.withValues l).capture v := frame_capture_withValues f v l

example (E : Env) (f : CaptureFrame E) (v : SVal E.layout τ) (h : project v = none) :
    projectLocals (f.push v).values = none := capture_project_failure f v h

/-- A wide captured u8 survives changing local context; its failed projection is not a halt. -/
example (E : Env) :
    let t : IntTy := ⟨false, 8, by decide⟩
    let v : SVal E.layout (.int t) := .wideInt false (.int 256 (by decide))
    let f := (LocalFrame.ofLocals (E := E) 7 (.cons (.bool true) .nil)).capture v
    let reached := f.withValues (SLocals.nil (D := E.layout))
    reached.invocation = 7 ∧ reached.values = .nil ∧
      reached.captures.values.get .here = v ∧ projectLocals reached.captures.values = none :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Heterogeneous capture slots shift independently of an ordinary current-local write. -/
example (E : Env) :
    let t : IntTy := ⟨false, 8, by decide⟩
    let v : SVal E.layout (.int t) := .wideInt false (.int 256 (by decide))
    let f := ((LocalFrame.ofLocals (E := E) 9 (.cons (.bool true) .nil)).capture v).capture
      (.original (.bool false))
    let reached := f.set .here (.original (.bool false))
    reached.values.get .here = .original (.bool false) ∧
      reached.captures.values.get .here = .original (.bool false) ∧
      reached.captures.values.get (.there .here) = v ∧ reached.invocation = 9 :=
  ⟨rfl, rfl, rfl, rfl⟩

end Solidity.Examples.Lowering.Total.OperationOverflowReference.LocalFrames
