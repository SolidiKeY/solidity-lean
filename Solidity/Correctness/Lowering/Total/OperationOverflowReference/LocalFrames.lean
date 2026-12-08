import Solidity.Correctness.Lowering.Total.OperationOverflowReference.Locals

/-! Typed local/capture carriers only; no call ownership or cleanup policy is inferred. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
variable {E : Source.Env}

structure CaptureFrame (E : Source.Env) where
  types : Source.RCtx
  values : SLocals E.layout types

structure LocalFrame (E : Source.Env) (Γ : Source.RCtx) where
  invocation : Nat
  values : SLocals E.layout Γ
  captures : CaptureFrame E

def CaptureFrame.empty : CaptureFrame E := ⟨[], .nil⟩

def CaptureFrame.push (f : CaptureFrame E) (v : SVal E.layout τ) : CaptureFrame E :=
  ⟨τ :: f.types, .cons v f.values⟩

def LocalFrame.ofLocals (invocation : Nat) (l : Source.Locals E.layout Γ) : LocalFrame E Γ :=
  ⟨invocation, embedLocals l, .empty⟩

/-- A context-changing local replacement, preserving the reached capture frame. Not sub cleanup. -/
def LocalFrame.withValues (f : LocalFrame E Γ) (l : SLocals E.layout Δ) : LocalFrame E Δ :=
  ⟨f.invocation, l, f.captures⟩

def LocalFrame.set (f : LocalFrame E Γ) (i : Source.Idx Γ τ) (v : SVal E.layout τ) :
    LocalFrame E Γ := { f with values := f.values.set i v }

def LocalFrame.capture (f : LocalFrame E Γ) (v : SVal E.layout τ) : LocalFrame E Γ :=
  { f with captures := f.captures.push v }

theorem capture_head (f : CaptureFrame E) (v : SVal E.layout τ) :
    (f.push v).values.get .here = v := rfl

theorem capture_old (f : CaptureFrame E) (v : SVal E.layout τ)
    (i : Source.Idx f.types σ) : (f.push v).values.get (.there i) = f.values.get i := rfl

theorem capture_drop (f : CaptureFrame E) (v : SVal E.layout τ) :
    (f.push v).values.drop 1 = f.values := rfl

theorem frame_original (invocation : Nat) (l : Source.Locals E.layout Γ) :
    projectLocals (LocalFrame.ofLocals invocation l).values = some l :=
  projectLocals_embedLocals l

theorem frame_withValues (f : LocalFrame E Γ) (l : SLocals E.layout Δ) :
    (f.withValues l).invocation = f.invocation ∧ (f.withValues l).values = l ∧
      (f.withValues l).captures = f.captures := ⟨rfl, rfl, rfl⟩

theorem frame_withValues_self (f : LocalFrame E Γ) : f.withValues f.values = f := rfl

theorem frame_withValues_twice (f : LocalFrame E Γ) (l : SLocals E.layout Δ)
    (l' : SLocals E.layout Ξ) : (f.withValues l).withValues l' = f.withValues l' := rfl

theorem frame_set (f : LocalFrame E Γ) (i : Source.Idx Γ τ) (v : SVal E.layout τ) :
    (f.set i v).invocation = f.invocation ∧ (f.set i v).captures = f.captures ∧
      (f.set i v).values.get i = v := ⟨rfl, rfl, get_set f.values i v⟩

theorem frame_capture (f : LocalFrame E Γ) (v : SVal E.layout τ) :
    (f.capture v).invocation = f.invocation ∧ (f.capture v).values = f.values ∧
      (f.capture v).captures.values.get .here = v := ⟨rfl, rfl, rfl⟩

/-- Replacing typed current locals does not discard a capture that was already reached. -/
theorem frame_capture_withValues (f : LocalFrame E Γ) (v : SVal E.layout τ)
    (l : SLocals E.layout Δ) : (f.capture v).withValues l = (f.withValues l).capture v := rfl

/-- Projection failure is retained, not used to substitute a backing/default value. -/
theorem capture_project_failure (f : CaptureFrame E) (v : SVal E.layout τ)
    (h : project v = none) : projectLocals (f.push v).values = none := by
  simp only [CaptureFrame.push, projectLocals, h, bind, Option.bind]

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
