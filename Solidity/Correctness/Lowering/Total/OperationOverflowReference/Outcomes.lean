import Solidity.Correctness.Lowering.Total.OperationOverflowReference.History

/-! Typed outcomes and state/error algebra only; no catch, cleanup or evaluator policy. -/
namespace Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
variable {E : Source.Env}

structure CheckFailure (E : Source.Env) where
  visit : Visit E
  input : CheckInput E
  before : SomeSnapshot E
  after : SomeSnapshot E

inductive StageHalt (E : Source.Env) where
  | source : Source.Halt → StageHalt E
  | refused : CheckFailure E → StageHalt E
  | assertion : CheckFailure E → StageHalt E

inductive StageOut (E : Source.Env) (Γ Δ : Source.RCtx) where
  | normal : SLocals E.layout Δ → StageOut E Γ Δ
  | ret : SLocals E.layout Γ → StageOut E Γ Δ
  | brk : SLocals E.layout Γ → StageOut E Γ Δ
  | cont : SLocals E.layout Γ → StageOut E Γ Δ

abbrev SM (E : Source.Env) (Γ : Source.RCtx) :=
  ExceptT (StageHalt E) (StateM (StageState E Γ))

def SM.halt (h : StageHalt E) : SM E Γ α := throw h

/-- Inject an already computed pure Source result, without executing Source state operations. -/
def SM.liftSource (r : Source.R α) : SM E Γ α :=
  match r with
  | .ok a => pure a
  | .error h => SM.halt (.source h)

theorem source_ne_refused (h : Source.Halt) (f : CheckFailure E) :
    StageHalt.source h ≠ .refused f := by intro he; cases he

theorem source_ne_assertion (h : Source.Halt) (f : CheckFailure E) :
    StageHalt.source h ≠ .assertion f := by intro he; cases he

theorem refused_ne_assertion (f g : CheckFailure E) :
    StageHalt.refused f ≠ .assertion g := by intro he; cases he

theorem sm_pure_run (a : α) (s : StageState E Γ) :
    (pure a : SM E Γ α).run s = (.ok a, s) := rfl

theorem sm_halt_run (h : StageHalt E) (s : StageState E Γ) :
    (SM.halt h : SM E Γ α).run s = (.error h, s) := rfl

theorem sm_liftSource_run (r : Source.R α) (s : StageState E Γ) :
    (SM.liftSource r).run s = (r.mapError StageHalt.source, s) := by cases r <;> rfl

/-- The state reached before failure is returned; the continuation is not executed. -/
theorem sm_bind_run (m : SM E Γ α) (k : α → SM E Γ β) (s : StageState E Γ) :
    (m >>= k).run s = match m.run s with
      | (.ok a, reached) => (k a).run reached
      | (.error h, reached) => (.error h, reached) := by
  rw [ExceptT.run_bind]
  show StateT.bind (ExceptT.run m) _ s = _
  simp only [StateT.bind]
  show (match ExceptT.run m s with | (r, reached) => _) = _
  rcases ExceptT.run m s with ⟨r, reached⟩
  cases r <;> rfl

theorem sm_bind_error (m : SM E Γ α) (k : α → SM E Γ β) (s t : StageState E Γ)
    (h : StageHalt E) (hr : m.run s = (.error h, t)) :
    (m >>= k).run s = (.error h, t) := by rw [sm_bind_run, hr]

theorem sm_bind_ok (m : SM E Γ α) (k : α → SM E Γ β) (s t : StageState E Γ)
    (a : α) (hr : m.run s = (.ok a, t)) : (m >>= k).run s = (k a).run t := by
  rw [sm_bind_run, hr]

end Solidity.Correctness.Lowering.Total.OperationOverflowReference.Candidate
