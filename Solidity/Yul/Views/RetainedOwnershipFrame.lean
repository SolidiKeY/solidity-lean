import Solidity.Yul.Views.RetainedOwnershipSub

namespace Solidity.Yul.Views

/-- History checkpoint uses the exact caller prefix, independently of the
source and residual journal lengths. A raw write itself forms no references.
Caller history survives local suspension. Capturing ALL producer events and
proving escape completeness are separate open instrumentation obligations. -/
structure RetainedCallSnapshot {E τ b child active a} (layout : @RetainedArrayLayout E τ b child active a) where
  physical : ResidualFrame
  callerHistory : RetainedIndexHistory layout

def retainedEnter {E τ b child active a} {layout : @RetainedArrayLayout E τ b child active a}
    (s : ResidualCompanion E.layout E.lay E.lay complementCarrierOwnership) (history : RetainedIndexHistory layout)
    (caller : Roadmap.Address) (amount : Roadmap.Word) (input : Roadmap.Bytes) (static : Bool) : RetainedCallSnapshot layout :=
  ⟨companionEnter s a caller amount input static,history⟩
def retainedRollback {E τ b child active a} {layout : @RetainedArrayLayout E τ b child active a}
    (f : RetainedCallSnapshot layout) (s : ResidualCompanion E.layout E.lay E.lay complementCarrierOwnership)
    (_history : RetainedIndexHistory layout) := (companionRollback f.physical s,f.callerHistory)
def retainedCommit {E τ b child active a} {layout : @RetainedArrayLayout E τ b child active a}
    (f : RetainedCallSnapshot layout) (s : ResidualCompanion E.layout E.lay E.lay complementCarrierOwnership)
    (history : RetainedIndexHistory layout) := (companionCommit f.physical s,history)

/-- Reverting the frame undoes the write and every event recorded since entry. A child
frame is the case where `p` is the child's write and `p.before` the parent's `after`. -/
theorem Generic.CheckedWrite.retained_rollback {E Γ F written value s r}
    (p : @Generic.CheckedWrite E Γ F written value s r) (static : F.static=false)
    {τ b child active} {layout : @RetainedArrayLayout E τ b child active F.this} (history events : RetainedIndexHistory layout) :
    retainedRollback (retainedEnter p.before history F.this 0 [] false) p.after (history++events)=(p.before,history) :=
  congrArg (·,history) (p.rollback static F.this 0 [])

theorem Generic.CheckedWrite.retained_outer_rollback {E Γ F written value s r}
    (p : @Generic.CheckedWrite E Γ F written value s r) {qslot qvalue}
    (childWrite : Generic.CheckedWrite F qslot qvalue p.step.1.2 p.step.2) (static : F.static=false)
    {τ b child active} {layout : @RetainedArrayLayout E τ b child active F.this} (history events : RetainedIndexHistory layout) :
    let committed := retainedCommit (retainedEnter p.after history F.this 0 [] false) childWrite.after (history++events)
    retainedRollback (retainedEnter p.before history F.this 0 [] false) committed.1 committed.2=(p.before,history) :=
  congrArg (·,history) (p.committed_child_outer_rollback childWrite static)

end Solidity.Yul.Views
