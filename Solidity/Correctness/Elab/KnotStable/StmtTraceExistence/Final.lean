import Solidity.Correctness.Elab.KnotStable.StmtConditional

/-! A necessary condition on witnesses for the frozen statement trace interface.
This exposes the caught-callback obstruction without changing the relation. -/
namespace Solidity.ElabAgree.StmtTraceExistence
open Semantics ElabV2

/-- A successful trace under an everywhere-refusing knot cannot have observed
a callback: its result must agree with every replacement knot, at the exact
initial reader, state and memo. Caught failures require an additional trace rule. -/
theorem trace_error_success_agree {C : Contract} {k : DecodeKnot C}
    {β : Type} {F : DecodeKnot C → ElabM β} {sc st memo sites}
    (trace : DecodeTrace C k F sc st memo sites)
    (bad : ∀ i scope state store, k i scope state store = .error "bottom")
    (other : DecodeKnot C) :
    ∀ out, F k sc st memo = .ok out → F k sc st memo = F other sc st memo := by
  induction trace with
  | constant => intro _ _; rfl
  | call i sc st memo =>
      intro out h
      have contra := (bad i sc st memo).symm.trans h
      cases contra
  | @bindError β γ F G sc st memo es err prior failed ih =>
      intro out h
      change (do let ((v, next), nextMemo) ← F k sc st memo
                 G k v sc next nextMemo) = .ok out at h
      simp only [failed, bind, Except.bind] at h
      cases h
  | @bindOk β γ F G sc st memo es v next nextMemo fs prior returned suffix ihPrefix ihSuffix =>
      intro out h
      have hp := ihPrefix _ returned
      have hq : G k v sc next nextMemo = .ok out := by
        change (do let ((v, next), nextMemo) ← F k sc st memo
                   G k v sc next nextMemo) = .ok out at h
        simpa only [returned, bind, Except.bind] using h
      have hg := ihSuffix out hq
      change (do let ((v, next), nextMemo) ← F k sc st memo
                 G k v sc next nextMemo) =
        (do let ((v, next), nextMemo) ← F other sc st memo
            G other v sc next nextMemo)
      simpa only [← hp, returned, bind, Except.bind] using hg
  | reader f inner ih => exact ih
end Solidity.ElabAgree.StmtTraceExistence
