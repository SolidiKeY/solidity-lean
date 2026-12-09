import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals

/-! # Controls: elaboration-side fresh-counter facts

The knot is `partial`, so no kernel check runs it. The controls run the
elaborator's total terms (`freshCapture`, `CallMemo.enter`/`leave` through
`bracket`, `renameStmts`, `runFrom`) with a stand-in body `twoLocals`; they
show the state transitions, not runs of `elabCallRetCore`.
`grows_step_refuted`: the step of `ElabKernelInduction` instantiated at the
counter predicate is false, so (a) is not obtained by that instantiation. -/
namespace Solidity.Examples.Lowering.Total.Pipeline.Allocation.ElabIntervals

open Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals
open Solidity.Goals (ElabSat)
open Semantics

/-- A stand-in callee body allocating two identifiers. -/
def twoLocals : ElabM (Var × Var) := do
  let a ← freshCapture "se"
  let b ← freshCapture "mv"
  pure (a, b)

/-- A capture inside a nested unshared call: the inner capture takes the next
index after the outer one's; both lie in `[7, 9)`. -/
example (sc : ElabScope) (Γ : ECtx) (m : CallMemo) :
    run (bracket false "f" false (do
        let a ← freshCapture "se"
        let b ← bracket false "g" false (freshCapture "se")
        pure (a, b))) sc (Γ, 7) m =
      .ok (((.fresh "se" 7, .fresh "se" 8), (Γ, 9)), m) := rfl

/-- A cold-memo callee from `10`: identifiers `10, 11`, the start recorded. -/
example (sc : ElabScope) (Γ : ECtx) :
    run (bracket true "f" false twoLocals) sc (Γ, 10) {} =
      .ok (((.fresh "se" 10, .fresh "mv" 11), (Γ, 12)),
        { starts := [(calleeKey "f" false sc, 10)] }) := rfl

/-- The same callee reused, the caller at `15`: numbered from the recorded
start, it issues the first call's identifiers (`10, 11`, below `15`); the memo
is unchanged and the caller's counter is `max 12 15`. -/
example (sc : ElabScope) (Γ : ECtx) :
    run (bracket true "f" false twoLocals) sc (Γ, 15)
        { starts := [(calleeKey "f" false sc, 10)] } =
      .ok (((.fresh "se" 10, .fresh "mv" 11), (Γ, 15)),
        { starts := [(calleeKey "f" false sc, 10)] }) := by
  refine (bracket_ran _ _ _ _ _ _ _ _ _ _ _ _).2 (.inr (.inr ⟨rfl, 10, 12, ?_, rfl, rfl⟩))
  simp only [lookupBy, ↓reduceIte]

/-- A recursive frame's run shape (`runFrom sc' (Γf, k₁)`, then the caller's
counter set to its end): the nested run starts from an empty memo whatever the
caller's, and the caller keeps its locals. Stand-in body. -/
example (sc : ElabScope) (Γc Γf : ECtx) (m : CallMemo) :
    run (do
        let (_, (_, kEnd)) ← ElabM.lift (twoLocals.runFrom sc (Γf, 5))
        modify fun (Γ, _) => (Γ, kEnd)
        freshCapture "se") sc (Γc, 5) m = .ok ((.fresh "se" 7, (Γc, 8)), m) := rfl

/-- A temporary declared and never read still takes its index: `se3` is in no
output and the next identifier is `se4`. -/
example (sc : ElabScope) (Γ : ECtx) (m : CallMemo) :
    run (do let _ ← freshCapture "se"; freshCapture "se") sc (Γ, 3) m =
      .ok ((.fresh "se" 4, (Γ, 5)), m) := rfl

/-- The probe shape (`let st ← get; …; set st`): a capture rolled back is
issued again, so two allocation events of one run can share an index. -/
example (sc : ElabScope) (Γ : ECtx) (m : CallMemo) :
    run (do
        let st ← get
        let probe ← freshCapture "se"
        set st
        let kept ← freshCapture "se"
        pure (probe, kept)) sc (Γ, 3) m = .ok (((.fresh "se" 3, .fresh "se" 3), (Γ, 4)), m) := rfl

/-- Callee-local rebinding by the actual `renameStmts`: one local, index `3`. -/
example [FreshNames] (T : RawTy) (sc : ElabScope) (Γ : ECtx) (m : CallMemo) :
    run (renameStmts [] [.decl T "x" none]) sc (Γ, 3) m =
      .ok (([.decl T (toString (Var.fresh "se" 3)) none], (Γ, 4)), m) := by
  simp only [renameStmts_decl, renameStmts_nil]; rfl

/-- The counter predicate, in the shape of `ElabKernelInduction`'s predicates. -/
def growQ {α β : Type} : α → ElabScope → ECtx × Nat → β → ECtx × Nat → Prop :=
  fun _ _ st _ st' => st.2 ≤ st'.2

/-- **The step of `ElabKernelInduction` at the counter predicate is false**: at
a record whose five constrained fields never succeed and whose `elabBranch`
rewinds the counter, the `elabStmt1With` arm at `{ }` lowers it. -/
theorem grows_step_refuted [FreshNames] (C : Contract) :
    ¬ ∀ r : ElabRec C, ElabSat growQ r.hoist → ElabSat growQ r.hoistStmt →
      ElabSat growQ r.elabStmtP → ElabSat growQ r.elabStmt1 → ElabSat growQ r.elabStmtsP →
      ElabSat growQ (elabStmt1With C r) := by
  intro step
  have never {α β : Type} (e : String) : ElabSat growQ (fun _ : α => (throw e : ElabM β)) :=
    fun _ _ _ _ _ ⟨_, _, h⟩ => nomatch h
  exact Nat.not_succ_le_zero 0 <| step
    { elabRec C () with
      hoist := fun _ => throw "", hoistStmt := fun _ => throw "", elabStmtP := fun _ => throw "",
      elabStmt1 := fun _ => throw "", elabStmtsP := fun _ => throw "",
      elabBranch := fun _ => do modify fun (Γ, _) => (Γ, 0); pure [] }
    (never "") (never "") (never "") (never "") (never "")
    (.block []) { funs := [] } ([], 1) [] ([], 0) ⟨{}, {}, rfl⟩

/-- The exports for w3l-allocation-complete, at the actual knot and at every
record: memo-hit growth from `hk`, the inlined body's caller locals, spellings. -/
example [FreshNames] (C : Contract) : True := by
  have _ := @elabCallRet_hit_le _ C; have _ := @inlinedBody_ran _ C; have _ := @elabCallRet_ran _ C
  have _ := @fresh_spelling_inj; have _ := @freshCapture_ran; have _ := @calleeBody_keeps _ C
  -- the closure lemmas the proofs apply through tactic macros
  have _ := @keeps_pure; have _ := @keeps_throw; have _ := @keeps_lift; have _ := @keeps_forIn
  have _ := @keeps_freshCapture; have _ := @keeps_read; have _ := @renameStmts_keeps'
  have _ := @lowerLoops_keeps; have _ := @counter_le_of_step _ C; trivial

end Solidity.Examples.Lowering.Total.Pipeline.Allocation.ElabIntervals
