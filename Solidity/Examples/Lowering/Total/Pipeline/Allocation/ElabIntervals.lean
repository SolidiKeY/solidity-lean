import Solidity.Correctness.Lowering.Total.Production
import Solidity.Goals.ElabTotal

/-! # Controls: elaboration-side fresh-counter facts

The knot is `partial`, so no kernel check runs it. The controls run the
elaborator's total terms (`freshCapture`, `CallMemo.enter`/`leave` through
`bracket`, `runFrom`) with a stand-in body `twoLocals`: state transitions, not
runs of `elabCallRetCore`. -/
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

/-- The same callee reused, the caller at `15`: it issues the first call's
identifiers (`10, 11`); memo unchanged, the caller's counter is `max 12 15`. -/
example (sc : ElabScope) (Γ : ECtx) :
    run (bracket true "f" false twoLocals) sc (Γ, 15)
        { starts := [(calleeKey "f" false sc, 10)] } =
      .ok (((.fresh "se" 10, .fresh "mv" 11), (Γ, 15)),
        { starts := [(calleeKey "f" false sc, 10)] }) := by
  refine (bracket_ran _ _ _ _ _ _ _ _ _ _ _ _).2 (.inr (.inr ⟨rfl, 10, 12, ?_, rfl, rfl⟩))
  simp only [lookupBy, ↓reduceIte]

/-- A recursive frame's run shape (`runFrom`, then the caller's counter set to its
end): the nested run has an empty memo; the caller keeps its locals. Stand-in body. -/
example (sc : ElabScope) (Γc Γf : ECtx) (m : CallMemo) :
    run (do
        let (_, (_, kEnd)) ← ElabM.lift (twoLocals.runFrom sc (Γf, 5))
        modify fun (Γ, _) => (Γ, kEnd)
        freshCapture "se") sc (Γc, 5) m = .ok ((.fresh "se" 7, (Γc, 8)), m) := rfl

/-- A temporary declared and never read still takes its index (`se3`). -/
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

/-- The counter predicate, in the shape of `ElabKernelInduction`'s predicates. -/
def growQ {α β : Type} : α → ElabScope → ECtx × Nat → β → ECtx × Nat → Prop :=
  fun _ _ st _ st' => st.2 ≤ st'.2

/-- **The step of `ElabKernelInduction` at the counter predicate is false**: five
fields that never succeed, an `elabBranch` that rewinds; the arm at `{ }` lowers it. -/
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

/-- `CallMemo.enter` alone lowers the counter at a memo hit (from `15` to the
recorded `10`): no floor at `15`; the bracket restores it (`above_bracket`). -/
example (sc : ElabScope) : ¬ Above 15 (CallMemo.enter true "f" false) := fun h =>
  absurd (h sc ([], 15) { starts := [(calleeKey "f" false sc, 10)] } (some 10, 15) ([], 10)
    { starts := [(calleeKey "f" false sc, 10)] } (Nat.le_refl _)
    ((Solidity.Correctness.Lowering.Total.Pipeline.Allocation.enter_run true "f" false sc [] 15 _).trans
      (by simp only [lookupBy, ↓reduceIte]; rfl))) (by decide)

/-- The floors proved so far, toward the step of `elabKernelTotalV2`. -/
example [FreshNames] (C : Contract) : True := by
  have _ := @above_iff_le; have _ := @elabCallRetWith_above; have _ := @hoistTop_above
  have _ := @branch_above; have _ := @loopExpr_above; have _ := @narrowCapture_above
  have _ := @abiMem_above; have _ := @simpleOf_above; have _ := @enumCapture_above
  have _ := @addressCapture_above; have _ := @castCapture_above; have _ := @forceArg_above
  have _ := @canDiscardArg_above; have _ := @hoistArgs_above; have _ := @abiDecode_above
  have _ := @scope_above; have _ := @elabCall_above; have _ := @storageCall_above
  have _ := @inlinedBody_above
  have _ := @elabSize_above; have _ := @elabNewTy_above; have _ := @elabIncTarget_above
  have _ := @eagerArgs_above; have _ := @above_liftM_bind; have _ := @hoistBinop_above
  -- arms of `hoistWith`, by the folded expression's head
  have _ := @hoistWith_field_above; have _ := @hoistWith_index_above
  have _ := @hoistWith_binop_above; have _ := @hoistWith_unop_above
  have _ := @hoistWith_incDec_above; have _ := @hoistWith_named_above
  have _ := @hoistWith_modular_above; have _ := @hoistWith_newArr_above
  have _ := @hoistWith_tuple_above; have _ := @hoistWith_assign_above
  have _ := @hoistWith_opAssign_above
  have _ := @hoistWith_bytesIndex_above; have _ := @hoistWith_sliceIndex_above
  have _ := @hoistWith_sliceAt_above; have _ := @hoistWith_sliceLength_above
  have _ := @hoistWith_sliceDecode_above; have _ := @hoistWith_sliceCopy_above
  have _ := @hoistWith_array_above; have _ := @sliceElementCopy_above
  have _ := @hoistWith_ternary_above; have _ := @above_ite; have _ := @above_dite
  have _ := @hoistWith_above_of_call; have _ := @hoistWith_general_above
  have _ := @hoistWith_call_above; have _ := @hoistWith_above
  have _ := @abiMarks_above; have _ := @hoistERC_above; have _ := @hoistHash_above
  have _ := @elabCtor_above; have _ := @extDispatch_above; have _ := @extCallStmt_above
  have _ := @above_throw; have _ := @above_modify; have _ := @above_getMemo; have _ := @above_read
  have _ := @above_modifyMemo; have _ := @above_forIn; have _ := @above_liftM; have _ := @above_set
  have _ := @above_get; have _ := @above_withReader; have _ := @nctx_above; have _ := @ctx_above
  trivial

/-- The exports for w3l-allocation-complete. -/
example [FreshNames] (C : Contract) : True := by
  have _ := @elabCallRet_hit_le _ C; have _ := @inlinedBody_ran _ C; have _ := @elabCallRet_ran _ C
  have _ := @fresh_spelling_inj; have _ := @freshCapture_ran; have _ := @calleeBody_keeps _ C
  have _ := @keeps_pure; have _ := @keeps_throw; have _ := @keeps_lift; have _ := @keeps_forIn
  have _ := @keeps_freshCapture; have _ := @keeps_read; have _ := @renameStmts_keeps
  have _ := @lowerLoops_keeps; trivial

/-- The whole of `hoistWith` at one record: only the floors of `abiDecodeWith`
and of `rc.fnMemoryDispatch` are asked beside the record's floors. -/
example [FreshNames] (C : Contract) (n : Nat) (rc : ElabRec C) (hr : HoistFloors C n rc)
    (hd : ∀ g l, Above n (abiDecodeWith C rc.hoist rc.abiMemBytes rc.elabStmtsP rc.abiDecodeBytes g l))
    (hm : ∀ a b c, Above n (rc.fnMemoryDispatch a b c))
    (e : RawExpr) : Above n (hoistWith C rc e) := hoistWith_above C n rc hr hd hm e

end Solidity.Examples.Lowering.Total.Pipeline.Allocation.ElabIntervals
