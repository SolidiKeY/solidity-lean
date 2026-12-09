import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals

/-!
# Controls: elaboration-side fresh-counter facts

The knot (`elabStmtP`, `elabCallRet`) is `partial`, so no kernel check runs it.
The controls run the elaborator's own total terms (`freshCapture`,
`CallMemo.enter`/`leave` through `bracket`, `renameStmts`, the nested
`runFrom` a recursive frame uses) from concrete states, and apply the
theorems to arbitrary runs of the knot.

`grows_step_refuted` is the kernel-checked reason facts (a)–(d) are not derived
for whole runs: the step of `ElabKernelInduction` at the counter predicate is
false, at a record whose five constrained fields never succeed.
-/
namespace Solidity.Examples.Lowering.Total.Pipeline.Allocation.ElabIntervals

open Solidity.Correctness.Lowering.Total.Pipeline.Allocation
open Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals
open Solidity.Goals (ElabSat elabKernelTotal)
open Semantics

/-! ## A capture inside a nested call -/

/-- Unshared brackets do not move the counter: the inner callee's capture is
the next index after the outer one's, and both lie in `[7, 9)`. -/
example (sc : ElabScope) (Γ : ECtx) (m : CallMemo) :
    run (bracket false "f" false (do
        let a ← freshCapture "se"
        let b ← bracket false "g" false (freshCapture "se")
        pure (a, b))) sc (Γ, 7) m =
      .ok (((.fresh "se" 7, .fresh "se" 8), (Γ, 9)), m) := rfl

/-- The same through `bracket_ran`: any unshared bracket's run is its core's. -/
example (x : ElabM Var) (sc : ElabScope) (Γ Γ' : ECtx) (n n' : Nat) (m m' : CallMemo) (v : Var)
    (h : run (bracket false "g" false x) sc (Γ, n) m = .ok ((v, (Γ', n')), m')) :
    run x sc (Γ, n) m = .ok ((v, (Γ', n')), m') := by
  rcases (bracket_ran _ _ _ _ _ _ _ _ _ _ _ _).1 h with ⟨_, h⟩ | ⟨c, _⟩ | ⟨c, _⟩
  · exact h
  · cases c
  · cases c

/-! ## A cold-memo callee, and the same callee reused from the memo -/

/-- A callee's body allocating two identifiers. -/
def twoLocals : ElabM (Var × Var) := do
  let a ← freshCapture "se"
  let b ← freshCapture "mv"
  pure (a, b)

/-- First shared call from `10`: identifiers `10, 11`, the start `10` recorded. -/
theorem cold (sc : ElabScope) (Γ : ECtx) :
    run (bracket true "f" false twoLocals) sc (Γ, 10) {} =
      .ok (((.fresh "se" 10, .fresh "mv" 11), (Γ, 12)),
        { starts := [(calleeKey "f" false sc, 10)] }) := rfl

/-- The reused call, after the caller advanced to `15`: the body is numbered
from the recorded start again, so it issues the *first call's* identifiers
(`10, 11`, below the caller's `15`: outside `[15, 15)`), the memo is
unchanged and the caller's counter is restored to its high-water mark. -/
theorem reused (sc : ElabScope) (Γ : ECtx) :
    run (bracket true "f" false twoLocals) sc (Γ, 15)
        { starts := [(calleeKey "f" false sc, 10)] } =
      .ok (((.fresh "se" 10, .fresh "mv" 11), (Γ, 15)),
        { starts := [(calleeKey "f" false sc, 10)] }) := by
  refine (bracket_ran _ _ _ _ _ _ _ _ _ _ _ _).2 (.inr (.inr ⟨rfl, 10, 12, ?_, rfl, rfl⟩))
  simp only [lookupBy, ↓reduceIte]

/-- A reused body longer than the caller's lead moves the counter past it:
`max end n`, here from a caller at `11`. -/
example (sc : ElabScope) (Γ : ECtx) :
    run (bracket true "f" false twoLocals) sc (Γ, 11)
        { starts := [(calleeKey "f" false sc, 10)] } =
      .ok (((.fresh "se" 10, .fresh "mv" 11), (Γ, 12)),
        { starts := [(calleeKey "f" false sc, 10)] }) := by
  refine (bracket_ran _ _ _ _ _ _ _ _ _ _ _ _).2 (.inr (.inr ⟨rfl, 10, 12, ?_, rfl, rfl⟩))
  simp only [lookupBy, ↓reduceIte]

/-- So a caller's capture taken between the calls (`se11` here, live after the
second call) is spelled like the reused body's local of the same base: (c)
across a memo hit holds only by the callee's locals ending with its call. -/
example (sc : ElabScope) (Γ : ECtx) :
    run (do
        let caller ← freshCapture "mv"
        let callee ← bracket true "f" false twoLocals
        pure (caller, callee.2)) sc (Γ, 11) { starts := [(calleeKey "f" false sc, 10)] } =
      .ok (((.fresh "mv" 11, .fresh "mv" 11), (Γ, 12)),
        { starts := [(calleeKey "f" false sc, 10)] }) := by
  refine (bind_ran _ _ _ _ _ _).2 ⟨_, _, _, rfl, (bind_ran _ _ _ _ _ _).2
    ⟨(.fresh "se" 10, .fresh "mv" 11), (Γ, 12), _, ?_, rfl⟩⟩
  refine (bracket_ran _ _ _ _ _ _ _ _ _ _ _ _).2 (.inr (.inr ⟨rfl, 10, 12, ?_, rfl, rfl⟩))
  simp only [lookupBy, ↓reduceIte]

/-- The actual `elabCallRet` at a memo hit never lowers the caller's counter. -/
example [FreshNames] (C : Contract) (hk : elabKernelTotal) (sc : ElabScope) (Γ Γ' : ECtx)
    (n n' start : Nat) (m m' : CallMemo)
    (r : SProg C × Option (NCtx × RefTy × Var × Bool) × List (Var × LocalTy))
    (shared : sharedAt C sc "f" false false = true)
    (hit : lookupBy (calleeKey "f" (false || sc.selfFrame) sc) m.starts = some start)
    (h : run (elabCallRet C "f" [] none) sc (Γ, n) m = .ok ((r, (Γ', n')), m')) : n ≤ n' :=
  elabCallRet_hit_le C hk "f" [] none 256 false false false false sc Γ Γ' n n' start m m' r
    shared hit h

/-! ## A recursive frame -/

/-- A frame's body is elaborated by a nested run from the counter `k₁` taken
before it, with an empty memo (`elabCallRetCore`: `(elabStmtsP body).runFrom
sc' (Γf, k₁)`): every depth issues the same identifiers, whatever the caller's
memo and whatever the frame below allocated. -/
example (sc sc' : ElabScope) (Γf : ECtx) :
    twoLocals.runFrom sc (Γf, 5) = .ok ((.fresh "se" 5, .fresh "mv" 6), (Γf, 7)) ∧
    twoLocals.runFrom sc' (Γf, 5) = .ok ((.fresh "se" 5, .fresh "mv" 6), (Γf, 7)) :=
  ⟨rfl, rfl⟩

/-- The caller then continues from the frame's end (`modify fun (Γc, _) => (Γc,
kEnd)`), keeping its own locals: the frame's interval is `[k₁, kEnd)`. -/
example (sc : ElabScope) (Γc Γf : ECtx) (m : CallMemo) :
    run (do
        let (_, (_, kEnd)) ← ElabM.lift (twoLocals.runFrom sc (Γf, 5))
        modify fun (Γ, _) => (Γ, kEnd)
        freshCapture "se") sc (Γc, 5) m = .ok ((.fresh "se" 7, (Γc, 8)), m) := rfl

/-! ## A temporary declared and never read -/

/-- A dropped capture still takes its index: `se3` occurs in no output, and
the next identifier is `se4`. The interval `[3, 5)` counts it. -/
example (sc : ElabScope) (Γ : ECtx) (m : CallMemo) :
    run (do let _ ← freshCapture "se"; freshCapture "se") sc (Γ, 3) m =
      .ok ((.fresh "se" 4, (Γ, 5)), m) := rfl

/-- The probe pattern of `hoistWith` (`let st ← get; …; set st`): a capture
taken and rolled back is issued again. Allocation events of one run are not
injective; only the kept ones are. -/
example (sc : ElabScope) (Γ : ECtx) (m : CallMemo) :
    run (do
        let st ← get
        let probe ← freshCapture "se"
        set st
        let kept ← freshCapture "se"
        pure (probe, kept)) sc (Γ, 3) m = .ok (((.fresh "se" 3, .fresh "se" 3), (Γ, 4)), m) := rfl

/-! ## Callee-local rebinding -/

/-- The actual `renameStmts`: two callee locals take the next two indices; the
second declaration reads the first under its new name. -/
example [FreshNames] (T : RawTy) (sc : ElabScope) (Γ : ECtx) (m : CallMemo) :
    run (renameStmts [] [.decl T "x" none, .decl T "y" (some (.name "x"))]) sc (Γ, 3) m =
      .ok (([.decl T (toString (Var.fresh "se" 3)) none,
          .decl T (toString (Var.fresh "se" 4))
            (some (RawExpr.rename [("x", toString (Var.fresh "se" 3))] (.name "x")))],
        (Γ, 5)), m) := by
  simp only [renameStmts_decl, renameStmts_nil]; rfl

/-- Every successful preparation of a callee's body keeps the caller's locals
and memo, and its identifiers are numbered from the counter it started at. -/
example [FreshNames] (C : Contract) (d : FunDecl) (ρ : List (String × String)) (Γf : ECtx)
    (sc : ElabScope) (st st' : ECtx × Nat) (m m' : CallMemo) (body : List RawStmt)
    (h : run (calleeBody C d ρ false false Γf) sc st m = .ok ((body, st'), m')) :
    st'.1 = st.1 ∧ st.2 ≤ st'.2 ∧ m' = m :=
  calleeBody_keeps C d ρ false false Γf sc st m body st' m' h

/-- After any inlined body, at any record, the caller's locals are the ones
passed in, and the body ran from the counter its preparation ended at. -/
example [FreshNames] (C : Contract) (rc : ElabRec C) (d : FunDecl) (Γ Γf : ECtx)
    (sc : ElabScope) (st st' : ECtx × Nat) (m m' : CallMemo) (P : SProg C)
    (h : run (inlinedBody C rc "f" d [] false false false [] st.2 Γ Γf) sc st m =
      .ok ((P, st'), m')) : st'.1 = Γ := by
  obtain ⟨_, _, _, _, _, _, _, rfl⟩ := (inlinedBody_ran C rc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).1 h
  rfl

/-- Two supported spellings of distinct indices differ. -/
example [FreshNames] : toString (Var.fresh "se" 3) ≠ toString (Var.fresh "se" 4) :=
  fun h => absurd (fresh_spelling_inj (by decide) (by decide) h).2 (by decide)

/-! ## Why whole runs are not covered: the induction step is false -/

section Obstruction

variable [FreshNames] (C : Contract)

/-- The counter predicate, in the shape of `ElabKernelInduction`'s predicates. -/
def growQ {α β : Type} : α → ElabScope → ECtx × Nat → β → ECtx × Nat → Prop :=
  fun _ _ st _ st' => st.2 ≤ st'.2

/-- A record whose five constrained fields always fail and whose `elabBranch`
rewinds the counter. -/
def rewinding : ElabRec C :=
  { elabRec C () with
    hoist := fun _ => throw "", hoistStmt := fun _ => throw "", elabStmtP := fun _ => throw "",
    elabStmt1 := fun _ => throw "", elabStmtsP := fun _ => throw "",
    elabBranch := fun _ => do modify fun (Γ, _) => (Γ, 0); pure [] }

/-- **The step of `ElabKernelInduction` fails at the counter predicate**: the
five hypotheses hold of `rewinding` (vacuously), yet its `elabStmt1With` arm
at `{ }` calls the unconstrained `elabBranch` and lowers the counter. So (a)
for whole runs does not follow from that clause as stated. -/
theorem grows_step_refuted :
    ¬ ∀ r : ElabRec C, ElabSat growQ r.hoist → ElabSat growQ r.hoistStmt →
      ElabSat growQ r.elabStmtP → ElabSat growQ r.elabStmt1 → ElabSat growQ r.elabStmtsP →
      ElabSat growQ (elabStmt1With C r) := by
  intro step
  have never {α β : Type} (e : String) : ElabSat growQ (fun _ : α => (throw e : ElabM β)) :=
    fun _ _ _ _ _ ⟨_, _, h⟩ => nomatch h
  have bad := step (rewinding C) (never "") (never "") (never "") (never "") (never "")
    (.block []) { funs := [] } ([], 1) [] ([], 0) ⟨{}, {}, rfl⟩
  exact Nat.not_succ_le_zero 0 bad

end Obstruction

/-- info: 'Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals.elabCallRet_ran' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in #print axioms elabCallRet_ran

-- Standard axioms only (`Classical.choice` enters with the landed `lowerLoops_preserves`).
/-- info: 'Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals.calleeBody_keeps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms calleeBody_keeps

/-- info: 'Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals.inlinedBody_ran' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in #print axioms inlinedBody_ran

/-- info: 'Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals.bracket_ran' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in #print axioms bracket_ran

/-- info: 'Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals.elabStmtsP_ran' depends on axioms: [propext] -/
#guard_msgs in #print axioms elabStmtsP_ran

/-- info: 'Solidity.Examples.Lowering.Total.Pipeline.Allocation.ElabIntervals.grows_step_refuted' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in #print axioms grows_step_refuted

end Solidity.Examples.Lowering.Total.Pipeline.Allocation.ElabIntervals
