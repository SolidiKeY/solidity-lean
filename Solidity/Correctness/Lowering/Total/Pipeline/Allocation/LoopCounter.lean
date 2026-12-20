import Solidity.Correctness.Lowering.Total.Production
import Solidity.Correctness.Lowering.Total.Coverage
import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags

namespace Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopCounter

open Solidity.LowerKernel

private def Preserves {α : Type} (x : LowerM α) : Prop :=
  ∀ flags scope before memo value flags' after memo',
    x flags scope before memo = .ok (((value, flags'), after), memo') →
      after.1 = before.1 ∧ before.2 ≤ after.2 ∧ memo' = memo

private theorem keep_pure {α : Type} (a : α) : Preserves (pure a : LowerM α) := by
  intro _ _ _ _ _ _ _ _ run
  cases run
  exact ⟨rfl, Nat.le_refl _, rfl⟩

private theorem keep_bind {α β : Type} {x : LowerM α} {f : α → LowerM β}
    (hx : Preserves x) (hf : ∀ a, Preserves (f a)) : Preserves (x >>= f) := by
  intro flags scope before memo value flags' after memo' run
  change (do let (((v, midFlags), mid), midMemo) ← x flags scope before memo
             f v midFlags scope mid midMemo) = .ok (((value, flags'), after), memo') at run
  cases hxrun : x flags scope before memo with
  | error why => simp only [hxrun, bind, Except.bind] at run; cases run
  | ok receipt =>
    rcases receipt with ⟨⟨⟨v, midFlags⟩, mid⟩, midMemo⟩
    simp only [hxrun, bind, Except.bind] at run
    obtain ⟨hLocals, hCounter, hMemo⟩ := hx _ _ _ _ _ _ _ _ hxrun
    obtain ⟨fLocals, fCounter, fMemo⟩ := hf v _ _ _ _ _ _ _ _ run
    exact ⟨fLocals.trans hLocals, Nat.le_trans hCounter fCounter, fMemo.trans hMemo⟩

private theorem keep_get : Preserves (get : LowerM LoopFlags) := by
  intro _ _ _ _ _ _ _ _ run
  cases run
  exact ⟨rfl, Nat.le_refl _, rfl⟩

private theorem keep_set (flags : LoopFlags) : Preserves (set flags : LowerM Unit) := by
  intro _ _ _ _ _ _ _ _ run
  cases run
  exact ⟨rfl, Nat.le_refl _, rfl⟩

private theorem keep_throw {α : Type} (why : String) : Preserves (throw why : LowerM α) := by
  intro _ _ _ _ _ _ _ _ run
  cases run

private theorem keep_pure_error {α : Type} (x : Except String α) :
    Preserves (liftM (ElabM.lift x) : LowerM α) := by
  cases hx : x with
  | error why => exact keep_throw why
  | ok value => exact keep_pure value

private theorem keep_capture (base : String) : Preserves (liftM (freshCapture base) : LowerM Var) := by
  intro _ _ _ _ _ _ _ _ run
  cases run
  exact ⟨rfl, Nat.le_succ _, rfl⟩

private theorem keep_flag [FreshNames] (kind : Abrupt) : Preserves (LoopFlags.flag kind) := by
  intro flags scope before memo value flags' after memo' run
  cases flags with
  | mk brk cnt ret inLoop =>
    cases kind with
    | brk => cases brk <;> cases run <;> exact ⟨rfl, by first | exact Nat.le_refl _ | exact Nat.le_succ _, rfl⟩
    | cnt => cases cnt <;> cases run <;> exact ⟨rfl, by first | exact Nat.le_refl _ | exact Nat.le_succ _, rfl⟩
    | ret => cases ret <;> cases run <;> exact ⟨rfl, by first | exact Nat.le_refl _ | exact Nat.le_succ _, rfl⟩

private theorem keep_outside {α : Type} {x : LowerM α} (hx : Preserves x) :
    Preserves (LowerM.outside x) := by
  unfold LowerM.outside
  apply keep_bind keep_get
  intro flags
  apply keep_bind (keep_set _)
  intro _
  apply keep_bind hx
  intro value
  apply keep_bind (keep_set _)
  intro _
  exact keep_pure value

private theorem keep_flags [FreshNames] (kinds : List Abrupt) :
    Preserves (kinds.mapM fun k => do pure (RawExpr.unop .not (.name (← LoopFlags.flag k)))) := by
  induction kinds with
  | nil => exact keep_pure _
  | cons k ks ih =>
    rw [List.mapM_cons]
    apply keep_bind (keep_bind (keep_flag k) (fun _ => keep_pure _))
    intro _
    apply keep_bind ih
    intro _
    exact keep_pure _

private theorem keep_guard [FreshNames] (kinds : List Abrupt) (cond : Option RawExpr) :
    Preserves (notAny kinds cond) := by
  unfold notAny
  apply keep_bind (keep_flags kinds)
  intro names
  split <;> exact keep_pure _

set_option hygiene false in
scoped macro "loop_counter_step" : tactic => `(tactic|
  first
    | with_reducible exact keep_get
    | with_reducible apply keep_set
    | with_reducible apply keep_pure
    | with_reducible apply keep_throw
    | with_reducible apply keep_pure_error
    | with_reducible apply keep_capture
    | with_reducible apply keep_flag
    | with_reducible apply keep_guard
    | with_reducible apply keep_outside
    | with_reducible apply h
    | with_reducible apply hL
    | with_reducible apply hS
    | with_reducible apply hP
    | with_reducible apply keep_bind
    | split
    | dsimp only
    | (intro a; rcases a with ⟨_, _⟩; dsimp only)
    | intro _)

scoped macro "loop_counter_steps" : tactic => `(tactic| repeat' loop_counter_step)
scoped macro "loop_counter_tail" next:ident : tactic =>
  `(tactic| repeat' first | with_reducible apply $next | loop_counter_step)

private theorem keep_listStep [FreshNames] {L : ListCalls} {S : StmtCalls}
    (hL : ∀ rs ss, Preserves (L rs ss)) (hS : ∀ rs s, Preserves (S rs s))
    (rs : Option (List String)) (ss : List RawStmt) :
    Preserves (LowerKernel.listStep L S rs ss) := by
  cases ss <;> simp only [LowerKernel.listStep] <;> loop_counter_steps

private theorem keep_stmtStep [FreshNames] {L : ListCalls} {P : StmtCalls}
    (hL : ∀ rs ss, Preserves (L rs ss)) (hP : ∀ rs s, Preserves (P rs s))
    (rs : Option (List String)) (s : RawStmt) :
    Preserves (LowerKernel.stmtStep L P rs s) := by
  cases s <;> simp only [LowerKernel.stmtStep, stmtOutside, stmtInside,
    bind_assoc, pure_bind, bind_pure] <;> loop_counter_steps

private theorem keep_loopFinish [FreshNames] (spec : RawLoopSpec) (c : RawExpr)
    (init upd : List RawStmt) (isDo : Bool) {x : LowerM (List RawStmt × List Abrupt)}
    (h : Preserves x) : Preserves (loopFinish spec c init upd isDo x) := by
  unfold loopFinish
  with_reducible apply keep_bind keep_get
  intro outer
  with_reducible apply keep_bind (keep_set _)
  intro unused
  with_reducible apply keep_bind h
  intro out
  split
  -- Keep the shared continuations opaque while proving the preceding branch.
  -- This follows the loop-count proof's cuts through the same actual program.
  extract_lets exits before iter cond heads returns ab' afterUpdate afterContinue afterFirst
  have keepUpdate : ∀ a b c d y, Preserves (afterUpdate a b c d y) := by
    intro a b c d y
    simp -zeta only [afterUpdate]
    extract_lets afterExitGuard
    have keepExitGuard : ∀ a b c y, Preserves (afterExitGuard a b c y) := by
      intro a b c y
      simp -zeta only [afterExitGuard]
      with_reducible apply keep_bind keep_get
      intro fl
      extract_lets retX afterReturnHead afterBreakHead
      have keepReturnHead : ∀ a b y, Preserves (afterReturnHead a b y) := by
        intro a b y
        simp -zeta only [afterReturnHead]
        extract_lets spec' w afterState afterResult
        have keepState : ∀ a y, Preserves (afterState a y) := by
          intro a y
          simp -zeta only [afterState]
          with_reducible apply keep_bind (keep_set _)
          intro unused
          extract_lets afterReturn afterPlain
          have keepReturn : ∀ y, Preserves (afterReturn y) := by
            intro y
            exact keep_pure _
          clear_value afterReturn
          have keepPlain : ∀ y, Preserves (afterPlain y) := by
            intro y
            simp -zeta only [afterPlain]
            loop_counter_tail keepReturn
          clear_value afterPlain
          loop_counter_tail keepPlain
        clear_value afterState
        have keepResult : ∀ a y, Preserves (afterResult a y) := by
          intro a y
          simp -zeta only [afterResult]
          loop_counter_tail keepState
        clear_value afterResult
        loop_counter_tail keepResult
      clear_value afterReturnHead
      have keepBreakHead : ∀ a b y, Preserves (afterBreakHead a b y) := by
        intro a b y
        simp -zeta only [afterBreakHead]
        loop_counter_tail keepReturnHead
      clear_value afterBreakHead
      loop_counter_tail keepBreakHead
    clear_value afterExitGuard
    loop_counter_tail keepExitGuard
  clear_value afterUpdate
  have keepContinue : ∀ a b c d y, Preserves (afterContinue a b c d y) := by
    intro a b c d y
    simp -zeta only [afterContinue]
    loop_counter_tail keepUpdate
  clear_value afterContinue
  have keepFirst : ∀ a b c d y, Preserves (afterFirst a b c d y) := by
    intro a b c d y
    simp -zeta only [afterFirst]
    loop_counter_tail keepContinue
  clear_value afterFirst
  simp only [before, iter]
  loop_counter_tail keepFirst

private theorem keep_loopStep [FreshNames] {L : ListCalls} {P : StmtCalls}
    (hL : ∀ rs ss, Preserves (L rs ss)) (hP : ∀ rs s, Preserves (P rs s))
    (rs : Option (List String)) (s : RawStmt) :
    Preserves (LowerKernel.loopStep L P rs s) := by
  rw [← factoredStep_eq]
  unfold factoredStep
  generalize loopParts s = parts
  rcases parts with ⟨spec, c, init, upd, body, isDo⟩
  dsimp only
  split
  · simpa only [bind_pure] using hP rs (loopRewrite s)
  · exact keep_loopFinish spec c init upd isDo (hL rs body)

private theorem keep_derive [FreshNames] (n : Nat) :
    (∀ rs ss, Preserves ((derive n).list rs ss)) ∧
    (∀ rs s, Preserves ((derive n).stmt rs s)) ∧
    (∀ rs s, Preserves ((derive n).loop rs s)) := by
  induction n with
  | zero => exact ⟨fun _ _ => keep_throw _, fun _ _ => keep_throw _, fun _ _ => keep_throw _⟩
  | succ n ih => exact ⟨keep_listStep ih.1 ih.2.1, keep_stmtStep ih.1 ih.2.2, keep_loopStep ih.1 ih.2.2⟩

/-- The production lowerer never changes the incoming local context or memo,
    and its counter never moves backward, at any successful raw input. -/
theorem lowerLoops_preserves [names : FreshNames] (rs : Option (List String)) (ss output : List RawStmt)
    (scope : ElabScope) (before after : Checker.Snapshot)
    (run : (((lowerLoops rs ss).run scope).run before.locals).run before.memo =
      .ok ((output, after.locals), after.memo)) :
    after.locals.1 = before.locals.1 ∧ before.locals.2 ≤ after.locals.2 ∧ after.memo = before.memo := by
  obtain ⟨depth, found⟩ := universalProducerCorrect ⟨names, rs, ss, scope, before⟩ ⟨output, after⟩ run
  change Coverage.runAt depth rs ss scope before = .ok ((output, after.locals), after.memo) at found
  rw [Coverage.runAt_eq] at found
  cases actual : (derive depth).list rs ss {} scope before.locals before.memo with
  | error why => simp only [actual] at found; cases found
  | ok receipt =>
    rcases receipt with ⟨⟨⟨⟨raw, abrupt⟩, flags⟩, state⟩, memo⟩
    simp only [actual] at found
    cases found
    exact (keep_derive depth).1 rs ss _ _ _ _ _ _ _ _ actual

/-- The actual reserved run retains the caller locals and memo, and its final
    counter is at least the reserved floor for every successful raw input. -/
theorem reserved_lowerLoops_preserves [FreshNames] (extra : List String) (rs : Option (List String))
    (ss output : List RawStmt) (scope : ElabScope) (before after : Checker.Snapshot)
    (run : (((LoopFlags.lowerWithReservedFlags extra rs ss).run scope).run before.locals).run before.memo =
      .ok ((output, after.locals), after.memo)) :
    after.locals.1 = before.locals.1 ∧
      ValuesV2.nextIndex (LoopFlags.protectedNames extra scope before.locals.1) before.locals.2 ≤ after.locals.2 ∧
      after.memo = before.memo := by
  obtain ⟨⟨locals, start⟩, memo⟩ := before
  rw [LoopFlags.lowerWithReservedFlags_run] at run
  exact lowerLoops_preserves rs ss output scope
    ⟨(locals, ValuesV2.nextIndex (LoopFlags.protectedNames extra scope locals) start), memo⟩ after run

/-- A successful finite list derivation preserves locals and memo and cannot
    decrease the counter, for arbitrary depth and incoming flags. -/
theorem derive_list_preserves [FreshNames] (depth : Nat) (rs : Option (List String))
    (input output : List RawStmt) (abrupt : List Abrupt) (flags flags' : LoopFlags)
    (scope : ElabScope) (before after : ECtx × Nat) (memo memo' : CallMemo)
    (run : (derive depth).list rs input flags scope before memo =
      .ok ((((output, abrupt), flags'), after), memo')) :
    after.1 = before.1 ∧ before.2 ≤ after.2 ∧ memo' = memo :=
  (keep_derive depth).1 rs input flags scope before memo
    (output, abrupt) flags' after memo' run

/-- A successful finite stmt derivation preserves locals and memo and cannot
    decrease the counter, for arbitrary depth and incoming flags. -/
theorem derive_stmt_preserves [FreshNames] (depth : Nat) (rs : Option (List String))
    (input output : RawStmt) (abrupt : List Abrupt) (flags flags' : LoopFlags)
    (scope : ElabScope) (before after : ECtx × Nat) (memo memo' : CallMemo)
    (run : (derive depth).stmt rs input flags scope before memo =
      .ok ((((output, abrupt), flags'), after), memo')) :
    after.1 = before.1 ∧ before.2 ≤ after.2 ∧ memo' = memo :=
  (keep_derive depth).2.1 rs input flags scope before memo
    (output, abrupt) flags' after memo' run

/-- A successful finite loop derivation preserves locals and memo and cannot
    decrease the counter, for arbitrary depth and incoming flags. -/
theorem derive_loop_preserves [FreshNames] (depth : Nat) (rs : Option (List String))
    (input output : RawStmt) (abrupt : List Abrupt) (flags flags' : LoopFlags)
    (scope : ElabScope) (before after : ECtx × Nat) (memo memo' : CallMemo)
    (run : (derive depth).loop rs input flags scope before memo =
      .ok ((((output, abrupt), flags'), after), memo')) :
    after.1 = before.1 ∧ before.2 ≤ after.2 ∧ memo' = memo :=
  (keep_derive depth).2.2 rs input flags scope before memo
    (output, abrupt) flags' after memo' run

-- Kernel trust audits for the three public finite-derivation interfaces.
#print axioms derive_list_preserves
#print axioms derive_stmt_preserves
#print axioms derive_loop_preserves

/-- A successful production list run from arbitrary incoming flags retains
locals and memo and never decreases its fresh counter. No private predicate is
part of this public contract. -/
theorem lowerList_preserves_flags [FreshNames] (rs : Option (List String))
    (input output : List RawStmt) (abrupt : List Abrupt) (flags flags' : LoopFlags)
    (scope : ElabScope) (before after : ECtx × Nat) (memo memo' : CallMemo)
    (run : ((((lowerList rs input).run flags).run scope).run before).run memo =
      .ok ((((output, abrupt), flags'), after), memo')) :
    after.1 = before.1 ∧ before.2 ≤ after.2 ∧ memo' = memo := by
  apply derive_list_preserves (listMeasure input + 1) rs input output abrupt
    flags flags' scope before after memo memo'
  rw [derive_list_eq_lowerList _ rs input (Nat.lt_succ_self _)]
  exact run

/-- The production statement run has the same explicit counter/local/memo
contract for every flag state and successful raw statement input. -/
theorem lowerStmt_preserves_flags [FreshNames] (rs : Option (List String))
    (input output : RawStmt) (abrupt : List Abrupt) (flags flags' : LoopFlags)
    (scope : ElabScope) (before after : ECtx × Nat) (memo memo' : CallMemo)
    (run : ((((lowerStmt rs input).run flags).run scope).run before).run memo =
      .ok ((((output, abrupt), flags'), after), memo')) :
    after.1 = before.1 ∧ before.2 ≤ after.2 ∧ memo' = memo := by
  apply derive_stmt_preserves (stmtMeasure input + 1) rs input output abrupt
    flags flags' scope before after memo memo'
  rw [derive_stmt_eq_lowerStmt _ rs input (Nat.lt_succ_self _)]
  exact run

/-- The production loop run retains its counter floor from arbitrary incoming
flags, including nested loops and held noncanonical spellings. -/
theorem lowerLoop_preserves_flags [FreshNames] (rs : Option (List String))
    (input output : RawStmt) (abrupt : List Abrupt) (flags flags' : LoopFlags)
    (scope : ElabScope) (before after : ECtx × Nat) (memo memo' : CallMemo)
    (run : ((((lowerLoop rs input).run flags).run scope).run before).run memo =
      .ok ((((output, abrupt), flags'), after), memo')) :
    after.1 = before.1 ∧ before.2 ≤ after.2 ∧ memo' = memo := by
  apply derive_loop_preserves (loopMeasure input + 1) rs input output abrupt
    flags flags' scope before after memo memo'
  rw [derive_loop_eq_lowerLoop _ rs input (Nat.lt_succ_self _)]
  exact run

/-- The existing bounded counter proof, with an explicit public type for all phases.
Successful short-budget calls are covered without a measure premise. -/
theorem derive_preserves_flags [FreshNames] (depth : Nat) :
    (∀ rs input fl scope before memo value final after cache,
      (derive depth).list rs input fl scope before memo = .ok (((value, final), after), cache) →
        after.1 = before.1 ∧ before.2 ≤ after.2 ∧ cache = memo) ∧
    (∀ rs input fl scope before memo value final after cache,
      (derive depth).stmt rs input fl scope before memo = .ok (((value, final), after), cache) →
        after.1 = before.1 ∧ before.2 ≤ after.2 ∧ cache = memo) ∧
    (∀ rs input fl scope before memo value final after cache,
      (derive depth).loop rs input fl scope before memo = .ok (((value, final), after), cache) →
        after.1 = before.1 ∧ before.2 ≤ after.2 ∧ cache = memo) :=
  keep_derive depth

/-- Replays the head of a run (`get`, `set`, one call `x`): the rest runs as it would after `x`,
from the state `x` reached, when `x` is replaced by restoring its flags and returning its value. -/
private theorem replay_prefix {α β : Type} (g : LoopFlags → LoopFlags) (x : LowerM α)
    (K : LoopFlags → α → LowerM β) (flags : LoopFlags) (scope : ElabScope) (before : ECtx × Nat)
    (memo : CallMemo) (r : ((β × LoopFlags) × (ECtx × Nat)) × CallMemo)
    (run : (get >>= fun o => set (g o) >>= fun _ => x >>= K o : LowerM β) flags scope before memo = .ok r) :
    ∃ inner flMid mid memoMid, x (g flags) scope before memo = .ok (((inner, flMid), mid), memoMid) ∧
      (get >>= fun o => set (g o) >>= fun _ => (set flMid >>= fun _ => pure inner : LowerM α) >>= K o : LowerM β)
        flags scope mid memoMid = .ok r := by
  cases hx : x (g flags) scope before memo with
  | error e =>
    change (x (g flags) scope before memo >>= _) = _ at run
    rw [hx] at run
    cases run
  | ok rc =>
    obtain ⟨⟨⟨v, fl⟩, mid⟩, m⟩ := rc
    refine ⟨v, fl, mid, m, rfl, ?_⟩
    rw [← run]
    show _ = (x (g flags) scope before memo >>= _)
    rw [hx]
    rfl

/-- The fresh-name counter inside one loop (`loopFinish`): the body's lowering `x` runs first, from
the incoming counter and locals with the loop's flags set, then the emitted first flag, continue
flag, update guard, exit guard and heads. Each part keeps the locals and the memo, and the counter
only grows: from the loop's start to the body's end, and from there to the loop's end. -/
theorem loopFinish_counter_split [FreshNames] (spec : RawLoopSpec) (c : RawExpr)
    (init upd : List RawStmt) (isDo : Bool) (x : LowerM (List RawStmt × List Abrupt))
    (hx : ∀ fl scope before memo value fl' after memo', x fl scope before memo =
      .ok (((value, fl'), after), memo') → after.1 = before.1 ∧ before.2 ≤ after.2 ∧ memo' = memo)
    (flags flags' : LoopFlags) (scope : ElabScope) (before after : ECtx × Nat) (memo memo' : CallMemo)
    (out : RawStmt × List Abrupt)
    (run : loopFinish spec c init upd isDo x flags scope before memo = .ok (((out, flags'), after), memo')) :
    ∃ body flMid mid memoMid,
      x { ret := if !flags.inLoop then none else flags.ret, inLoop := true } scope before memo =
        .ok (((body, flMid), mid), memoMid) ∧
      mid.1 = before.1 ∧ before.2 ≤ mid.2 ∧ memoMid = memo ∧
      after.1 = mid.1 ∧ mid.2 ≤ after.2 ∧ memo' = memoMid := by
  unfold loopFinish at run
  obtain ⟨body, flMid, mid, memoMid, hb, hr⟩ := replay_prefix
    (fun outer => { ret := if !outer.inLoop then none else outer.ret, inLoop := true }) x _ flags scope
    before memo _ run
  have tail := keep_loopFinish spec c init upd isDo (x := set flMid >>= fun _ => pure body)
    (keep_bind (keep_set _) fun _ => keep_pure _) flags scope mid memoMid out flags' after memo'
    (by unfold loopFinish; exact hr)
  have head := hx _ scope before memo body flMid mid memoMid hb
  exact ⟨body, flMid, mid, memoMid, hb, head.1, head.2.1, head.2.2, tail⟩

#print axioms loopFinish_counter_split
end Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopCounter
