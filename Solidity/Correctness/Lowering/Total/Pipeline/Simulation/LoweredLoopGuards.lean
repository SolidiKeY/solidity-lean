import Solidity.Correctness.Lowering.Loops.Family
import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlagSites
import Solidity.Semantics.RunWk

namespace Solidity.Correctness.Lowering.Total

open Solidity.Correctness.Lowering.Loops (notB)

variable {C : Contract} {Γ Δ : Ctx}

/-- The ordered typed form of the exit tests followed by the condition or update guard. -/
def orderedExitGuard (flags : List (Idx Γ (.val .bool))) (tail : Val C Γ .bool) : Val C Γ .bool :=
  flags.foldr (fun flag inner => .binop .and rfl rfl (notB (.simple (.local flag))) inner) tail


private theorem checkShortBool [FreshNames] (ctx : NCtx) (disjoin : Bool)
    (rawLeft rawRight : RawExpr) (left right : Val C ctx.ctx .bool)
    (notLiteral : rawLeft.isLit = false)
    (notRational : (RawExpr.binop (if disjoin then .or else .and) rawLeft rawRight).constRat? = none)
    (synthesizeLeft : synth C ctx rawLeft = .ok (.val .bool left))
    (checkLeft : check C ctx .bool rawLeft = .ok left)
    (checkRight : check C ctx .bool rawRight = .ok right) :
    check C ctx .bool (.binop (if disjoin then .or else .and) rawLeft rawRight) =
      .ok (if disjoin then .binop .or rfl rfl left right else .binop .and rfl rfl left right) := by
  cases disjoin <;> simp only [Bool.false_eq_true, ↓reduceIte] at notRational ⊢
  all_goals
    rw [check]
    simp only [notRational, notLiteral, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    unfold checkVia
    rw [synth]
    simp only [notRational, notLiteral, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      synthesizeLeft, bind, Except.bind, TExpr.toVal?]
    simp only [checkLeft, checkRight]
    rfl
  all_goals intro impossible; cases impossible


private theorem checkNegatedFlag [FreshNames] (ctx : NCtx) (named : String × Idx ctx.ctx (.val .bool))
    (lookup : ctx.lookupTy (Var.ofName named.1) = some (.val .bool))
    (index : ctx.idx (Var.ofName named.1) (.val .bool) = .ok named.2) :
    synth C ctx (.unop .not (.name named.1)) =
      .ok (.val .bool (notB (.simple (.local named.2)))) ∧
    check C ctx .bool (.unop .not (.name named.1)) =
      .ok (notB (.simple (.local named.2))) := by
  have nameSynth : synth C ctx (.name named.1) = .ok (.val .bool (.simple (.local named.2))) := by
    rw [synth, lookup]
    dsimp only
    rw [index]
    rfl
  have negSynth : synth C ctx (.unop .not (.name named.1)) =
      .ok (.val .bool (notB (.simple (.local named.2)))) := by
    rw [synth, nameSynth]
    · rfl
    · intro _ impossible
      cases impossible
  have negCheck : check C ctx .bool (.unop .not (.name named.1)) =
      .ok (notB (.simple (.local named.2))) := by
    rw [check]
    · rw [checkVia, negSynth]
      rfl
    · intro _ impossible
      cases impossible
    · intro _ impossible
      cases impossible
    · intro _ _ _ impossible
      cases impossible
  exact ⟨negSynth, negCheck⟩

/-- The actual checker reads the emitted `notAny` guard at the precise Boolean
slots supplied by the named context, retaining the checked condition. -/
theorem checkOrderedExitGuard [FreshNames] (ctx : NCtx)
    (flags : List (String × Idx ctx.ctx (.val .bool))) (rawTail : RawExpr)
    (tail : Val C ctx.ctx .bool)
    (slots : ∀ named ∈ flags, ctx.lookupTy (Var.ofName named.1) = some (.val .bool) ∧
      ctx.idx (Var.ofName named.1) (.val .bool) = .ok named.2)
    (checkTail : check C ctx .bool rawTail = .ok tail) :
    check C ctx .bool (RawExpr.andAll (flags.map fun named => .unop .not (.name named.1)) rawTail) =
      .ok (orderedExitGuard (flags.map Prod.snd) tail) := by
  induction flags with
  | nil => exact checkTail
  | cons named rest ih =>
    obtain ⟨lookup, index⟩ := slots named (List.Mem.head _)
    obtain ⟨negSynth, negCheck⟩ := checkNegatedFlag (C := C) ctx named lookup index
    have tailCheck := ih (fun p h => slots p (List.Mem.tail _ h))
    exact checkShortBool ctx false (.unop .not (.name named.1)) _ _ _ rfl rfl negSynth negCheck tailCheck


/-- The successful production loop-expression reader restores the incoming
locals and counter while keeping the memo produced by the hoister. -/
theorem orderedExitGuardLoopRead [FreshNames] (ctx : NCtx)
    (flags : List (String × Idx ctx.ctx (.val .bool))) (rawTail : RawExpr)
    (tail : Val C ctx.ctx .bool) (hoist : RawExpr → ElabM (SProg C × RawExpr))
    (what : String) (sc : ElabScope) (before after : ECtx × Nat) (memo nextMemo : CallMemo)
    (normalized : RawExpr)
    (slots : ∀ named ∈ flags, ctx.lookupTy (Var.ofName named.1) = some (.val .bool) ∧
      ctx.idx (Var.ofName named.1) (.val .bool) = .ok named.2)
    (checkTail : check C ctx .bool rawTail = .ok tail)
    (hoisted : hoist (RawExpr.andAll (flags.map fun named => .unop .not (.name named.1)) rawTail)
        sc before memo = .ok ((([], normalized), after), nextMemo)) :
    loopExprWith C hoist ctx .bool
      (RawExpr.andAll (flags.map fun named => .unop .not (.name named.1)) rawTail) what sc before memo =
      .ok ((orderedExitGuard (flags.map Prod.snd) tail, before), nextMemo) := by
  dsimp only [loopExprWith, Bind.bind, ReaderT.bind, StateT.bind, Except.bind,
    get, MonadState.get, getThe, MonadStateOf.get, StateT.get,
    set, MonadStateOf.set, StateT.set, liftM, monadLift, MonadLift.monadLift,
    pure, Pure.pure, StateT.pure, Except.pure, ReaderT.pure]
  rw [hoisted]
  change checkIn C ctx .bool
    (RawExpr.andAll (flags.map fun named => .unop .not (.name named.1)) rawTail) sc before nextMemo = _
  unfold checkIn ElabM.lift
  rw [checkOrderedExitGuard ctx flags rawTail tail slots checkTail]
  rfl

/-- An active exit short-circuits the original condition. With no active exit,
the exact condition result is returned, including any evaluation failure. -/
theorem orderedExitGuardResult (flags : List (Idx Γ (.val .bool))) (tail : Val C Γ .bool)
    (state : State C Γ) :
    (orderedExitGuard flags tail).evalT state =
      if flags.any (fun flag => TEnv.get flag state.env) then .ok false else tail.evalT state := by
  induction flags with
  | nil => rfl
  | cons flag rest ih =>
    cases flagValue : TEnv.get flag state.env
    · have step :
          (Val.binop .and rfl rfl (notB (.simple (.local flag))) (orderedExitGuard rest tail)).evalT state =
            (orderedExitGuard rest tail).evalT state := by
        simp only [Val.evalT, notB, Simple.evalT, flagValue]
        cases (orderedExitGuard rest tail).evalT state <;> rfl
      simpa only [orderedExitGuard, List.foldr_cons, List.any_cons, flagValue, Bool.false_or] using
        step.trans ih
    · simp only [orderedExitGuard, List.foldr_cons, List.any_cons, flagValue, Bool.true_or, ↓reduceIte]
      simp only [Val.evalT, notB, Simple.evalT, flagValue]
      rfl

/-- Do-while executes its first body through the emitted first-iteration flag.
An exit test takes precedence over that flag and over the original condition. -/
theorem doFirstGuardResult (flags : List (Idx Γ (.val .bool))) (first : Idx Γ (.val .bool))
    (cond : Val C Γ .bool) (state : State C Γ) :
    (orderedExitGuard flags (.binop .or rfl rfl (.simple (.local first)) cond)).evalT state =
      if flags.any (fun flag => TEnv.get flag state.env) then .ok false
      else match (TEnv.get first state.env : Bool) with
      | true => .ok true
      | false => cond.evalT state := by
  rw [orderedExitGuardResult]
  split
  · rfl
  · cases h : TEnv.get first state.env
    · simp only [Val.evalT, Simple.evalT, h]
      cases cond.evalT state <;> rfl
    · simp only [Val.evalT, Simple.evalT, h]
      rfl

/-- The first-iteration reset changes only its local slot before entering the
rest of the emitted body. All later results use this updated state. -/
theorem resetFirstThenRun (first : Idx Γ (.val .bool)) (body : Prog C Γ Δ) (state : State C Γ) :
    (Prog.cons (.assignLocal first (.simple (.bool false))) body).run state =
      (body.run (state.setLocal first false)).map
        (fun out => ⟨out.st, (List.prefix_refl _).trans out.ext⟩) := by
  have reset :
      (Stmt.assignLocal first (.simple (.bool false))).run state =
        .ok ⟨state.setLocal first false, List.prefix_refl _⟩ := rfl
  exact Prog.run_cons_ok reset

/-- The emitted continue declaration introduces a fresh false slot. The next
body uses that slot and the same incoming heap, including on failure. -/
theorem declareContinueThenRun (name : Var) (body : Prog C (.val .bool :: Γ) Δ)
    (state : State C Γ) :
    (Prog.cons (.declLocal .bool name (some (.simple (.bool false)))) body).run state =
      (body.run (state.push (t := .val .bool) false)).map
        (fun out => ⟨out.st, (List.prefix_refl _).trans out.ext⟩) := by
  have reset :
      (Stmt.declLocal .bool name (some (.simple (.bool false)))).run state =
        .ok ⟨state.push (t := .val .bool) false, List.prefix_refl _⟩ := rfl
  exact Prog.run_cons_ok reset

/-- An update under a true-tailed guard is skipped on an active exit.
When selected, the update runs at the actual post-body state and drops
any locals introduced by the update program. -/
theorem forGuardedUpdateResult (flags : List (Idx Γ (.val .bool))) (update : Prog C Γ Δ)
    (state : State C Γ) :
    (Stmt.ite (orderedExitGuard flags (.simple (.bool true))) update .nil).run state =
      if flags.any (fun flag => TEnv.get flag state.env) then .ok ⟨state, List.prefix_refl _⟩
      else (update.run state).map (fun out => ⟨out.st.drop update.ext, out.ext⟩) := by
  change TRun.ite _ update.ext update.runR Ext.refl (Prog.nil : Prog C Γ Γ).runR state = _
  unfold TRun.ite
  rw [orderedExitGuardResult]
  split <;> rfl


section EmittedGuards

open Pipeline.Allocation.LoopFlagSites (orderedNames notAny_ordered_condition notAny_ordered_bare)

/-- The production lowerer and loop-expression reader agree on the exact ordered exit
slots, including the final allocation counter and the memo left by the reader. -/
theorem readAllocatedExitGuard [FreshNames] (ks : List Abrupt) (fl final : LoopFlags)
    (ctx : NCtx) (flags : List (String × Idx ctx.ctx (.val .bool))) (rawTail : RawExpr)
    (tail : Val C ctx.ctx .bool) (sc : ElabScope) (locals : ECtx) (counter next : Nat)
    (memo readMemo : CallMemo) (hoist : RawExpr → ElabM (SProg C × RawExpr))
    (hoistedState : ECtx × Nat) (normalized : RawExpr)
    (allocation : orderedNames ks fl counter = (flags.map Prod.fst, final, next))
    (slots : ∀ named ∈ flags, ctx.lookupTy (Var.ofName named.1) = some (.val .bool) ∧
      ctx.idx (Var.ofName named.1) (.val .bool) = .ok named.2)
    (checkTail : check C ctx .bool rawTail = .ok tail)
    (hoisted : hoist (RawExpr.andAll (flags.map fun named => .unop .not (.name named.1)) rawTail)
        sc (locals, next) memo = .ok ((([], normalized), hoistedState), readMemo)) :
    (((((notAny ks (some rawTail)).run fl).run sc).run (locals, counter)).run memo).bind
      (fun (((raw, allocated), st), lowerMemo) =>
        (loopExprWith C hoist ctx .bool raw "condition" sc st lowerMemo).map
          (fun ((guard, after), finalMemo) => (((guard, allocated), after), finalMemo))) =
      .ok (((orderedExitGuard (flags.map Prod.snd) tail, final), (locals, next)), readMemo) := by
  rw [notAny_ordered_condition, allocation]
  simp only [Except.bind, List.map_map, Function.comp_def]
  rw [orderedExitGuardLoopRead ctx flags rawTail tail hoist "condition" sc (locals, next)
    hoistedState memo readMemo normalized slots checkTail hoisted]
  rfl

/-- Elaboration of the bare nonempty guard emitted before a for-loop update.
Its last test is a negated local without a Boolean constant to its right. -/
theorem checkAllocatedUpdateGuard [FreshNames] (ks : List Abrupt) (fl final : LoopFlags)
    (ctx : NCtx) (earlier : List (String × Idx ctx.ctx (.val .bool)))
    (last : String × Idx ctx.ctx (.val .bool)) (sc : ElabScope) (locals : ECtx)
    (counter next : Nat) (memo : CallMemo)
    (allocation : orderedNames ks fl counter = ((earlier ++ [last]).map Prod.fst, final, next))
    (slots : ∀ named ∈ earlier ++ [last], ctx.lookupTy (Var.ofName named.1) = some (.val .bool) ∧
      ctx.idx (Var.ofName named.1) (.val .bool) = .ok named.2) :
    (((((notAny ks).run fl).run sc).run (locals, counter)).run memo).bind
      (fun (((raw, allocated), st), lowerMemo) =>
        (check C ctx .bool raw).map (fun guard => (((guard, allocated), st), lowerMemo))) =
      .ok (((orderedExitGuard (earlier.map Prod.snd) (notB (.simple (.local last.2))), final),
        (locals, next)), memo) := by
  rw [notAny_ordered_bare, allocation]
  simp only [Except.bind, List.map_append, List.map_singleton, List.reverse_append, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.singleton_append, List.reverse_reverse, List.map_map, Function.comp_def]
  have prefixSlots : ∀ named ∈ earlier, ctx.lookupTy (Var.ofName named.1) = some (.val .bool) ∧
      ctx.idx (Var.ofName named.1) (.val .bool) = .ok named.2 :=
    fun named member => slots named (List.mem_append_left _ member)
  obtain ⟨lookup, index⟩ := slots last (List.mem_append_right _ (List.mem_singleton_self last))
  have checked := (checkNegatedFlag (C := C) ctx last lookup index).2
  rw [checkOrderedExitGuard ctx earlier (.unop .not (.name last.1))
    (notB (.simple (.local last.2))) prefixSlots checked]
  rfl

/-- Running the conditional with the exact emitted nonempty for-update guard. -/
theorem bareForGuardedUpdateResult (earlier : List (Idx Γ (.val .bool))) (last : Idx Γ (.val .bool))
    (update : Prog C Γ Δ) (state : State C Γ) :
    (Stmt.ite (orderedExitGuard earlier (notB (.simple (.local last)))) update .nil).run state =
      if (earlier ++ [last]).any (fun flag => TEnv.get flag state.env) then
        .ok ⟨state, List.prefix_refl _⟩
      else (update.run state).map (fun out => ⟨out.st.drop update.ext, out.ext⟩) := by
  change TRun.ite _ update.ext update.runR Ext.refl (Prog.nil : Prog C Γ Γ).runR state = _
  unfold TRun.ite
  rw [orderedExitGuardResult, List.any_append]
  cases p : earlier.any (fun flag => TEnv.get flag state.env)
  · cases h : TEnv.get last state.env <;> simp only [List.any_cons, List.any_nil, h,
      Val.evalT, notB, Simple.evalT, Bool.false_or, Bool.or_false, Bool.false_eq_true, ↓reduceIte] <;> rfl
  · rfl

end EmittedGuards
end Solidity.Correctness.Lowering.Total
