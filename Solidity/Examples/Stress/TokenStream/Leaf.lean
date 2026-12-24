import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Closers
import Solidity.Calculus.ProveChunked

/-!
# Token stream: the integer closer of its leaves

`leaf_ints` closes leaves `sol_close` leaves open (`TokenStream.lean` pins one): after `sol_reduce` it
names each word read, decides each condition by `omega` or by cases, and closes linear goals over
`Int`. `stream_theorem` is the walk of `sol_prove (chunk := n)`, each leaf a theorem with its own
heartbeat budget. Both build ordinary proof terms.
-/

namespace Solidity.Examples.Stress.TokenStream

local notation "wordBound" =>
  115792089237316195423570985008687907853269984665640564039457584007913129639936
/-- The range of a `uint` value. -/
theorem uint_bounds (x : PrimTy.uint.Denote) : 0 ≤ x.val ∧ x.val < wordBound := by
  have h : PrimTy.uint.inRange x.val = true := x.property
  simpa only [PrimTy.inRange, decide_eq_true_eq] using h
theorem true_eq_decide {p : Prop} [Decidable p] : (true = decide p) ↔ p := by simp
theorem false_eq_decide {p : Prop} [Decidable p] : (false = decide p) ↔ ¬ p := by simp
/-- `CloseS.uintOf_val'`, the bound a literal for `omega`. -/
theorem word_val (n : Int) : (CloseS.uintOf n).val = if 0 ≤ n ∧ n < wordBound then n else 0 :=
  CloseS.uintOf_val' n
theorem eq_word (n : Int) (a : PrimTy.uint.Denote) : a = CloseS.uintOf n ↔
    a.val = if 0 ≤ n ∧ n < wordBound then n else 0 := CloseS.eq_uintOf' n a
/-- An evaluation equal to itself says that it is defined. -/
theorem returns_iff {α : Type} {a : Option α} :
    (∃ x, a = some x ∧ a = some x) ↔ a.isSome = true := by cases a <;> simp

open Lean Elab Tactic Meta

/-- The hypotheses of the goal that are propositions. -/
def propHyps : MetaM (Array LocalDecl) := do
  (← getLCtx).foldlM (init := #[]) fun hs d => do
    if d.isImplementationDetail || !(← isProp d.type) then return hs else return hs.push d

/-- Clears repeated and trivial hypotheses. -/
elab "drop_dups" : tactic => withMainContext do
  let mut (seen, g) := ((#[] : Array Expr), ← getMainGoal)
  for d in ← propHyps do
    let t ← instantiateMVars d.type
    if seen.contains t || t.isTrue then g ← g.tryClear d.fvarId else seen := seen.push t
  replaceMainGoal [g]

/-- A storage word or a transaction value. -/
def isWord (e : Expr) : Bool :=
  !e.hasLooseBVars && (e.isAppOfArity ``Obs.word 4 || e.isAppOfArity ``TTx.timestamp 1 ||
    e.isAppOfArity ``TTx.msgSender 1 || e.isAppOfArity ``TTx.selfAddress 1)

/-- Names every word the goal reads, one variable for equal reads. -/
elab "name_words" : tactic => withMainContext do
  let (_, g) ← (← getMainGoal).revert ((← propHyps).map (·.fvarId))
  g.withContext do
  let t ← instantiateMVars (← g.getType)
  let mut (words, new) := ((#[] : Array (Expr × Nat)), (#[] : Array Expr))
  repeat
    let some w := t.find? fun e => isWord e && !words.any (·.1 == e) | break
    let i := (← (Array.range new.size).findM? fun i => isDefEq new[i]! w).getD new.size
    if i == new.size then new := new.push w
    words := words.push (w, i)
  let decls ← new.mapM fun w => return (`word, ← inferType w)
  let type ← withLocalDeclsDND decls fun xs =>
    mkForallFVars xs (t.replace fun e => (words.find? (·.1 == e)).map fun (_, i) => xs[i]!)
  let g' ← mkFreshExprSyntheticOpaqueMVar type (← g.getTag)
  g.assign (mkAppN g' new)
  replaceMainGoal [(← g'.mvarId!.intros).2]

/-- Adds the range of every `uint` variable the goal mentions. -/
elab "word_ranges" : tactic => withMainContext do
  let types := (← propHyps).map (·.type) |>.push (← getMainTarget)
  for d in ← getLCtx do
    if !d.isImplementationDetail && types.any (·.containsFVar d.fvarId) then
      if ← isDefEq d.type (.app (mkConst ``PrimTy.Denote) (mkConst ``PrimTy.uint)) then
        let b := mkApp (mkConst ``uint_bounds) d.toExpr
        replaceMainGoal [(← (← (← getMainGoal).assert `range (← inferType b) b).intro1P).2]

/-- Decides the conditions of the named hypotheses, then of the goal, one after the other: by
`omega` from what is known, else by cases. -/
partial def decideConds : List Lean.Name → List (TSyntax ``Parser.Tactic.simpLemma) → TacticM Unit
  | [], _ => pure ()
  | p :: rest, facts => do
    let read : TacticM (Option Expr) := withMainContext do
      if p == `goal then return some (← getMainTarget)
      return ((← getLCtx).findFromUserName? p).map (·.type)
    if (← read).isNone then return ← decideConds rest facts
    let loc ← if p == `goal then `(Parser.Tactic.location| at ⊢) else
      `(Parser.Tactic.location| at $(mkIdent p):ident)
    evalTactic (← `(tactic| try simp only [$(facts.toArray),*, Option.bind_some, Option.bind_none,
      word_val, eq_word, Option.some.injEq, reduceCtorEq, exists_false, exists_eq', exists_eq_left',
      exists_eq_left, exists_eq, decide_eq_true_eq, decide_eq_false_iff_not, true_eq_decide,
      false_eq_decide, false_and, and_false, true_and, and_true, exists_and_left, exists_and_right,
      ite_self] $loc))
    if (← getUnsolvedGoals).isEmpty then return
    let some t ← read | decideConds rest facts
    let some e := (← instantiateMVars t).find? fun e =>
        e.isAppOfArity ``ite 5 && !(e.getArg! 1).hasLooseBVars | decideConds rest facts
    let h := mkIdent (.mkSimple s!"known{facts.length}")
    let c ← withMainContext <| Term.exprToSyntax (e.getArg! 1)
    let pos := (← `(Parser.Tactic.simpLemma| if_pos $h)) :: facts
    let neg := (← `(Parser.Tactic.simpLemma| if_neg $h)) :: facts
    -- without recovery: a failed `omega` must fail here, not leave an error term
    let holds (s : TacticM (TSyntax `tactic)) := do
      tryTactic (Tactic.withoutRecover (evalTactic (← s)))
    if ← holds `(tactic| have $h:ident : $c := by omega) then decideConds (p :: rest) pos
    else if ← holds `(tactic| have $h:ident : ¬ $c := by omega) then decideConds (p :: rest) neg
    else
      let (a, b) ← (← getMainGoal).byCases (e.getArg! 1) h.getId
      setGoals [a.mvarId]
      decideConds (p :: rest) pos
      let left ← getUnsolvedGoals
      setGoals [b.mvarId]
      decideConds (p :: rest) neg
      setGoals (left ++ (← getUnsolvedGoals))

/-- `decideConds` on every hypothesis and the goal. -/
elab "decide_conds" : tactic => do
  let (hs, g) ← withMainContext do (← getMainGoal).revert ((← propHyps).map (·.fvarId))
  let names := (List.range hs.size).map fun i => Lean.Name.mkSimple s!"p{i}"
  replaceMainGoal [(← g.introN hs.size names).2]
  decideConds (names ++ [`goal]) []

/-- A wrapped value whose exact value is in range is that value. -/
elab "drop_wraps" : tactic => do
  let mut tried : Array Expr := #[]
  for _ in [0:32] do
    if (← getUnsolvedGoals).isEmpty then break
    let some e ← withMainContext do
      ((← propHyps).map (·.type) |>.push (← getMainTarget)).findSomeM? fun t =>
        return (← instantiateMVars t).find? fun e =>
          e.isAppOfArity ``HMod.hMod 6 && !e.hasLooseBVars && !tried.contains e
      | break
    tried := tried.push e
    let (t, m) ← withMainContext do
      return (← Term.exprToSyntax (e.getArg! 4), ← Term.exprToSyntax (e.getArg! 5))
    evalTactic (← `(tactic|
      try rw [show $t % $m = $t from Int.emod_eq_of_lt (by omega) (by omega)] at *))

open Solidity.Decide in
/-- Closes a first-order leaf over the integers it reads. -/
macro "leaf_ints" : tactic => `(tactic| (
  sol_reduce
  intro g ν
  simp only [LFml.holds_eq_iff, LFml.holds.eq_1, LFml.holds.eq_3, LFml.holds.eq_4, LFml.holds.eq_5,
    LFml.holds.eq_6, returns_iff, LTm.eval_app0, LTm.eval_app1, LTm.eval_app2, LTm.eval_app3,
    LTm.eval_index, LTm.eval_obsW, LTm.eval_var, LTm.eval_seq, LTm.eval_kite, Op0.eval_eq_evalM,
    Op0.evalM, forall_const, true_imp_iff, Option.bind_some, Option.map_some, Op1.eval_eq_evalM,
    Op1.evalM, Op2.eval_eq_evalM, Op2.evalM, Op3.eval_eq_evalM, Op3.evalM, AEnv.set, AEnv.get,
    ↓reduceIte, Nat.reduceEqDiff, reduceCtorEq, Option.some.injEq, exists_eq_left', exists_eq',
    and_self, Option.isSome_some]
  all_goals (
    intros; drop_dups
    try simp only [close_rw_s, Bool.cond_not, Bool.cond_decide, Option.some.injEq, reduceCtorEq,
      true_eq_decide, false_eq_decide, exists_prop, exists_eq, exists_eq', exists_eq_left,
      exists_eq_left', exists_eq_right, exists_const, and_false, or_false, decide_eq_true_eq,
      decide_eq_false_iff_not, forall_const] at *)
  all_goals (drop_dups; name_words; word_ranges; decide_conds)
  all_goals drop_wraps
  all_goals ((repeat' first | intro _ | apply And.intro) <;>
    first | omega | (subst_vars; try simp only [true_eq_decide, false_eq_decide] at *; omega))))

/-- `stream_theorem n : ⊢ φ` proves `n` by the chunked walk; leaf `k` is the theorem `n.leafk`. -/
syntax (docComment)? "stream_theorem " ident " : " term : command

elab_rules : command
  | `(command| $[$doc:docComment]? stream_theorem $x : $φ) => Command.liftTermElabM do
  let name := (← getCurrNamespace) ++ x.getId
  let add (n : Lean.Name) (type value : Expr) : TermElabM Unit := withCurrHeartbeats do
    if type.hasSorry || value.hasSorry then throwError "stream_theorem: {n} has an unproved part"
    addDecl (.thmDecl { name := n, levelParams := [], type, value })
  let count ← IO.mkRef 0
  let leaf (g : MVarId) : TacticM (List MVarId) := do
    for c in ← withCurrHeartbeats <| Tactic.run g <| evalTactic (← `(tactic| sol_leaf)) do
      let type ← instantiateMVars (← c.getType)
      count.modify (· + 1)
      let aux := name ++ .mkSimple s!"leaf{← count.get}"
      let m ← mkFreshExprSyntheticOpaqueMVar type
      let left ← withCurrHeartbeats <| Tactic.run m.mvarId! <|
        Tactic.withoutRecover (evalTactic (← `(tactic| leaf_ints)))
      unless left.isEmpty do throwError "stream_theorem: {aux} is left open"
      add aux type (← instantiateMVars m)
      c.assign (mkConst aux)
    return []
  let type ← withCurrHeartbeats do
    instantiateMVars (← Term.elabTermAndSynthesize φ (some (.sort .zero)))
  let g ← mkFreshExprSyntheticOpaqueMVar type
  let left ← Tactic.run g.mvarId! do setGoals (← Seq.proveChunked (← getMainGoal) 110 leaf)
  unless left.isEmpty do throwError "stream_theorem: {left.length} goals are left open"
  add name type (← withCurrHeartbeats (instantiateMVars g))
  if let some d := doc then addDocString name (mkNullNode) d

end Solidity.Examples.Stress.TokenStream
