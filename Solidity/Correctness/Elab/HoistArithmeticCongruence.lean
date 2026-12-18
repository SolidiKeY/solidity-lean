import Solidity.Correctness.Elab.HoistPowerCongruence
import Solidity.Correctness.Elab.HoistBranchCongruence

namespace Solidity.ElabAgree

open Solidity Semantics

variable (C : Contract) [FreshNames]

/-- Equal source fold results select the same production arm, including refusal. -/
theorem hoistWith_fold_congr (rc : ElabRec C) (e f : RawExpr)
    (hf : e.foldConst = f.foldConst) : hoistWith C rc e = hoistWith C rc f := by
  unfold hoistWith
  rw [hf]

/-- The actual post-fold unary arm invokes only its folded operand callback.
The shared narrow capture keeps both its refusal and its empty pure result. -/
theorem hoistWith_unop_agree (rc rd : ElabRec C) (sc : ElabScope)
    (e a : RawExpr) (op : UnOp) (hf : e.foldConst = .ok (.unop op a))
    (ha : Agree sc (rc.hoist a) (rd.hoist a)) :
    Agree sc (hoistWith C rc e) (hoistWith C rd e) := by
  have hfold : (liftM e.foldConst : ElabM RawExpr) = pure (.unop op a) := by
    rw [hf]
    rfl
  unfold hoistWith
  extract_lets
  rw [hfold]
  simp -zeta only [pure_bind]
  run_tac do
    let g ← Lean.Elab.Tactic.getMainGoal
    let g ← g.replaceTargetDefEq (← g.getType).consumeMData
    Lean.Elab.Tactic.replaceMainGoal (← Engine.run [0] (← IO.mkRef 0) g)
  all_goals exact ha

/-- Ordinary binary operators use the post-fold operands. Excluding power
and short-circuit operators selects `hoistBinop` then unchanged narrow capture. -/
theorem hoistWith_ordinaryBinop_agree (rc rd : ElabRec C) (sc : ElabScope)
    (e a b : RawExpr) (op : BinOp) (hf : e.foldConst = .ok (.binop op a b))
    (hpow : (op == .pow) = false) (hshort : op.shortCircuits = false)
    (hbin : Agree sc (rc.hoistBinop op a b) (rd.hoistBinop op a b)) :
    Agree sc (hoistWith C rc e) (hoistWith C rd e) := by
  have hfold : (liftM e.foldConst : ElabM RawExpr) = pure (.binop op a b) := by
    rw [hf]
    rfl
  unfold hoistWith
  extract_lets
  rw [hfold]
  simp -zeta only [pure_bind, hpow, Bool.false_and, Bool.false_eq_true,
    if_false, hshort]
  run_tac do
    let g ← Lean.Elab.Tactic.getMainGoal
    let g ← g.replaceTargetDefEq (← g.getType).consumeMData
    Lean.Elab.Tactic.replaceMainGoal (← Engine.run [0] (← IO.mkRef 0) g)
  all_goals exact hbin

/-- The ordinary fallthrough also includes power when its scope guard is
false or both the unsigned- and signed-type tests fail at every reached
context (a signed base takes the H10233 Panic(0x11) arm). The exact
post-fold constructor and both production guards precede the binary callback. -/
theorem hoistWith_binop_fallthrough_agree (rc rd : ElabRec C) (sc : ElabScope)
    (e a b : RawExpr) (op : BinOp) (hf : e.foldConst = .ok (.binop op a b))
    (hskip : (op == .pow && (sc.selfFrame || sc.retainFailureData) &&
      !sc.unchecked && sc.overflow.isNone) = true →
      ∀ Γ, Out sc ctx Γ → (intTyOf C Γ a).all (fun (p, _) => p == .uint) = false ∧
        (intTyOf C Γ a).any (fun (p, _) => p == .int) = false)
    (hshort : op.shortCircuits = false)
    (hbin : Agree sc (rc.hoistBinop op a b) (rd.hoistBinop op a b)) :
    Agree sc (hoistWith C rc e) (hoistWith C rd e) := by
  have hfold : (liftM e.foldConst : ElabM RawExpr) = pure (.binop op a b) := by
    rw [hf]
    rfl
  unfold hoistWith
  extract_lets
  rw [hfold]
  simp -zeta only [pure_bind, hshort, Bool.false_eq_true, if_false]
  run_tac do
    let g ← Lean.Elab.Tactic.getMainGoal
    let g ← g.replaceTargetDefEq (← g.getType).consumeMData
    Lean.Elab.Tactic.replaceMainGoal (← Engine.run [0] (← IO.mkRef 0) g)
  all_goals first
    | exact hbin
    | (exfalso
       have h := hskip (by assumption) _ (by assumption)
       simp_all only [Bool.false_eq_true])

/-- All post-fold binary constructors, reusing the landed power and
short-circuit proofs. Operand and statement premises belong only to those
arms; ordinary binary callbacks use exactly the folded operator and operands.
Power's ordinary fallback retains the landed proof's callback obligation. -/
theorem hoistWith_binop_agree (rc rd : ElabRec C) (sc : ElabScope)
    (e a b : RawExpr) (op : BinOp) (hf : e.foldConst = .ok (.binop op a b))
    (ha : op = .pow ∨ op.shortCircuits = true → Agree sc (rc.hoist a) (rd.hoist a))
    (hb : op = .pow → Agree sc (rc.hoist b) (rd.hoist b))
    (hbin : op.shortCircuits = false →
      Agree sc (rc.hoistBinop op a b) (rd.hoistBinop op a b))
    (hpower : op = .pow → ∀ captured first last ss,
      Out sc (eagerArgsWith C rc.hoist
        (if C.evalOrder.binaryLeftToRight then [a, b] else [b, a]) false
        [some .uint, some .uint]) captured →
      captured.2 = [first, last] →
      let operands := if C.evalOrder.binaryLeftToRight then (first, last) else (last, first)
      PowerBody operands.1 operands.2 ss → Agree sc (rc.elabStmtsP ss) (rd.elabStmtsP ss))
    (hbody : op.shortCircuits = true → ∀ captured fresh,
      Out sc (rc.hoist a) captured → Out sc (freshCapture "se") fresh →
      let x := toString fresh
      let test := if op == .and then RawExpr.name x else .unop .not (.name x)
      let body := [RawStmt.decl (.named "bool") x (some captured.2),
        .ite test [.assign (.name x) b] []]
      Agree sc (rc.elabStmtsP body) (rd.elabStmtsP body)) :
    Agree sc (hoistWith C rc e) (hoistWith C rd e) := by
  by_cases hp : op = .pow
  · subst op
    have fold : (RawExpr.binop .pow a b).foldConst = .ok (.binop .pow a b) := by
      simp only [RawExpr.foldConst, RawExpr.constRat?]
      cases a.constRat? <;> cases b.constRat? <;> rfl
    rw [hoistWith_fold_congr C rc e _ (hf.trans fold.symm),
      hoistWith_fold_congr C rd e _ (hf.trans fold.symm)]
    exact hoistWith_pow_agree C rc rd sc a b (ha (.inl rfl)) (hb rfl)
      (hbin rfl) (hpower rfl)
  · cases hs : op.shortCircuits with
    | false =>
      apply hoistWith_ordinaryBinop_agree C rc rd sc e a b op hf
      · exact beq_eq_false_iff_ne.mpr hp
      · exact hs
      · exact hbin hs
    | true =>
      have ops : op = .and ∨ op = .or := by cases op <;> simp_all [BinOp.shortCircuits]
      have fold : (RawExpr.binop op a b).foldConst = .ok (.binop op a b) := by
        rcases ops with rfl | rfl <;> simp only [RawExpr.foldConst, RawExpr.constRat?] <;>
          cases a.constRat? <;> cases b.constRat? <;> rfl
      rw [hoistWith_fold_congr C rc e _ (hf.trans fold.symm),
        hoistWith_fold_congr C rd e _ (hf.trans fold.symm)]
      exact hoistWith_shortCircuit_agree C rc rd sc op a b hs (ha (.inr hs)) (hbody hs)

end Solidity.ElabAgree

namespace Solidity.ElabCallHeight

open Semantics ElabControlProof

variable (C : Contract) [FreshNames]

/-- Primitive bounds needed for a folded top expression. Short-circuit and
power may hoist the whole binary expression; non-short-circuit operators may
instead hoist both operands. Other expressions use their actual callback. -/
def TopHoistBounds (H : RawExpr → ElabM (SProg C × RawExpr)) : RawExpr → Prop
  | .binop op a b =>
      (op.shortCircuits = true ∨ op = .pow →
        Obs (H (.binop op a b)) (fun out => height out.2 ≤ height (.binop op a b))) ∧
      (op.shortCircuits = false →
        Obs (H a) (fun out => height out.2 ≤ height a) ∧
        Obs (H b) (fun out => height out.2 ≤ height b))
  | .unop _ a => Obs (H a) (fun out => height out.2 ≤ height a)
  | s => Obs (H s) (fun out => height out.2 ≤ height s)

/-- Every successful production top hoist preserves the original expression
height, including folding errors and the scope-dependent power route. -/
theorem hoistTopWith_output_height (H : RawExpr → ElabM (SProg C × RawExpr))
    (e : RawExpr) (hh : ∀ s, e.foldConst = .ok s → TopHoistBounds C H s) :
    Obs (hoistTopWith C H e) (fun out => height out.2 ≤ height e) := by
  cases hf : e.foldConst with
  | error err =>
    have hfold : (liftM e.foldConst : ElabM RawExpr) = throw err := by rw [hf]; rfl
    unfold hoistTopWith
    rw [hfold]
    exact obs_throw
  | ok s =>
    have hse := foldConst_height_le e s hf
    have hfold : (liftM e.foldConst : ElabM RawExpr) = pure s := by rw [hf]; rfl
    have hs : Obs (hoistTopWith C H e) (fun out => height out.2 ≤ height s) := by
      have hb := hh s hf
      unfold hoistTopWith
      rw [hfold]
      simp -zeta only [pure_bind]
      cases s with
      | binop op a b =>
        dsimp only [TopHoistBounds] at hb
        cases hshort : op.shortCircuits with
        | true =>
          have hdirect := hb.1 (Or.inl hshort)
          simp only [hshort, Bool.true_or, if_true]
          repeat' first
            | exact hdirect
            | (with_reducible apply obs_any; intro value)
        | false =>
          have operands := hb.2 hshort
          have hbin := binop_output_height_of_hoist C H op a b operands.1 operands.2
          by_cases hp : op = .pow
          · have hdirect := hb.1 (Or.inr hp)
            subst op
            simp only [hshort, Bool.false_or]
            repeat' first
              | exact hdirect
              | exact hbin
              | (with_reducible apply obs_any; intro value)
              | split
          · simp only [hshort, Bool.false_or, beq_eq_false_iff_ne.mpr hp,
              Bool.false_and, Bool.false_eq_true, if_false]
            repeat' first
              | exact hbin
              | (with_reducible apply obs_any; intro value)
      | unop op a =>
        dsimp only [TopHoistBounds] at hb
        with_reducible apply obs_bind hb
        rintro ⟨P, a'⟩ ha'
        apply obs_pure
        simp only [height] at *
        omega
      | _ => exact hb
    intro sc st m out st' m' h
    exact Nat.le_trans (hs sc st m out st' m' h) hse

end Solidity.ElabCallHeight
