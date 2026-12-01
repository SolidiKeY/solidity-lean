import Solidity.Correctness.Elab.HoistCongruence
import Solidity.Syntax.Elab.MeasureV2

namespace Solidity.ElabAgree

open Solidity Semantics

/-- The guarded unsigned-power arm's generated statement list. -/
inductive PowerBody (a b : RawExpr) : List RawStmt → Prop
  | intro (n : Nat) (r i : String) :
      PowerBody a b [
        .decl (.named (tyName .uint n)) r (some (.num 1)),
        .ite (.binop .le a (.num 1))
          [.assign (.name r) (.ternary (.binop .eqB b (.num 0)) (.num 1) a)]
          [.ite (.binop .lt b (.num 256)) []
             [.revertRaw (.bytesLit ((Semantics.encodePanic 0x11).map UInt8.toNat))],
           .decl (.named "uint") i (some (.num 0)),
           .whileLoop {} (.binop .lt (.name i) b)
             [.assign (.name r) (.binop .mul (.name r) a),
              .assign (.name i) (.binop .add (.name i) (.num 1))]]]

section

variable (C : Contract) [FreshNames]

/-- Compare the exact unsigned-power expansion and its ordinary binary fallback. -/
theorem hoistWith_pow_agree (rc rd : ElabRec C) (sc : ElabScope) (a b : RawExpr)
    (ha : Agree sc (rc.hoist a) (rd.hoist a))
    (hb : Agree sc (rc.hoist b) (rd.hoist b))
    (hbin : Agree sc (rc.hoistBinop .pow a b) (rd.hoistBinop .pow a b))
    (hbody : ∀ captured first last ss,
      Out sc (eagerArgsWith C rc.hoist
        (if C.evalOrder.binaryLeftToRight then [a, b] else [b, a]) false
        [some .uint, some .uint]) captured →
      captured.2 = [first, last] →
      let operands := if C.evalOrder.binaryLeftToRight then (first, last) else (last, first)
      PowerBody operands.1 operands.2 ss → Agree sc (rc.elabStmtsP ss) (rd.elabStmtsP ss)) :
    Agree sc (hoistWith C rc (.binop .pow a b)) (hoistWith C rd (.binop .pow a b)) := by
  have fold : (RawExpr.binop .pow a b).foldConst = .ok (.binop .pow a b) := by
    simp only [RawExpr.foldConst, RawExpr.constRat?]
    cases a.constRat? <;> cases b.constRat? <;> rfl
  have hlift : (liftM (RawExpr.binop .pow a b).foldConst : ElabM RawExpr) =
      pure (.binop .pow a b) := by
    rw [fold]
    rfl
  unfold hoistWith
  extract_lets
  rw [hlift]
  simp -zeta only [pure_bind, show BinOp.pow.shortCircuits = false from rfl,
    Bool.false_eq_true, if_false]
  run_tac do
    let g ← Lean.Elab.Tactic.getMainGoal
    let g ← g.replaceTargetDefEq (← g.getType).consumeMData
    Lean.Elab.Tactic.replaceMainGoal (← Engine.run [0] (← IO.mkRef 0) g)
  all_goals first
    | exact hbin
    | exact hbody _ _ _ _ (by assumption) (by assumption) (.intro ..)
    | apply eagerArgsWith_agree
      intro e he
      split at he <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      all_goals rcases he with rfl | rfl <;> assumption

end

/-- The guarded branch generates one syntactic loop, independently of captured values. -/
theorem PowerBody.loopCount {a b : RawExpr} {ss : List RawStmt} (h : PowerBody a b ss) :
    ElabLoopMeasure.listCount ss = 1 := by
  cases h
  rfl

end Solidity.ElabAgree
