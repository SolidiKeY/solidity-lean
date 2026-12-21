import Solidity.Correctness.Elab.HoistCongruence
import Solidity.Correctness.Elab.Total
import Solidity.Correctness.Elab.PowerBody

namespace Solidity.Examples.ElabTotal.HoistArithmeticCongruence

open Solidity ElabAgree

variable [FreshNames]

/-- `!flag`: the binary callback may refuse everything; unary hoisting never calls it. -/
example (C : Contract) (rc : ElabRec C) (sc : ElabScope) :
    Agree sc (hoistWith C rc (.unop .not (.name "flag")))
      (hoistWith C {rc with hoistBinop := fun _ _ _ => throw "unexpected binary callback"}
        (.unop .not (.name "flag"))) := by
  apply hoistWith_unop_agree C _ _ sc _ (.name "flag") .not rfl
  exact agree_refl _ _

/-- `left + right`: only the exact binary callback matters; the operand callback
and statement producer may refuse every request. -/
example (C : Contract) (rc : ElabRec C) (sc : ElabScope) :
    Agree sc (hoistWith C rc (.binop .add (.name "left") (.name "right")))
      (hoistWith C {rc with
        hoist := fun _ => throw "unexpected operand callback"
        elabStmtsP := fun _ => throw "unexpected statement callback"}
        (.binop .add (.name "left") (.name "right"))) := by
  apply hoistWith_binop_agree C _ _ sc _ (.name "left") (.name "right") .add rfl
  · intro h
    rcases h with h | h <;> cases h
  · intro h
    cases h
  · intro _
    exact agree_refl _ _
  · intro h
    cases h
  · intro h
    cases h

/-- `1 - 2` changes constructor during folding: agreement is needed at
`hoist 1`, with no original binary callback or second operand agreement. -/
example (C : Contract) (rc rd : ElabRec C) (sc : ElabScope)
    (h : Agree sc (rc.hoist (.num 1)) (rd.hoist (.num 1))) :
    Agree sc (hoistWith C rc (.binop .sub (.num 1) (.num 2)))
      (hoistWith C rd (.binop .sub (.num 1) (.num 2))) := by
  apply hoistWith_unop_agree C rc rd sc _ (.num 1) .neg _ h
  rfl

/-- `left ** right` in an unchecked scope falls through to the ordinary
binary callback, keeping narrow capture and its refusals unchanged. -/
example (C : Contract) (rc rd : ElabRec C) (sc : ElabScope)
    (hu : sc.unchecked = true)
    (h : Agree sc (rc.hoistBinop .pow (.name "left") (.name "right"))
      (rd.hoistBinop .pow (.name "left") (.name "right"))) :
    Agree sc (hoistWith C rc (.binop .pow (.name "left") (.name "right")))
      (hoistWith C rd (.binop .pow (.name "left") (.name "right"))) := by
  apply hoistWith_binop_fallthrough_agree C rc rd sc _ (.name "left") (.name "right")
    .pow rfl _ rfl h
  simp only [hu, Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true]
  intro hfalse
  cases hfalse

/-- `1 + 2` folds before choosing an arm and returns no statements. -/
example (C : Contract) (rc : ElabRec C) :
    hoistWith C rc (.binop .add (.num 1) (.num 2)) = pure ([], .num 3) := by
  have hfold : (liftM (RawExpr.binop .add (.num 1) (.num 2)).foldConst : ElabM RawExpr) =
      pure (.num 3) := rfl
  unfold hoistWith
  extract_lets
  rw [hfold]
  simp -zeta only [pure_bind]

/-- `1 / 2` refuses during source folding, before any callback. -/
example (C : Contract) (rc : ElabRec C) :
    hoistWith C rc (.binop .div (.num 1) (.num 2)) =
      throw "a non-integral rational constant" := by
  have hfold : (liftM (RawExpr.binop .div (.num 1) (.num 2)).foldConst : ElabM RawExpr) =
      throw "a non-integral rational constant" := rfl
  unfold hoistWith
  extract_lets
  rw [hfold]
  rfl


/-- `left && right` delegates the whole folded short-circuit expression;
no height bound on either operand callback is required. -/
example (C : Contract) (H : RawExpr → ElabM (SProg C × RawExpr))
    (h : ElabControlProof.Obs (H (.binop .and (.name "left") (.name "right")))
      (fun out => ElabCallHeight.height out.2 ≤
        ElabCallHeight.height (.binop .and (.name "left") (.name "right")))) :
    ElabControlProof.Obs
      (hoistTopWith C H (.binop .and (.name "left") (.name "right")))
      (fun out => ElabCallHeight.height out.2 ≤
        ElabCallHeight.height (.binop .and (.name "left") (.name "right"))) := by
  apply ElabCallHeight.hoistTopWith_output_height C H
  intro s hf
  have he : (RawExpr.binop .and (.name "left") (.name "right")).foldConst =
      .ok (.binop .and (.name "left") (.name "right")) := rfl
  rw [he] at hf
  cases hf
  simp only [ElabCallHeight.TopHoistBounds, BinOp.shortCircuits]
  exact ⟨fun _ => h, by intro impossible; cases impossible⟩

/-- A short-circuit expression delegates the entire folded binary expression
 to the primitive hoister, so its replacement need not be a binary expression. -/
example (C : Contract) :
    let input := RawExpr.binop .and (.name "left") (.name "right")
    let H : RawExpr → ElabM (SProg C × RawExpr) := fun e =>
      pure ([], match e with | .binop .and _ _ => .num 0 | _ => e)
    hoistTopWith C H input = pure ([], .num 0) ∧
      ElabControlProof.Obs (hoistTopWith C H input)
        (fun out => ElabCallHeight.height out.2 ≤ ElabCallHeight.height input) := by
  dsimp only
  constructor
  · rfl
  · apply ElabCallHeight.hoistTopWith_output_height
    intro s folded
    have same : (RawExpr.binop .and (.name "left") (.name "right")).foldConst =
        .ok (.binop .and (.name "left") (.name "right")) := rfl
    rw [same] at folded
    cases folded
    simp only [ElabCallHeight.TopHoistBounds, BinOp.shortCircuits]
    refine ⟨?_, by intro impossible; cases impossible⟩
    intro _
    apply ElabControlProof.obs_pure
    exact ElabCallHeight.height_pos _

end Solidity.Examples.ElabTotal.HoistArithmeticCongruence
