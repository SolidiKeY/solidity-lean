import Solidity.Syntax.Elab.CallMeasure

namespace Solidity.ElabCallHeight

open Semantics

/-- Duplicating the denominator in the unchecked signed-division expansion
adds at most six levels to the weighted maximum height. -/
theorem narrowWrapNode_fullIntDiv_height (C : Contract) (Γ : ECtx)
    (a b out : RawExpr) (n : Nat) (wide : 256 ≤ n)
    (typed : intTyOf C Γ (.binop .div a b) = some (.int, n))
    (nonliteral : b.litVal? = none)
    (effectFree : (a.hasIncDec || b.hasIncDec) = false)
    (success : narrowWrapNode C true Γ (.binop .div a b) = .ok out) :
    height out ≤ height (.binop .div a b) + 6 := by
  have hn : ¬ n < 256 := Nat.not_lt_of_ge wide
  simp [narrowWrapNode, typed, nonliteral, effectFree, hn, pure, Except.pure] at success
  simp only [bind, Except.bind, Except.ok.injEq] at success
  rw [← success]
  have hb := height_pos b
  have intCost : cost "int" = 1 := rfl
  have uintCost : cost "uint" = 1 := rfl
  simp only [height, heights, intCost, uintCost, Nat.max_zero]
  omega

/-- All successful unchecked signed-division rewrites fit the maximum of the
full-width expansion budget and the budget for a generated signed cast. -/
theorem narrowWrapNode_intDiv_height (C : Contract) (Γ : ECtx)
    (a b out : RawExpr) (n : Nat)
    (typed : intTyOf C Γ (.binop .div a b) = some (.int, n))
    (success : narrowWrapNode C true Γ (.binop .div a b) = .ok out) :
    height out ≤ height (.binop .div a b) + max 6 (1 + cost (tyName .int n)) := by
  have intCost : cost "int" = 1 := rfl
  have uintCost : cost "uint" = 1 := rfl
  cases literal : b.litVal? with
  | none =>
    cases effects : (a.hasIncDec || b.hasIncDec) with
    | true =>
      simp [narrowWrapNode, typed, literal, effects, pure, Except.pure,
        bind, Except.bind, throw, MonadExceptOf.throw, instMonadExceptOfExcept] at success
    | false =>
      by_cases narrow : n < 256
      · simp [narrowWrapNode, typed, literal, effects, narrow, pure, Except.pure,
          bind, Except.bind] at success
        rw [← success]
        simp only [height, heights, intCost, Nat.max_zero]
        omega
      · have := narrowWrapNode_fullIntDiv_height C Γ a b out n
          (Nat.le_of_not_gt narrow) typed literal effects success
        omega
  | some value =>
    cases value with
    | ofNat k =>
      simp [narrowWrapNode, typed, literal, pure, Except.pure, bind, Except.bind] at success
      rw [← success]
      omega
    | negSucc k =>
      cases k with
      | zero =>
        simp [narrowWrapNode, typed, literal, pure, Except.pure, bind, Except.bind] at success
        rw [← success]
        simp only [height, heights, uintCost, Nat.max_zero]
        omega
      | succ k =>
        simp [narrowWrapNode, typed, literal, pure, Except.pure, bind, Except.bind] at success
        rw [← success]
        omega

end Solidity.ElabCallHeight
