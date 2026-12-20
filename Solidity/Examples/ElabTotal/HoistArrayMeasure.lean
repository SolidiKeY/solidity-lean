import Solidity.Correctness.Elab.HoistArrayMeasure

/-! Rooted measure guards at the unchanged production statement callbacks. -/
namespace Solidity.Examples.ElabTotal.HoistArrayMeasure
open Solidity Semantics ElabAgree ElabLoopMeasure ElabCallHeight ElabV2
variable (C : Contract) [FreshNames]

/-- The actual inline type check and refusal precede a callback with no loops
and height at most the maximum of two and the original operand heights. -/
theorem array_guard (rc : ElabRec C) (sc : ElabScope) (args : List RawExpr) :
    let guarded : List RawStmt → ElabM (SProg C) := fun ss =>
      if listCount ss = 0 ∧ listHeight ss ≤ max 2 (heights args) then rc.elabStmtsP ss
      else throw "unexpected array body measure"
    Agree sc (hoistWith C rc (.call "#array" args))
      (hoistWith C {rc with elabStmtsP := guarded} (.call "#array" args)) := by
  apply hoistWith_array_agree
  intro Γ T x _ _ _
  have hguard := And.intro (inlineArrayBody_loopCount T args (toString x))
    (inlineArrayBody_height T args (toString x))
  simpa only [if_pos hguard] using
    (agree_refl sc (rc.elabStmtsP (inlineArrayBody T args (toString x))))

/-- Recognition supplies the exact decoded list; the allocation keeps height two. -/
theorem bytes_guard (rc : ElabRec C) (sc : ElabScope) (f : String) (args : List RawExpr)
    (bs : List Nat) (hb : (RawExpr.call f args).bytesLit? = some bs) :
    let guarded : List RawStmt → ElabM (SProg C) := fun ss =>
      if listCount ss = 0 ∧ listHeight ss = 2 then rc.elabStmtsP ss
      else throw "unexpected literal body measure"
    Agree sc (hoistWith C rc (.call f args))
      (hoistWith C {rc with elabStmtsP := guarded} (.call f args)) := by
  apply hoistWith_bytesLiteral_agree C _ _ sc f args bs hb
  intro x _
  have hguard := And.intro (bytesLiteralBody_loopCount bs (toString x))
    (bytesLiteralBody_height bs (toString x))
  simpa only [if_pos hguard] using
    (agree_refl sc (rc.elabStmtsP (bytesLiteralBody bs (toString x))))

/-- The production empty-literal arm passes the same measure guard. -/
example (rc : ElabRec C) (sc : ElabScope) :
    let guarded : List RawStmt → ElabM (SProg C) := fun ss =>
      if listCount ss = 0 ∧ listHeight ss = 2 then rc.elabStmtsP ss
      else throw "unexpected literal body measure"
    Agree sc (hoistWith C rc (.call "#bytes" []))
      (hoistWith C {rc with elabStmtsP := guarded} (.call "#bytes" [])) :=
  bytes_guard C rc sc "#bytes" [] [] rfl

/-- Empty bytes are recognized and still request a height-two allocation. -/
example : (RawExpr.call "#bytes" []).bytesLit? = some [] ∧
    listCount (bytesLiteralBody [] "mv0") = 0 ∧
    listHeight (bytesLiteralBody [] "mv0") = 2 := by
  exact ⟨rfl, bytesLiteralBody_loopCount [] "mv0", bytesLiteralBody_height [] "mv0"⟩

/-- A nonempty array of height-one operands has a height-two callback, equal
in height to its source call: strict V2 height descent would be false. -/
example : heights [.num 7] = 1 ∧
    listHeight (inlineArrayBody (.named "uint256") [.num 7] "mv0") =
      height (.call "#array" [.num 7]) ∧
    ¬ listHeight (inlineArrayBody (.named "uint256") [.num 7] "mv0") <
      height (.call "#array" [.num 7]) := by
  decide

end Solidity.Examples.ElabTotal.HoistArrayMeasure
