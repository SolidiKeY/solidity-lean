import Solidity.Correctness.Lowering.Total.Contract

/-! A runtime probe of a candidate allocation collision. The executable pipeline
check is not a kernel proof of production success. -/
namespace Solidity.Examples.Lowering.Total.BoundaryV2

open Solidity.Correctness.Lowering.Total

def caller : ECtx := [("first00", .val .bool)]
def contract : Contract := { vars := [] }
def scope : ElabScope := { funs := [] }
def input : List RawStmt := [.doWhile {} [] (.bool false)]

/-- Exact lowering, intrinsic elaboration and placement, retaining the counter
at both phase boundaries. Errors from any phase are returned unchanged. -/
def probe : Except String (Nat × Nat) := do
  let ((raw, st), memo) ← (((lowerLoops none input).run scope).run (caller, 0)).run {}
  let ((parts, after), _) ← (((elabStmtsP contract raw).run scope).run st).run memo
  let ctx := ECtx.toNCtx caller
  let _ ← SProg.chain ctx.names ctx.ctx parts
  pure (st.2, after.2)

/-- info: Except.ok (1, 1) -/
#guard_msgs in
#eval probe

def lowered : List RawStmt :=
  [.block [RawStmt.declBool "first0" true,
    .loop {} (.binop .or (.name "first0") (.bool false))
      [RawStmt.setBool "first0" false]]]

/-- The generated first-iteration flag is allocated at zero while the
caller binding remains in the incoming scope. This receipt is kernel checked. -/
theorem lowering_run :
    (((lowerLoops none input).run scope).run (caller, 0)).run {} =
      .ok ((lowered, (caller, 1)), {}) := by
  have nil : lowerList none [] = pure ([], []) := by
    rw [lowerList.eq_def]
  unfold lowerLoops input
  rw [lowerList.eq_def]
  dsimp only
  rw [lowerStmt.eq_def]
  dsimp only
  rw [lowerLoop.eq_def]
  dsimp only
  simp only [nil]
  rfl

example : (inferInstance : FreshNames).parse "first00" = some ("first", 0) := by
  decide +kernel

example : checkFresh contract caller "first0" = .ok () := rfl

example : ¬ SafeSpellings (inferInstance : FreshNames) ["first00"] [("first", 0)] := by
  intro h
  have bad := h.2.2 ("first", 0) (by simp) "first00" (by simp)
  exact bad (by decide +kernel)

end Solidity.Examples.Lowering.Total.BoundaryV2
