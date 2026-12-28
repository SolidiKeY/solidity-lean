import Solidity.Correctness.Elab.KnotStable.RankClosed.LoopPayment
import Solidity.Correctness.Elab.KnotStable.RankClosed.TailLexLift

/-!
# Loop payment at call-tail preparation sites

The `conversion`, `argument`, and `base` bounds use `LoopPayment.OutputsKeep` for
the operand requests. The `lateCopy` declaration has zero charge and
`valueResult` keeps the source arguments.
-/
namespace Solidity.ElabKnotLaws.RankClosed.TailPreparationPayment
open Semantics ElabV2 ElabV3 ElabAgree HoistCallTailDecreases CallArm
open LoopPayment StatementLexLift

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {sc : ElabScope}
  {f : String} {args : List RawExpr} {i : Call}

private theorem request_stays (keep : OutputsKeep R) {e : RawExpr}
    (r : Requests C R e i) (le : hoistLoops e ≤ hoistLoops (.call f args)) :
    Stays payment i sc (payment (.hoist (.call f args)) sc) :=
  stays_nat_iff.mpr (Nat.le_trans
    (stays_nat_iff.mp (requests_stays (sc := sc) (sc' := sc) keep r)) le)

/-- The selected conversion requests only the operand and its structural requests. -/
theorem conversion (keep : OutputsKeep R) {a : RawExpr} (_ : Enters sc f [a])
    (_ : (Conversion.select C sc f [a]).isSome = true) (r : Requests C R a i) :
    Stays payment i sc (payment (.hoist (.call f [a])) sc) :=
  request_stays keep r (part_potential_le hoistWeights (.call f [a]) a List.mem_cons_self)

/-- The ordinary argument preparation requests are paid by the source call. -/
theorem argument (keep : OutputsKeep R) {a : RawExpr} (_ : Dispatched C sc f args)
    (_ : f ≠ callValueName) (ha : a ∈ args) (r : Requests C R a i) :
    Stays payment i sc (payment (.hoist (.call f args)) sc) :=
  request_stays keep r (part_potential_le hoistWeights (.call f args) a ha)

/-- The late copy reads only the captured name and contains no loop. -/
theorem lateCopy (T y x) (_ : Dispatched C sc f args) (_ : f ≠ callValueName)
    (_ : C.evalOrder.binaryLeftToRight = true)
    (_ : f = "constructor" ∨ sc.funs.any (·.1 == f) = true) :
    Stays payment (.stmt (.declMemory T y (some (.name x)))) sc
      (payment (.hoist (.call f args)) sc) :=
  stays_nat_iff.mpr (show 0 ≤ hoistLoops (.call f args) from Nat.zero_le _)

/-- The result request keeps the entire source argument list. -/
theorem valueResult {h rest} (x w) (_ : ValueCall C sc f args h rest) :
    Stays payment (.callRet f args (some x) w false false true false) sc
      (payment (.hoist (.call f args)) sc) := by
  apply stays_nat_iff.mpr
  simp only [payment, exprPotential]
  exact Nat.le_add_left _ _

/-- Preparing the array base descends through the field operand of the sole argument. -/
theorem base (keep : OutputsKeep R) {b : RawExpr}
    (_ : Dispatched C sc callValueName [.field b "push"]) (r : Requests C R b i) :
    Stays payment i sc (payment (.hoist (.call callValueName [.field b "push"])) sc) :=
  request_stays keep r (Nat.le_trans
    (operand_powers (e := .field b "push") List.mem_cons_self)
    (part_potential_le hoistWeights (.call callValueName [.field b "push"])
      (.field b "push") List.mem_cons_self))

end Solidity.ElabKnotLaws.RankClosed.TailPreparationPayment
