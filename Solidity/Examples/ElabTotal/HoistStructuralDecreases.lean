import Solidity.Correctness.Elab.KnotStable.HoistStructuralDecreases
import Solidity.Examples.ElabTotal.HoistBuiltinDecreases

/-! `StructuralBounds` is satisfiable, and the non-call branch then holds at
every knot. The witness is no `rankV3`: it puts every statement at zero. -/
namespace Solidity.Examples.ElabTotal.HoistStructuralDecreases
open Semantics ElabAgree ElabAgree.HoistStructuralDecreases ElabAgree.HoistBuiltinDecreases
variable (C : Contract)

/-- The structural bounds are part of the bounds for built-in calls, whose
named clause asks for more than the one call production builds. -/
theorem of_builtin {R : RawExpr → RawExpr → Prop} {p : Potential} (B : BuiltinBounds R p)
    (sc : ElabScope) : StructuralBounds C R p sc where
  operand _ _ _ h := B.request sc _ _ (.operand h)
  named f ns args := B.request sc _ _ (.namedCall C f ns args)
  statement _ _ _ h := B.statement sc _ _ h

theorem satisfiable (sc : ElabScope) :
    StructuralBounds C (fun _ _ => True) HoistBuiltinDecreases.simple sc :=
  of_builtin C HoistBuiltinDecreases.simple_bounds sc

/-- The branch at an arbitrary knot, with no premise but the shape of `e`. -/
theorem arbitrary_knot [FreshNames] (k : DecodeKnot C) (e : RawExpr)
    (noncall : ∀ f args, e ≠ .call f args) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    HoistConditional.HoistEntryBelow (ElabV3.weightedRank C HoistBuiltinDecreases.simple)
      (ElabV3.weightedRank C HoistBuiltinDecreases.simple (.hoist e) sc) k e sc st memo :=
  hoistEntryBelow_structural (satisfiable C sc) Nat.lt_trans (fun _ _ _ _ => trivial) e noncall st memo

/-- info: 'Solidity.ElabAgree.HoistBuiltinDecreases.hoist_agree_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms hoist_agree_closed
/-- info: 'Solidity.ElabAgree.HoistStructuralDecreases.hoistEntryBelow_structural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms hoistEntryBelow_structural
/-- info: 'Solidity.Examples.ElabTotal.HoistStructuralDecreases.satisfiable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms satisfiable
/-- info: 'Solidity.Examples.ElabTotal.HoistStructuralDecreases.arbitrary_knot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms arbitrary_knot

end Solidity.Examples.ElabTotal.HoistStructuralDecreases
