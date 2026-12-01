import Solidity.Syntax.Elab.UncheckedEntryV2

namespace Solidity.Examples.Lowering.Sim.UncheckedEntryV2
open Solidity.UncheckedEntryV2

private def arithmetic : RawExpr := .binop .add (.name "a") (.name "b")
private def assignment : RawStmt := .assign (.name "z") arithmetic

-- These are kernel checks of the entry prepass, not producer simulations.
example : prepareEntry false [assignment] = [assignment] := prepareEntry_checked _

example : prepareEntry true [assignment] =
    [.assign (.name "z") (.binop .addW (.name "a") (.name "b"))] := by
  simp only [prepareEntry, prepareList, prepareStmt, arithmetic, assignment]
  rfl

-- The prepass retains a non-integral rational tree for the original fold check.
example : prepareExpr (.binop .div (.num 1) (.num 2)) =
    .binop .div (.num 1) (.num 2) := rfl

-- Region handling must not erase the ordinary arithmetic in a checked block.
example : prepareEntry true [.checked .checking [assignment]] =
    [.checked .checking [assignment]] := by
  simp only [prepareEntry, prepareList, prepareStmt, arithmetic, assignment]
  rfl

-- A compound index keeps its compound capture protocol, while its expression wraps.
example : prepareEntry true [.opAssign .add (.index (.name "xs") arithmetic) (.num 1)] =
    [.opAssign .add (.index (.name "xs")
      (.binop .addW (.name "a") (.name "b"))) (.num 1)] := by
  simp only [prepareEntry, prepareList, prepareStmt, arithmetic, assignment]
  rfl

-- Loop structure and its arbitrary specification survive the prepass.
example (spec : RawLoopSpec) :
    prepareEntry true [.loop spec arithmetic [assignment]] =
      [.loop spec (.binop .addW (.name "a") (.name "b"))
        [.assign (.name "z") (.binop .addW (.name "a") (.name "b"))]] := by
  simp only [prepareEntry, prepareList, prepareStmt, arithmetic, assignment]
  rfl

end Solidity.Examples.Lowering.Sim.UncheckedEntryV2
