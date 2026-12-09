import Solidity.Correctness.Lowering.Sim.Match.DiagramV4.Freshness
import Solidity.Examples.Lowering.Sim.CheckedOverflowV4
import Solidity.Examples.Lowering.Sim.ConstructorV4
import Solidity.Examples.Lowering.Sim.CalleeResidualV4.Constructor

namespace Solidity.Examples.Lowering.Sim.DiagramV4.Freshness

open Solidity.Correctness.Lowering
open Solidity.Correctness.Lowering.Sim
open Solidity.Goals.Shrink.Lowering
local instance : FreshNames := productionNames

/-- The actual checked empty loop derives both counter growth and exact preservation. -/
theorem loop_control : LowerFresh CheckedOverflowV4.emptyBody CheckedOverflowV4.emptyEmitted :=
  Sim.DiagramV4.lower_fresh_of_productionV2 CheckedOverflowV4.empty_production

/-- The published nonempty `x = x + x;` lowering derives freshness without decoding. -/
theorem nonempty_loop_control :
    ∃ b u, b.site = .loop ∧ b.input.raw ≠ [] ∧ Lowered b u ∧ LowerFresh b u := by
  refine ⟨_, _, ?_, ?_, CheckedOverflowV4.arithmetic_lowered,
    Sim.DiagramV4.lower_fresh_of_lowered CheckedOverflowV4.arithmetic_lowered⟩
  · rfl
  · intro h; cases h

/-- Project the precise loop-local and memo clause from derived freshness. -/
theorem loop_snapshot_control :
    CheckedOverflowV4.emptyEmitted.output.afterLower.locals.1 =
      CheckedOverflowV4.emptyBody.input.before.locals.1 ∧
    CheckedOverflowV4.emptyEmitted.output.afterLower.memo =
      CheckedOverflowV4.emptyBody.input.before.memo :=
  loop_control.2 rfl

/-- The genuine constructor fixture executes lowering without an elaboration axiom. -/
theorem callee_control : LowerFresh ConstructorV4.constructorBody ConstructorV4.constructorEmitted :=
  Sim.DiagramV4.lower_fresh_of_lowered ConstructorV4.constructor_production.1

open CalleeResidualV4.Constructor.Diagnostics.RecursiveEndpoint

/-- The existing recursive endpoint retains arbitrary caller state and frame metadata. -/
theorem recursive_lowered (locals : ECtx) (scope outer : ElabScope) (rf : RecFrame)
    (before : Checker.Snapshot) (counter : Nat) :
    Lowered (body locals scope outer rf before counter)
      (emitted locals outer rf before counter) :=
  (receipt locals scope outer rf before counter).1.1

/-- Derive freshness from actual recursive lowering, including arbitrary memo contents. -/
theorem recursive_control (locals : ECtx) (scope outer : ElabScope) (rf : RecFrame)
    (before : Checker.Snapshot) (counter : Nat) :
    LowerFresh (body locals scope outer rf before counter)
      (emitted locals outer rf before counter) :=
  Sim.DiagramV4.lower_fresh_of_lowered
    (recursive_lowered locals scope outer rf before counter)

/-- Production applications retain arbitrary configurable fresh-name tables. -/
theorem arbitrary_names_control [FreshNames] {b : Body} {u : Emitted}
    (run : Lowered b u) : LowerFresh b u :=
  Sim.DiagramV4.lower_fresh_of_lowered run

/-- The ordinary diagram keeps its association while freshness is derived from production. -/
theorem ordinary_receipt_control {b : Body} {u : Emitted}
    {m : Solidity.Lowering.V07.ContextMap b.ctx u.Γ}
    (run : Production b u) (assoc : diagramV4Ordinary.Assoc b u m) :
    LowerFresh b u ∧ diagramV4Ordinary.Assoc b u m :=
  ⟨Sim.DiagramV4.lower_fresh_of_production run, assoc⟩

end Solidity.Examples.Lowering.Sim.DiagramV4.Freshness
