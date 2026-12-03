import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopCounter
import Solidity.Examples.Lowering.Total.Pipeline.Allocation.FlagAliases

namespace Solidity.Examples.Lowering.Total.Pipeline.Allocation.LoopCounterExamples

open Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopCounter
open Solidity.Examples.Lowering.Total.BoundaryV2 (caller input lowered lowering_run scope)

private def snapshot (counter : Nat) : Solidity.Correctness.Lowering.Checker.Snapshot :=
  ⟨(caller, counter), {}⟩

/-- The legacy raw witness retains the caller context and memo at its new counter. -/
example :
    (snapshot 1).locals.1 = (snapshot 0).locals.1 ∧
      (snapshot 0).locals.2 ≤ (snapshot 1).locals.2 ∧
      (snapshot 1).memo = (snapshot 0).memo :=
  lowerLoops_preserves none input lowered scope (snapshot 0) (snapshot 1) lowering_run

/-- The alias-safe witness retains the same caller metadata and finishes above
    the floor obtained from the caller's noncanonical `first00` spelling. -/
example :
    (snapshot 2).locals.1 = caller ∧
      ValuesV2.nextIndex
        (Solidity.Correctness.Lowering.Total.Pipeline.Allocation.LoopFlags.protectedNames [] scope caller)
        0 ≤ (snapshot 2).locals.2 ∧
      (snapshot 2).memo = (snapshot 0).memo :=
  reserved_lowerLoops_preserves [] none input _ scope (snapshot 0) (snapshot 2)
    FlagAliases.reserved_alias_run

end Solidity.Examples.Lowering.Total.Pipeline.Allocation.LoopCounterExamples
