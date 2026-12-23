import Solidity.Goals.SolkeyTaclets
import Solidity.Taclets.Calls.Settled
import Solidity.Taclets.Loops.Refuted
import Solidity.Taclets.Loops.RefutedLong
import Solidity.Taclets.Memory.Refuted
import Solidity.Taclets.RequireAssert.Settled

/-! Pin for the plan goal `solkeyTacletsDerived`, with the `Calls` and `RequireAssert`
conjuncts, and the refuted lists of `Loops` and `Memory`: every listed function is refuted. -/

namespace Solidity.Goals

open scoped Scoped

/--
info: open Solidity.Goals.solkeyTacletsDerived ← Solidity.Taclets.solkey_taclets_derived plan st0-solkey-taclets-import
-/
#guard_msgs in
#roadmap_goal solkeyTacletsDerived

/-- `RequireAssert.sol`, the ninth conjunct, is settled with nothing refuted. -/
example : Solidity.Taclets.Settled Solkey.Taclets.RequireAssert.problems [] := Solidity.Taclets.RequireAssert.settled

/-- `Calls.sol`, the first conjunct, is settled with `bitXorAverage` refuted. -/
example : Solidity.Taclets.Settled (Solkey.Taclets.Calls.problems ++
      [spec[Solkey.Taclets.Calls]{specFileLevelEnumAndStruct}])
    [Solkey.Taclets.Calls.bitXorAverage.problem] := Solidity.Taclets.Calls.settled

/-- The refuted list of `Loops.sol`, the fourth conjunct, holds only refuted functions. -/
example : ∀ φ ∈
    [Solkey.Taclets.Loops.invariantClosedFormSum.problem,
     Solkey.Taclets.Loops.unprovableInvariantBreakPostcondition.problem,
     Solkey.Taclets.Loops.unprovableInvariantForContinueUpdate.problem,
     Solkey.Taclets.Loops.unprovableInvariantDiamondBreakPostcondition.problem,
     Solkey.Taclets.Loops.unprovableVariantUnreachableBreak.problem,
     Solkey.Taclets.Loops.invariantDiamondBreakOutsideInvariant.problem,
     Solkey.Taclets.Loops.invariantDiamondForBreakOutsideInvariant.problem],
    ¬ (⊢ φ) := by
  simp only [List.forall_mem_cons]
  exact ⟨Solkey.Taclets.Loops.invariantClosedFormSum.refuted,
    Solkey.Taclets.Loops.unprovableInvariantBreakPostcondition.refuted,
    Solkey.Taclets.Loops.unprovableInvariantForContinueUpdate.refuted,
    Solkey.Taclets.Loops.unprovableInvariantDiamondBreakPostcondition.refuted,
    Solkey.Taclets.Loops.unprovableVariantUnreachableBreak.refuted,
    Solkey.Taclets.Loops.invariantDiamondBreakOutsideInvariant.refuted,
    Solkey.Taclets.Loops.invariantDiamondForBreakOutsideInvariant.refuted,
    fun _ h => nomatch h⟩

/-- The refuted list of `Memory.sol`, the fifth conjunct, holds only refuted functions. -/
example : ∀ φ ∈
    [Solkey.Taclets.Memory.newArrayLengthUnfold.problem,
     Solkey.Taclets.Memory.newArrayLengthUnfoldField.problem],
    ¬ (⊢ φ) := by
  simp only [List.forall_mem_cons]
  exact ⟨Solkey.Taclets.Memory.newArrayLengthUnfold.refuted,
    Solkey.Taclets.Memory.newArrayLengthUnfoldField.refuted,
    fun _ h => nomatch h⟩

end Solidity.Goals
