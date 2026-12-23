import Solidity.Corpus.Imported
import Solidity.Goals.SolkeyTaclets
import Solidity.Taclets.Calls.Settled
import Solidity.Taclets.EvaluationOrder.Settled
import Solidity.Taclets.Expressions.Settled
import Solidity.Taclets.Memory.Settled
import Solidity.Taclets.Modifiers.Settled
import Solidity.Taclets.Payments.Settled
import Solidity.Taclets.RequireAssert.Settled
import Solidity.Taclets.Storage.Settled

/-!
# solkey `taclets/`, at the initial state

The corpus rows of solkey's `taclets/` directory: one theorem per file, from the
file's `Settled` theorem and the soundness of `⊢` (`Proves.fmlValid`), not one
corollary per function as in `Corpus/TestSuite.lean`.  Each says that every
obligation the goal `Solidity.Goals.solkeyTacletsDerived` lists for the file is
refuted or holds at the contract's initial state (`HoldsInit`).
`taclets_holdsInit` covers all eleven files, from the goal as a hypothesis.

**Against `Obligation.Diamond` and `Obligation.Box`** (`Corpus/Imported.lean`).
Those name the program and state its run, with the input premise proved.  Here
`holds (State.init C) φ` is the whole obligation, a function's parameters still
quantified.  A plain obligation (`N.problems`) keeps both its premises, the input
premise and `wt(storage)`; the second is true at the initial state
(`initStorage_wt`), and `holds_init_wt` removes it where there are no parameters.
`diamond_of_holds` and `box_of_holds` then give the older form from a proof of the
input premise.  A specification (`spec[N]{f}`) has one premise of its own, with no
`wt(storage)` to remove, and keeps its `ensures`: the older form has no place for it.
-/

namespace Solidity.Corpus

variable {C : Contract}

/-! ## From `Settled` to the initial state -/

/-- Every obligation of `obls` is listed in `refuted` or holds at `C`'s initial state. -/
def HoldsInit (obls refuted : List (Fml C [])) : Prop :=
  ∀ φ ∈ obls, φ ∈ refuted ∨ holds (State.init C) φ

/-- **A settled file holds at the initial state**, but for the obligations it lists
as refuted: `⊢` is sound (`Proves.fmlValid`). -/
theorem holdsInit_of_settled {obls refuted : List (Fml C [])}
    (h : Solidity.Taclets.Settled obls refuted) : HoldsInit obls refuted :=
  fun φ hφ => (h.2 φ hφ).imp id fun d => Proves.fmlValid d (State.init C)

/-! ## Without the `wt(storage)` premise -/

/-- An obligation of no parameters, `pre → wt(storage) → ψ`, says `pre → ψ` at the
initial state, whose storage is well formed (`initStorage_wt`). -/
theorem holds_init_wt {pre ψ : Fml C []} :
    holds (State.init C) (.imp pre (.imp (Fml.wt C) ψ)) ↔
      (holds (State.init C) pre → holds (State.init C) ψ) :=
  ⟨fun h hp => h hp initStorage_wt, fun h hp _ => h hp⟩

/-- A diamond obligation of no parameters that holds at the initial state, in the
form of `Corpus/TestSuite.lean`'s rows. -/
theorem diamond_of_holds {Γ' : Ctx} {Q : Prog C [] Γ'} {pre : Fml C []}
    (h : holds (State.init C) (.imp pre (Problem.fml .diamond [] Q)))
    (hp : holds (State.init C) pre) :
    Obligation.Diamond (State.init C) (.imp pre (Problem.fml .diamond [] Q)) :=
  ⟨pre, _, Q, rfl, hp, holds_init_wt.1 h hp⟩

/-- A box obligation of no parameters that holds at the initial state, in the form
of `Corpus/TestSuite.lean`'s rows. -/
theorem box_of_holds {Γ' : Ctx} {Q : Prog C [] Γ'} {pre : Fml C []}
    (h : holds (State.init C) (.imp pre (Problem.fml .box [] Q)))
    (hp : holds (State.init C) pre) :
    Obligation.Box (State.init C) (.imp pre (Problem.fml .box [] Q)) :=
  ⟨pre, _, Q, rfl, hp, holds_init_wt.1 h hp⟩

end Solidity.Corpus

namespace Solidity.Corpus.Taclets

open scoped Scoped

/-! ## The settled files -/

/-- solkey `taclets/Calls.sol`. -/
theorem calls : HoldsInit (Solkey.Taclets.Calls.problems ++
      [spec[Solkey.Taclets.Calls]{specFileLevelEnumAndStruct}])
    [Solkey.Taclets.Calls.bitXorAverage.problem] :=
  holdsInit_of_settled Solidity.Taclets.Calls.settled

/-- solkey `taclets/EvaluationOrder.sol`. -/
theorem evaluationOrder : HoldsInit Solkey.Taclets.EvaluationOrder.problems [] :=
  holdsInit_of_settled Solidity.Taclets.EvaluationOrder.settled

/-- solkey `taclets/Expressions.sol`. -/
theorem expressions : HoldsInit Solkey.Taclets.Expressions.problems
    [Solkey.Taclets.Expressions.unprovableStorageShortCircuitMutation.problem,
     Solkey.Taclets.Expressions.unprovableShiftLeftKeepsWideValue.problem,
     Solkey.Taclets.Expressions.unprovableZeroPowerWideExponent.problem] :=
  holdsInit_of_settled Solidity.Taclets.Expressions.settled

/-- solkey `taclets/Memory.sol`. -/
theorem memory : HoldsInit Solkey.Taclets.Memory.problems
    [Solkey.Taclets.Memory.newArrayLengthUnfold.problem,
     Solkey.Taclets.Memory.newArrayLengthUnfoldField.problem] :=
  holdsInit_of_settled Solidity.Taclets.Memory.settled

/-- solkey `taclets/Modifiers.sol`. -/
theorem modifiers : HoldsInit Solkey.Taclets.Modifiers.problems [] :=
  holdsInit_of_settled Solidity.Taclets.Modifiers.settled

/-- solkey `taclets/Payments.sol`. -/
theorem payments : HoldsInit Solkey.Taclets.Payments.problems [] :=
  holdsInit_of_settled Solidity.Taclets.Payments.settled

/-- solkey `taclets/RequireAssert.sol`. -/
theorem requireAssert : HoldsInit Solkey.Taclets.RequireAssert.problems [] :=
  holdsInit_of_settled Solidity.Taclets.RequireAssert.settled

/-- solkey `taclets/Storage.sol`. -/
theorem storage : HoldsInit (Solkey.Taclets.Storage.problems ++
      [spec[Solkey.Taclets.Storage]{specArrayOfMappingsElement},
       spec[Solkey.Taclets.Storage]{specExistsWitnessBoundedByLength}]) [] :=
  holdsInit_of_settled Solidity.Taclets.Storage.settled

/-- One function's row in the older form, read off its file's theorem. -/
example : Obligation.Diamond (State.init Solkey.Taclets.RequireAssert)
    Solkey.Taclets.RequireAssert.requireHoldsDiamond.problem :=
  diamond_of_holds ((requireAssert _ (.tail _ (.head _))).resolve_left nofun) (by rfl)

/-! ## The eleven files, from the goal -/

/-- **All of `taclets/` at the initial state**, from the plan goal: the conjuncts are
the goal's, `Settled` read as `HoldsInit`.  `Loops`, `NestedArrays` and
`StorageArrays`, not settled yet, are the ones that need `h`. -/
theorem taclets_holdsInit (h : Solidity.Goals.solkeyTacletsDerived) :
    HoldsInit (Solkey.Taclets.Calls.problems ++
        [spec[Solkey.Taclets.Calls]{specFileLevelEnumAndStruct}])
      [Solkey.Taclets.Calls.bitXorAverage.problem] ∧
    HoldsInit Solkey.Taclets.EvaluationOrder.problems [] ∧
    HoldsInit Solkey.Taclets.Expressions.problems
      [Solkey.Taclets.Expressions.unprovableStorageShortCircuitMutation.problem,
       Solkey.Taclets.Expressions.unprovableShiftLeftKeepsWideValue.problem,
       Solkey.Taclets.Expressions.unprovableZeroPowerWideExponent.problem] ∧
    HoldsInit (Solkey.Taclets.Loops.problems ++
        [spec[Solkey.Taclets.Loops]{invariantQuantifiedOverUintPrefix}])
      [Solkey.Taclets.Loops.invariantClosedFormSum.problem,
       Solkey.Taclets.Loops.unprovableInvariantBreakPostcondition.problem,
       Solkey.Taclets.Loops.unprovableInvariantForContinueUpdate.problem,
       Solkey.Taclets.Loops.unprovableInvariantDiamondBreakPostcondition.problem,
       Solkey.Taclets.Loops.unprovableVariantUnreachableBreak.problem,
       Solkey.Taclets.Loops.invariantDiamondBreakOutsideInvariant.problem,
       Solkey.Taclets.Loops.invariantDiamondForBreakOutsideInvariant.problem] ∧
    HoldsInit Solkey.Taclets.Memory.problems
      [Solkey.Taclets.Memory.newArrayLengthUnfold.problem,
       Solkey.Taclets.Memory.newArrayLengthUnfoldField.problem] ∧
    HoldsInit Solkey.Taclets.Modifiers.problems [] ∧
    HoldsInit Solkey.Taclets.NestedArrays.problems [] ∧
    HoldsInit Solkey.Taclets.Payments.problems [] ∧
    HoldsInit Solkey.Taclets.RequireAssert.problems [] ∧
    HoldsInit (Solkey.Taclets.Storage.problems ++
        [spec[Solkey.Taclets.Storage]{specArrayOfMappingsElement},
         spec[Solkey.Taclets.Storage]{specExistsWitnessBoundedByLength}]) [] ∧
    HoldsInit (Solkey.Taclets.StorageArrays.problems ++
        [spec[Solkey.Taclets.StorageArrays]{specFixedArrayOfMappingsElement}]) [] :=
  let ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁⟩ := h
  ⟨holdsInit_of_settled h₁, holdsInit_of_settled h₂, holdsInit_of_settled h₃,
   holdsInit_of_settled h₄, holdsInit_of_settled h₅, holdsInit_of_settled h₆,
   holdsInit_of_settled h₇, holdsInit_of_settled h₈, holdsInit_of_settled h₉,
   holdsInit_of_settled h₁₀, holdsInit_of_settled h₁₁⟩

/-- info: 'Solidity.Corpus.holdsInit_of_settled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms holdsInit_of_settled

/-- info: 'Solidity.Corpus.Taclets.taclets_holdsInit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms taclets_holdsInit

end Solidity.Corpus.Taclets
