import Solidity.Counterexamples.DeleteFamilyGenericOverlap
import Solidity.Counterexamples.DiamondTry
import Solidity.Counterexamples.PreFixSortAnnotations
import Solidity.Counterexamples.StaticRuntimeSort
import Solidity.Examples.RedTeam.Backend.AliasNoWorld
import Solidity.Examples.RedTeam.Backend.ShortErrorData
import Solidity.Examples.RedTeam.Backend.TransientSstore
import Solidity.Examples.RedTeam.Backend.YulCommentCarriageReturn
import Solidity.Examples.RedTeam.Calculus.DiamondRecursion
import Solidity.Examples.RedTeam.Calculus.NotationAndPrecedence
import Solidity.Examples.RedTeam.Calculus.NotationHiddenBinder
import Solidity.Examples.RedTeam.Calculus.NotationInternalMsgValue
import Solidity.Examples.RedTeam.Calculus.NotationNarrowSpec
import Solidity.Examples.RedTeam.Calculus.NotationUndefinedEq
import Solidity.Examples.RedTeam.Calculus.NotationUpdateBox
import Solidity.Examples.RedTeam.Calculus.PreconditionsNested
import Solidity.Examples.RedTeam.Calculus.SpecInvariantNoCtor
import Solidity.Examples.RedTeam.Calculus.SpecOldBalance
import Solidity.Examples.RedTeam.Calculus.SpecOverload
import Solidity.Examples.RedTeam.Calculus.SpecReturnShadow
import Solidity.Examples.RedTeam.Calculus.StmtAssignableDangling
import Solidity.Examples.RedTeam.Calculus.TermsHaltingIndex
import Solidity.Examples.RedTeam.Calculus.TermsWtSymbol
import Solidity.Examples.RedTeam.Evm.Dup17
import Solidity.Examples.RedTeam.Frontend.AttachedCallLegacy
import Solidity.Examples.RedTeam.Frontend.ConstantWrapViaIR
import Solidity.Examples.RedTeam.Frontend.FallbackInvariant
import Solidity.Examples.RedTeam.Frontend.ForcedBalanceInvariant
import Solidity.Examples.RedTeam.Frontend.IndexedEmitLegacy
import Solidity.Examples.RedTeam.Frontend.NamedArgsViaIR
import Solidity.Examples.RedTeam.Frontend.QuotedInvariant
import Solidity.Examples.RedTeam.Source.AnonymousEvent
import Solidity.Examples.RedTeam.Source.BaseArgOrder
import Solidity.Examples.RedTeam.Source.ConstructorBalance
import Solidity.Examples.RedTeam.Source.ConstructorSelfPayment
import Solidity.Examples.RedTeam.Source.GetterIndexRevert
import Solidity.Examples.RedTeam.Source.IndexedEventOrder
import Solidity.Examples.RedTeam.Source.Run
import Solidity.Examples.RedTeam.Source.StructSignature
import Solidity.Examples.RedTeam.Statements.BackendTotalZeroBound
import Solidity.Examples.RedTeam.Statements.GoalPinsUnsat
import Solidity.Examples.RedTeam.Statements.InFragmentNames
import Solidity.Examples.RedTeam.StorageLayout.BoolPacking
import Solidity.Examples.RedTeam.StorageLayout.ReferenceChecks
import Solidity.Examples.RedTeam.Syntax.LiteralFolding
import Solidity.Examples.RedTeam.Syntax.NegNegPrinter
import Solidity.Examples.RedTeam.Trust.AxiomInjectionLint
import Solidity.Examples.RedTeam.Trust.ExternBoundary
import Solidity.Examples.RedTeam.Trust.HeadlineAxioms
import Solidity.Examples.RedTeam.Typing.AddressRange
import Solidity.Examples.RedTeam.Typing.BytesIntMix
import Solidity.Examples.RedTeam.Typing.ConstantWrite
import Solidity.Examples.RedTeam.Typing.EnumConversions
import Solidity.Examples.RedTeam.Typing.Mutability
import Solidity.Examples.RedTeam.Typing.NarrowRootWrite

/-! # Candidate statement for `Solidity.Goals.soundnessRedTeam` (draft, unfrozen)

The plan goal `soundnessRedTeam` (`rt-soundness-red-team`) is still `Unstated`.  This module
proposes one candidate, **corpus closure**, for review; it binds nothing and no module imports it
(only the generated root `SolidityExamples.lean`).
Decision H7150 (Q-RT1) chose this option: a regression ratchet that pins the known defects,
not a soundness claim, so every fix edits it.  Binding the goal to it is a later step.

**Candidate.** `RedTeamCorpusClosed` says: every catalogued red-team finding is closed by a named,
kernel-checked regression, and the regression has exactly the expected outcome.  A finding is one
corpus module; its `outcome` is the conjunction of the exact types of the named witness
theorems (`type_of% @name`), so the statement changes whenever a witness changes its statement,
and the proof `redTeamCorpusClosed` cites each witness by name.  "Exact expected outcome" means
the kernel part of the finding: where the contradicting side is a solc run, a Node test or a
printed `#guard_msgs`, the witness is the model's half only, and `partialEvidence` names the module
and where the rest of the evidence lives.

**What it is not.** Corpus closure records that the regressions *hold*; most of them pin a
defect (a proved obligation that a run contradicts, a model run that differs from solc).  It is
not a soundness theorem of the calculus, the elaborator or the compiler, and a later fix that
removes a defect must change the witness and therefore this statement.

**Classification.** `Family` follows the corpus directories; `Kind` is the kind of finding.
`catalogue` lists the 42 findings the candidate covers (at least one kernel proposition per
module).  `uncovered` lists the 13 modules it cannot cover yet, with the reason: their evidence is
`#guard`/`#guard_msgs` evaluation or `run_elab` metaprogramming (an axiom query, a lint
blind spot shown by an external Node test), which is checked when the module builds but is no
proposition the kernel holds.  Covered modules with additional evaluation-only or external evidence say so
in `partialEvidence`.  `#red_team_census` (below) fails unless the two lists partition exactly
the imported modules under `Solidity.Examples.RedTeam` and `Solidity.Counterexamples`. -/

namespace Solidity.Examples.RedTeam.Statement

open Lean

/-- The corpus directories. -/
inductive Family
  | trust | statements | storageLayout | syntax | evm | typing | source | backend | frontend
  | calculus | counterexample
  deriving DecidableEq, Repr

/-- The kind of finding a regression pins. -/
inductive Kind
  /-- A proved obligation or valid formula that a run, solc or the intended reading contradicts. -/
  | provedButWrong
  /-- A model run, value or translation that differs from what solc 0.8 does. -/
  | runDiverges
  /-- The elaborator accepts a program solc 0.8 rejects, and the model runs it. -/
  | acceptsRejected
  /-- A goal or plan statement that is false, vacuous or weaker than its name. -/
  | statementDefect
  /-- A rule or annotation table that is inconsistent or unfaithful (`Counterexamples/`). -/
  | ruleInconsistent
  /-- A checker that misses what it should catch. -/
  | checkerGap
  /-- A documented boundary: nothing false is shown, a clause or case is never reached. -/
  | boundary
  deriving DecidableEq, Repr

/-- A catalogued finding: its module, family, kind and exact expected outcome. -/
structure Finding where
  module : Lean.Name
  family : Family
  kind : Kind
  outcome : Prop

/-- Every finding of the list holds its expected outcome. -/
def Closed : List Finding → Prop
  | [] => True
  | f :: fs => f.outcome ∧ Closed fs

open Solidity.Examples.RedTeam in
/-- The covered findings, by family, each with the named witnesses of its expected outcome. -/
def catalogue : List Finding := [
  -- Counterexamples
  ⟨`Solidity.Counterexamples.DeleteFamilyGenericOverlap, .counterexample, .ruleInconsistent,
    type_of% @Solidity.Counterexamples.DeleteFamilyGenericOverlap.delValue_overlap_inconsistent ∧
    type_of% @Solidity.Counterexamples.DeleteFamilyGenericOverlap.selectStDelNode_overlap_inconsistent⟩,
  ⟨`Solidity.Counterexamples.DiamondTry, .counterexample, .ruleInconsistent,
    type_of% @Solidity.Counterexamples.DiamondTry.callback_diamond_false⟩,
  ⟨`Solidity.Counterexamples.PreFixSortAnnotations, .counterexample, .ruleInconsistent,
    type_of% @Solidity.Counterexamples.PreFixSortAnnotations.preFix_rootCopy_not_faithful ∧
    type_of% @Solidity.Counterexamples.PreFixSortAnnotations.preFix_readSelect_not_faithful⟩,
  ⟨`Solidity.Counterexamples.StaticRuntimeSort, .counterexample, .ruleInconsistent,
    type_of% @Solidity.Counterexamples.StaticRuntimeSort.array_runtime_not_le_static ∧
    type_of% @Solidity.Counterexamples.StaticRuntimeSort.mapping_runtime_not_le_static⟩,
  -- Backend
  ⟨`Solidity.Examples.RedTeam.Backend.AliasNoWorld, .backend, .statementDefect,
    type_of% @Backend.AliasNoWorld.no_free_path ∧ type_of% @Backend.AliasNoWorld.passes_yet_no_input⟩,
  ⟨`Solidity.Examples.RedTeam.Backend.ShortErrorData, .backend, .runDiverges,
    type_of% @Backend.ShortErrorData.decodes ∧ type_of% @Backend.ShortErrorData.source_decodes ∧
    type_of% @Backend.ShortErrorData.padded_decodes⟩,
  ⟨`Solidity.Examples.RedTeam.Backend.TransientSstore, .backend, .runDiverges,
    type_of% @Backend.TransientSstore.code_sstore ∧ type_of% @Backend.TransientSstore.code_same ∧
    type_of% @Backend.TransientSstore.accepted⟩,
  ⟨`Solidity.Examples.RedTeam.Backend.YulCommentCarriageReturn, .backend, .runDiverges,
    type_of% @Backend.YulCommentCarriageReturn.comment_runs_past_cr⟩,
  -- Calculus
  ⟨`Solidity.Examples.RedTeam.Calculus.DiamondRecursion, .calculus, .provedButWrong,
    type_of% @Calculus.DiamondRecursion.spinEnds ∧ type_of% @Calculus.DiamondRecursion.spin_never_returns⟩,
  ⟨`Solidity.Examples.RedTeam.Calculus.NotationAndPrecedence, .calculus, .provedButWrong,
    type_of% @Calculus.NotationAndPrecedence.neg_andand ∧
    type_of% @Calculus.NotationAndPrecedence.neg_and_refuted ∧
    type_of% @Calculus.NotationAndPrecedence.upd_andand ∧
    type_of% @Calculus.NotationAndPrecedence.upd_and_refuted⟩,
  ⟨`Solidity.Examples.RedTeam.Calculus.NotationHiddenBinder, .calculus, .provedButWrong,
    type_of% @Calculus.NotationHiddenBinder.unsigned_valid ∧
    type_of% @Calculus.NotationHiddenBinder.signed_refuted ∧
    type_of% @Calculus.NotationHiddenBinder.print_read_back⟩,
  ⟨`Solidity.Examples.RedTeam.Calculus.NotationInternalMsgValue, .calculus, .provedButWrong,
    type_of% @Calculus.NotationInternalMsgValue.spec_g ∧
    type_of% @Calculus.NotationInternalMsgValue.g_returns_value⟩,
  ⟨`Solidity.Examples.RedTeam.Calculus.NotationNarrowSpec, .calculus, .provedButWrong,
    type_of% @Calculus.NotationNarrowSpec.spec_top ∧ type_of% @Calculus.NotationNarrowSpec.spec_bump ∧
    type_of% @Calculus.NotationNarrowSpec.fml_u8⟩,
  ⟨`Solidity.Examples.RedTeam.Calculus.NotationUndefinedEq, .calculus, .provedButWrong,
    type_of% @Calculus.NotationUndefinedEq.sub_eq ∧ type_of% @Calculus.NotationUndefinedEq.sub_ne ∧
    type_of% @Calculus.NotationUndefinedEq.div_eq ∧
    type_of% @Calculus.NotationUndefinedEq.no_trichotomy ∧
    type_of% @Calculus.NotationUndefinedEq.spec_zero⟩,
  ⟨`Solidity.Examples.RedTeam.Calculus.NotationUpdateBox, .calculus, .provedButWrong,
    type_of% @Calculus.NotationUpdateBox.box_false ∧
    type_of% @Calculus.NotationUpdateBox.diamond_not_false ∧
    type_of% @Calculus.NotationUpdateBox.box_assumes⟩,
  ⟨`Solidity.Examples.RedTeam.Calculus.PreconditionsNested, .calculus, .checkerGap,
    type_of% @Calculus.PreconditionsNested.possible ∧ type_of% @Calculus.PreconditionsNested.valid⟩,
  ⟨`Solidity.Examples.RedTeam.Calculus.SpecInvariantNoCtor, .calculus, .provedButWrong,
    type_of% @Calculus.SpecInvariantNoCtor.spec_get ∧
    type_of% @Calculus.SpecInvariantNoCtor.deployed_get⟩,
  ⟨`Solidity.Examples.RedTeam.Calculus.SpecOldBalance, .calculus, .provedButWrong,
    type_of% @Calculus.SpecOldBalance.spec_pay ∧ type_of% @Calculus.SpecOldBalance.pay_debits⟩,
  ⟨`Solidity.Examples.RedTeam.Calculus.SpecOverload, .calculus, .boundary,
    type_of% @Calculus.SpecOverload.spec_h ∧ type_of% @Calculus.SpecOverload.two_overloads⟩,
  ⟨`Solidity.Examples.RedTeam.Calculus.SpecReturnShadow, .calculus, .boundary,
    type_of% @Calculus.SpecReturnShadow.spec_f⟩,
  ⟨`Solidity.Examples.RedTeam.Calculus.StmtAssignableDangling, .calculus, .provedButWrong,
    type_of% @Calculus.StmtAssignableDangling.poison_assigns_nothing ∧
    type_of% @Calculus.StmtAssignableDangling.poison_is_seen⟩,
  ⟨`Solidity.Examples.RedTeam.Calculus.TermsHaltingIndex, .calculus, .provedButWrong,
    type_of% @Calculus.TermsHaltingIndex.mapping_index ∧
    type_of% @Calculus.TermsHaltingIndex.index_is_not_zero⟩,
  ⟨`Solidity.Examples.RedTeam.Calculus.TermsWtSymbol, .calculus, .provedButWrong,
    type_of% @Calculus.TermsWtSymbol.wtTerm_valid ∧
    type_of% @Calculus.TermsWtSymbol.wtPredicate_not_valid ∧
    type_of% @Calculus.TermsWtSymbol.wtTerm_not_predicate⟩,
  -- Evm
  ⟨`Solidity.Examples.RedTeam.Evm.Dup17, .evm, .runDiverges,
    type_of% @Evm.Dup17.pushWide_frag ∧ type_of% @Evm.Dup17.pushWide_dup17 ∧
    type_of% @Evm.Dup17.pushWide_runs⟩,
  -- Frontend
  ⟨`Solidity.Examples.RedTeam.Frontend.AttachedCallLegacy, .frontend, .runDiverges,
    type_of% @Frontend.AttachedCallLegacy.model_returns_12 ∧
    type_of% @Frontend.AttachedCallLegacy.model_not_21⟩,
  ⟨`Solidity.Examples.RedTeam.Frontend.ConstantWrapViaIR, .frontend, .runDiverges,
    type_of% @Frontend.ConstantWrapViaIR.model_a_returns ∧
    type_of% @Frontend.ConstantWrapViaIR.model_f_fails⟩,
  ⟨`Solidity.Examples.RedTeam.Frontend.FallbackInvariant, .frontend, .provedButWrong,
    type_of% @Frontend.FallbackInvariant.get_spec ∧
    type_of% @Frontend.FallbackInvariant.get_panics_after_fallback⟩,
  ⟨`Solidity.Examples.RedTeam.Frontend.ForcedBalanceInvariant, .frontend, .provedButWrong,
    type_of% @Frontend.ForcedBalanceInvariant.get_spec⟩,
  ⟨`Solidity.Examples.RedTeam.Frontend.IndexedEmitLegacy, .frontend, .runDiverges,
    type_of% @Frontend.IndexedEmitLegacy.model_returns_12 ∧
    type_of% @Frontend.IndexedEmitLegacy.model_not_21⟩,
  ⟨`Solidity.Examples.RedTeam.Frontend.NamedArgsViaIR, .frontend, .runDiverges,
    type_of% @Frontend.NamedArgsViaIR.model_returns_123 ∧
    type_of% @Frontend.NamedArgsViaIR.model_not_231⟩,
  ⟨`Solidity.Examples.RedTeam.Frontend.QuotedInvariant, .frontend, .runDiverges,
    type_of% @Frontend.QuotedInvariant.literal_values_differ⟩,
  -- Statements
  ⟨`Solidity.Examples.RedTeam.Statements.BackendTotalZeroBound, .statements, .statementDefect,
    type_of% @Statements.BackendTotalZeroBound.array_unrepresented ∧
    type_of% @Statements.BackendTotalZeroBound.passes_yet_no_input⟩,
  ⟨`Solidity.Examples.RedTeam.Statements.GoalPinsUnsat, .statements, .statementDefect,
    type_of% @Statements.GoalPinsUnsat.goalPinsCorrect_false ∧
    type_of% @Statements.GoalPinsUnsat.folded_ignores_body⟩,
  ⟨`Solidity.Examples.RedTeam.Statements.InFragmentNames, .statements, .statementDefect,
    type_of% @Statements.InFragmentNames.accepted_of_no_entries ∧
    type_of% @Statements.InFragmentNames.inFragment_iff_names⟩,
  -- StorageLayout
  ⟨`Solidity.Examples.RedTeam.StorageLayout.BoolPacking, .storageLayout, .runDiverges,
    type_of% @StorageLayout.BoolPacking.second_bool_mismatch ∧
    type_of% @StorageLayout.BoolPacking.fixed_bool_mismatch ∧
    type_of% @StorageLayout.BoolPacking.tail_mismatch ∧
    type_of% @StorageLayout.BoolPacking.struct_bool_mismatch ∧
    type_of% @StorageLayout.BoolPacking.dynamic_bool_stride_mismatch ∧
    type_of% @StorageLayout.BoolPacking.shared_ancestor_offsets⟩,
  -- Trust
  ⟨`Solidity.Examples.RedTeam.Trust.ExternBoundary, .trust, .checkerGap,
    type_of% @Trust.ExternBoundary.kernel_zero⟩,
  -- Typing
  ⟨`Solidity.Examples.RedTeam.Typing.AddressRange, .typing, .acceptsRejected,
    type_of% @Typing.AddressRange.wide_runs⟩,
  ⟨`Solidity.Examples.RedTeam.Typing.BytesIntMix, .typing, .acceptsRejected,
    type_of% @Typing.BytesIntMix.mix_runs ∧ type_of% @Typing.BytesIntMix.add_reverts⟩,
  ⟨`Solidity.Examples.RedTeam.Typing.ConstantWrite, .typing, .acceptsRejected,
    type_of% @Typing.ConstantWrite.run_ok⟩,
  ⟨`Solidity.Examples.RedTeam.Typing.EnumConversions, .typing, .acceptsRejected,
    type_of% @Typing.EnumConversions.mix_runs ∧ type_of% @Typing.EnumConversions.big_panics⟩,
  ⟨`Solidity.Examples.RedTeam.Typing.Mutability, .typing, .acceptsRejected,
    type_of% @Typing.Mutability.run_ok⟩,
  ⟨`Solidity.Examples.RedTeam.Typing.NarrowRootWrite, .typing, .acceptsRejected,
    type_of% @Typing.NarrowRootWrite.wide_runs⟩]

/-- **Candidate statement (corpus closure).** Every catalogued finding holds its exact
expected outcome. -/
def RedTeamCorpusClosed : Prop := Closed catalogue

open Solidity.Examples.RedTeam in
/-- The candidate holds over the landed corpus: each conjunct is the named witness. -/
theorem redTeamCorpusClosed : RedTeamCorpusClosed :=
  ⟨⟨@Solidity.Counterexamples.DeleteFamilyGenericOverlap.delValue_overlap_inconsistent,
    @Solidity.Counterexamples.DeleteFamilyGenericOverlap.selectStDelNode_overlap_inconsistent⟩,
   @Solidity.Counterexamples.DiamondTry.callback_diamond_false,
   ⟨@Solidity.Counterexamples.PreFixSortAnnotations.preFix_rootCopy_not_faithful,
    @Solidity.Counterexamples.PreFixSortAnnotations.preFix_readSelect_not_faithful⟩,
   ⟨@Solidity.Counterexamples.StaticRuntimeSort.array_runtime_not_le_static,
    @Solidity.Counterexamples.StaticRuntimeSort.mapping_runtime_not_le_static⟩,
   ⟨@Backend.AliasNoWorld.no_free_path, @Backend.AliasNoWorld.passes_yet_no_input⟩,
   ⟨@Backend.ShortErrorData.decodes, @Backend.ShortErrorData.source_decodes,
    @Backend.ShortErrorData.padded_decodes⟩,
   ⟨@Backend.TransientSstore.code_sstore, @Backend.TransientSstore.code_same,
    @Backend.TransientSstore.accepted⟩,
   @Backend.YulCommentCarriageReturn.comment_runs_past_cr,
   ⟨@Calculus.DiamondRecursion.spinEnds, @Calculus.DiamondRecursion.spin_never_returns⟩,
   ⟨@Calculus.NotationAndPrecedence.neg_andand, @Calculus.NotationAndPrecedence.neg_and_refuted,
    @Calculus.NotationAndPrecedence.upd_andand, @Calculus.NotationAndPrecedence.upd_and_refuted⟩,
   ⟨@Calculus.NotationHiddenBinder.unsigned_valid, @Calculus.NotationHiddenBinder.signed_refuted,
    @Calculus.NotationHiddenBinder.print_read_back⟩,
   ⟨@Calculus.NotationInternalMsgValue.spec_g, @Calculus.NotationInternalMsgValue.g_returns_value⟩,
   ⟨@Calculus.NotationNarrowSpec.spec_top, @Calculus.NotationNarrowSpec.spec_bump,
    @Calculus.NotationNarrowSpec.fml_u8⟩,
   ⟨@Calculus.NotationUndefinedEq.sub_eq, @Calculus.NotationUndefinedEq.sub_ne,
    @Calculus.NotationUndefinedEq.div_eq, @Calculus.NotationUndefinedEq.no_trichotomy,
    @Calculus.NotationUndefinedEq.spec_zero⟩,
   ⟨@Calculus.NotationUpdateBox.box_false, @Calculus.NotationUpdateBox.diamond_not_false,
    @Calculus.NotationUpdateBox.box_assumes⟩,
   ⟨@Calculus.PreconditionsNested.possible, @Calculus.PreconditionsNested.valid⟩,
   ⟨@Calculus.SpecInvariantNoCtor.spec_get, @Calculus.SpecInvariantNoCtor.deployed_get⟩,
   ⟨@Calculus.SpecOldBalance.spec_pay, @Calculus.SpecOldBalance.pay_debits⟩,
   ⟨@Calculus.SpecOverload.spec_h, @Calculus.SpecOverload.two_overloads⟩,
   @Calculus.SpecReturnShadow.spec_f,
   ⟨@Calculus.StmtAssignableDangling.poison_assigns_nothing,
    @Calculus.StmtAssignableDangling.poison_is_seen⟩,
   ⟨@Calculus.TermsHaltingIndex.mapping_index, @Calculus.TermsHaltingIndex.index_is_not_zero⟩,
   ⟨@Calculus.TermsWtSymbol.wtTerm_valid, @Calculus.TermsWtSymbol.wtPredicate_not_valid,
    @Calculus.TermsWtSymbol.wtTerm_not_predicate⟩,
   ⟨@Evm.Dup17.pushWide_frag, @Evm.Dup17.pushWide_dup17, @Evm.Dup17.pushWide_runs⟩,
   ⟨@Frontend.AttachedCallLegacy.model_returns_12, @Frontend.AttachedCallLegacy.model_not_21⟩,
   ⟨@Frontend.ConstantWrapViaIR.model_a_returns, @Frontend.ConstantWrapViaIR.model_f_fails⟩,
   ⟨@Frontend.FallbackInvariant.get_spec, @Frontend.FallbackInvariant.get_panics_after_fallback⟩,
   @Frontend.ForcedBalanceInvariant.get_spec,
   ⟨@Frontend.IndexedEmitLegacy.model_returns_12, @Frontend.IndexedEmitLegacy.model_not_21⟩,
   ⟨@Frontend.NamedArgsViaIR.model_returns_123, @Frontend.NamedArgsViaIR.model_not_231⟩,
   @Frontend.QuotedInvariant.literal_values_differ,
   ⟨@Statements.BackendTotalZeroBound.array_unrepresented,
    @Statements.BackendTotalZeroBound.passes_yet_no_input⟩,
   ⟨@Statements.GoalPinsUnsat.goalPinsCorrect_false, @Statements.GoalPinsUnsat.folded_ignores_body⟩,
   ⟨@Statements.InFragmentNames.accepted_of_no_entries,
    @Statements.InFragmentNames.inFragment_iff_names⟩,
   ⟨@StorageLayout.BoolPacking.second_bool_mismatch, @StorageLayout.BoolPacking.fixed_bool_mismatch,
    @StorageLayout.BoolPacking.tail_mismatch, @StorageLayout.BoolPacking.struct_bool_mismatch,
    @StorageLayout.BoolPacking.dynamic_bool_stride_mismatch,
    @StorageLayout.BoolPacking.shared_ancestor_offsets⟩,
   @Trust.ExternBoundary.kernel_zero,
   @Typing.AddressRange.wide_runs,
   ⟨@Typing.BytesIntMix.mix_runs, @Typing.BytesIntMix.add_reverts⟩,
   @Typing.ConstantWrite.run_ok,
   ⟨@Typing.EnumConversions.mix_runs, @Typing.EnumConversions.big_panics⟩,
   @Typing.Mutability.run_ok,
   @Typing.NarrowRootWrite.wide_runs,
   trivial⟩

/-- Why a corpus module has no kernel proposition in the candidate. -/
inductive Gap
  /-- The finding is shown by `#guard`/`#guard_msgs` evaluation (compiled code), or by an
  anonymous `example` that no statement can name. -/
  | evalOnly
  /-- The finding is shown by `run_elab` metaprogramming or an external Node test. -/
  | metaOnly
  /-- The contradicting side is outside the repository's Lean: a solc run or a Node test. -/
  | external
  /-- A shared helper of its family, not a finding. -/
  | helper
  deriving DecidableEq, Repr

/-- Corpus modules the candidate cannot cover yet. -/
def uncovered : List (Lean.Name × Family × Gap) := [
  (`Solidity.Examples.RedTeam.Source.AnonymousEvent, .source, .evalOnly),
  (`Solidity.Examples.RedTeam.Source.BaseArgOrder, .source, .evalOnly),
  (`Solidity.Examples.RedTeam.Source.ConstructorBalance, .source, .evalOnly),
  (`Solidity.Examples.RedTeam.Source.ConstructorSelfPayment, .source, .evalOnly),
  (`Solidity.Examples.RedTeam.Source.GetterIndexRevert, .source, .evalOnly),
  (`Solidity.Examples.RedTeam.Source.IndexedEventOrder, .source, .evalOnly),
  (`Solidity.Examples.RedTeam.Source.Run, .source, .helper),
  (`Solidity.Examples.RedTeam.Source.StructSignature, .source, .evalOnly),
  (`Solidity.Examples.RedTeam.StorageLayout.ReferenceChecks, .storageLayout, .evalOnly),
  (`Solidity.Examples.RedTeam.Syntax.LiteralFolding, .syntax, .evalOnly),
  (`Solidity.Examples.RedTeam.Syntax.NegNegPrinter, .syntax, .evalOnly),
  (`Solidity.Examples.RedTeam.Trust.AxiomInjectionLint, .trust, .metaOnly),
  (`Solidity.Examples.RedTeam.Trust.HeadlineAxioms, .trust, .metaOnly)]

/-- Covered modules whose finding also rests on evaluation-only or external evidence that the
candidate does not carry (the kernel conjunct is the part it does). -/
def partialEvidence : List (Lean.Name × Gap) := [
  (`Solidity.Examples.RedTeam.Backend.YulCommentCarriageReturn, .evalOnly),
  (`Solidity.Examples.RedTeam.Calculus.NotationAndPrecedence, .evalOnly),
  (`Solidity.Examples.RedTeam.Calculus.NotationHiddenBinder, .evalOnly),
  (`Solidity.Examples.RedTeam.Calculus.NotationInternalMsgValue, .evalOnly),
  (`Solidity.Examples.RedTeam.Calculus.NotationUpdateBox, .evalOnly),
  (`Solidity.Examples.RedTeam.Calculus.SpecOldBalance, .evalOnly),
  (`Solidity.Examples.RedTeam.Calculus.SpecOverload, .evalOnly),
  (`Solidity.Examples.RedTeam.Frontend.AttachedCallLegacy, .evalOnly),
  (`Solidity.Examples.RedTeam.Frontend.ConstantWrapViaIR, .evalOnly),
  (`Solidity.Examples.RedTeam.Frontend.ForcedBalanceInvariant, .external),
  (`Solidity.Examples.RedTeam.Frontend.IndexedEmitLegacy, .evalOnly),
  (`Solidity.Examples.RedTeam.Frontend.NamedArgsViaIR, .evalOnly),
  (`Solidity.Examples.RedTeam.Frontend.QuotedInvariant, .evalOnly),
  (`Solidity.Examples.RedTeam.Trust.ExternBoundary, .external),
  (`Solidity.Examples.RedTeam.Typing.AddressRange, .external),
  (`Solidity.Examples.RedTeam.Typing.BytesIntMix, .external),
  (`Solidity.Examples.RedTeam.Typing.ConstantWrite, .external),
  (`Solidity.Examples.RedTeam.Typing.EnumConversions, .external),
  (`Solidity.Examples.RedTeam.Typing.Mutability, .external),
  (`Solidity.Examples.RedTeam.Typing.NarrowRootWrite, .external)]

/-- The modules of the covered findings. -/
def catalogueModules : List Lean.Name := catalogue.map (·.module)

/-- The census: `catalogue` and `uncovered` partition the imported corpus modules, with no
repeats, and every `partialEvidence` module is catalogued. -/
elab "#red_team_census" : command => do
  let env ← getEnv
  let corpus := env.header.moduleNames.filter fun m =>
    (`Solidity.Examples.RedTeam).isPrefixOf m && m != `Solidity.Examples.RedTeam.Statement ||
      (`Solidity.Counterexamples).isPrefixOf m
  let covered := catalogueModules
  let listed := covered ++ (uncovered.map (·.1))
  for m in corpus do
    unless listed.contains m do throwError "corpus module not classified: {m}"
  for m in listed do
    unless corpus.contains m do throwError "classified module not in the corpus: {m}"
    unless (listed.filter (· == m)).length == 1 do throwError "classified twice: {m}"
  for (m, _) in partialEvidence do
    unless covered.contains m do throwError "partial evidence for an uncovered module: {m}"
  logInfo m!"{covered.length} covered, {uncovered.length} uncovered, {corpus.size} modules"

/-- info: 42 covered, 13 uncovered, 55 modules -/
#guard_msgs in #red_team_census

-- The standard-axiom audit: the candidate's proof depends on Lean's three logical axioms only.
open Lean Elab Command in
run_elab do
  let dependencies ← collectAxioms ``redTeamCorpusClosed
  unless dependencies.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
    throwError "unexpected logical dependencies: {dependencies}"

end Solidity.Examples.RedTeam.Statement
