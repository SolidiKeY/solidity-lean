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
import Solidity.Examples.RedTeam.Hunt.YulWorld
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
import Solidity.Soundness.RedTeam.Census

namespace Solidity.Soundness.RedTeam

open Lean

inductive Family
  | trust | statements | storageLayout | syntax | evm | typing | source | backend | frontend
  | calculus | counterexample
  deriving DecidableEq, Repr

inductive Kind
  | provedButWrong
  | runDiverges
  | acceptsRejected
  | statementDefect
  | ruleInconsistent
  | checkerGap
  | boundary
  deriving DecidableEq, Repr

structure Finding where
  module : Lean.Name
  family : Family
  kind : Kind
  outcome : Prop

def Closed : List Finding → Prop
  | [] => True
  | f :: fs => f.outcome ∧ Closed fs

open Solidity.Examples.RedTeam in
def catalogue : List Finding := [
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
  ⟨`Solidity.Examples.RedTeam.Evm.Dup17, .evm, .runDiverges,
    type_of% @Evm.Dup17.pushWide_frag ∧ type_of% @Evm.Dup17.pushWide_dup17 ∧
    type_of% @Evm.Dup17.pushWide_runs⟩,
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
  ⟨`Solidity.Examples.RedTeam.Statements.BackendTotalZeroBound, .statements, .statementDefect,
    type_of% @Statements.BackendTotalZeroBound.array_unrepresented ∧
    type_of% @Statements.BackendTotalZeroBound.passes_yet_no_input⟩,
  ⟨`Solidity.Examples.RedTeam.Statements.GoalPinsUnsat, .statements, .statementDefect,
    type_of% @Statements.GoalPinsUnsat.goalPinsCorrect_false ∧
    type_of% @Statements.GoalPinsUnsat.folded_ignores_body⟩,
  ⟨`Solidity.Examples.RedTeam.Statements.InFragmentNames, .statements, .statementDefect,
    type_of% @Statements.InFragmentNames.accepted_of_no_entries ∧
    type_of% @Statements.InFragmentNames.inFragment_iff_names⟩,
  ⟨`Solidity.Examples.RedTeam.StorageLayout.BoolPacking, .storageLayout, .runDiverges,
    type_of% @StorageLayout.BoolPacking.second_bool_mismatch ∧
    type_of% @StorageLayout.BoolPacking.fixed_bool_mismatch ∧
    type_of% @StorageLayout.BoolPacking.tail_mismatch ∧
    type_of% @StorageLayout.BoolPacking.struct_bool_mismatch ∧
    type_of% @StorageLayout.BoolPacking.dynamic_bool_stride_mismatch ∧
    type_of% @StorageLayout.BoolPacking.shared_ancestor_offsets⟩,
  ⟨`Solidity.Examples.RedTeam.Trust.ExternBoundary, .trust, .checkerGap,
    type_of% @Trust.ExternBoundary.kernel_zero⟩,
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
    type_of% @Typing.NarrowRootWrite.wide_runs⟩,
  ⟨`Solidity.Examples.RedTeam.Hunt.YulWorld, .backend, .runDiverges,
    type_of% @Solidity.HuntYulWorld.callee_starts_with_empty_buffer⟩]

def RedTeamCorpusClosed : Prop := Closed catalogue

inductive Gap
  | evalOnly
  | metaOnly
  | external
  | helper
  deriving DecidableEq, Repr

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

def catalogueModules : List Lean.Name := catalogue.map (·.module)

elab "#red_team_census" : command => do
  let env ← getEnv
  let corpus := env.header.moduleNames.filter fun m =>
    (`Solidity.Examples.RedTeam).isPrefixOf m && m != `Solidity.Examples.RedTeam.Statement ||
      (`Solidity.Counterexamples).isPrefixOf m
  match checkCensus corpus catalogueModules (uncovered.map (·.1)) (partialEvidence.map (·.1)) with
  | .error (msg, m) => throwError "{msg}: {m}"
  | .ok (covered, uncov, total) =>
    logInfo m!"{covered} covered, {uncov} uncovered, {total} modules"

/-- info: 43 covered, 13 uncovered, 56 modules -/
#guard_msgs in #red_team_census

end Solidity.Soundness.RedTeam
