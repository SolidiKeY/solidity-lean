import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryDepthDispatch
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementRequestSites

/-!
# Transfer of slice-decode tuple prelude drops

`opened_drop` proves the opened-slice rank drop at every statement emitted by
either tuple form, given `RawOpenAgrees`. `declPrelude` and `assignPrelude`
use `OpenedSliceTransfer` to supply the two prelude inputs at an arbitrary
rank. The instantiation at the final rank belongs to `StatementFinalCalls`.
-/
namespace Solidity.ElabKnotLaws.RankClosed.TuplePreludeTransfer

open Semantics ElabV2 ElabAgree
open ElabAgree.HoistBuiltinDecreases (open_shape)
open EntryDepthDispatch (net)
open SliceRawOpenTransfer (RawOpenAgrees)
open StatementAnyRank (Carries Holds OpenedEdge prelude_of_opened)
open StatementRequestSites (SliceTuple)
open StatementSliceTuplesGeneralOrder (PreludeDecrease)

variable {s : RawStmt} {tuple : RawExpr → RawStmt} {view : RawExpr} {rest : List RawExpr}

private theorem sliceDecode_mem (form : SliceTuple s tuple view rest) :
    .call "#sliceDecode" (view :: rest) ∈ s.exprs := by
  cases form with
  | decl => exact List.Mem.head _
  | assign => exact List.mem_append.mpr (.inr (List.Mem.head _))

/-- Opening a descriptor emits no statements. The statements of a raw opening
drop at `net` under the production opener agreement. -/
theorem opened_drop (agrees : RawOpenAgrees) (form : SliceTuple s tuple view rest) :
    Holds (OpenedEdge s view) net := by
  intro i sc' parent sc edge
  cases edge with
  | mk run mem =>
    obtain ⟨_, opened⟩ := open_shape view _ _ _ _ _ _ run
    rcases ElabCallHeight.inlineSliceOpen_cases _ _ _ _ opened with ⟨_, empty⟩ | ⟨_, _, _, rfl⟩
    · rw [empty] at mem
      cases mem
    · exact EntryDepthDispatch.drops_statement (by decide) agrees (sliceDecode_mem form) opened mem

variable {α : Type} [WellFoundedRelation α] {p : Call → ElabScope → α}

/-- At the opening edges of the two slice-decode tuple forms, every drop of
`net` carries to the new rank at the same reader. -/
def OpenedSliceTransfer (p : Call → ElabScope → α) : Prop :=
  ∀ {s tuple view rest}, SliceTuple s tuple view rest → Carries (OpenedEdge s view) net p

variable [FreshNames] [DecidableRel (WellFoundedRelation.rel (α := α))] {C : Contract}

private theorem prelude (agrees : RawOpenAgrees) (transfer : OpenedSliceTransfer p)
    (form : SliceTuple s tuple view rest) (sc st memo) :
    PreludeDecrease C p s view sc st memo :=
  prelude_of_opened ((opened_drop agrees form).carry (transfer form)) sc st memo

/-- The `StatementClosed.Own.declPrelude` input. -/
theorem declPrelude (agrees : RawOpenAgrees) (transfer : OpenedSliceTransfer p) (vs view rest sc st memo) :
    PreludeDecrease C p (.tupleDecl vs (.call "#sliceDecode" (view :: rest))) view sc st memo :=
  prelude agrees transfer (.decl vs view rest) sc st memo

/-- The `StatementClosed.Own.assignPrelude` input. -/
theorem assignPrelude (agrees : RawOpenAgrees) (transfer : OpenedSliceTransfer p) (ls view rest sc st memo) :
    PreludeDecrease C p (.tupleAssign ls (.call "#sliceDecode" (view :: rest))) view sc st memo :=
  prelude agrees transfer (.assign ls view rest) sc st memo

#print axioms opened_drop
#print axioms declPrelude
#print axioms assignPrelude

end Solidity.ElabKnotLaws.RankClosed.TuplePreludeTransfer
