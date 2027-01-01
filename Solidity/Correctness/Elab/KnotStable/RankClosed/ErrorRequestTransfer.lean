import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryStatementErrors
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementAnyRank

/-!
A strict leading drop transfers the reached custom-error revert requests to the rank of the
knot that reaches them. The argument comparison and the two run-dependent inputs supply
the revert part of the arbitrary-rank statement assembly.
-/
namespace Solidity.ElabKnotLaws.RankClosed.ErrorRequestTransfer
open Semantics ElabV2 ElabAgree StmtDecreases
open HoistBuiltinDecreases (OutputsWithin)
open RaisedStatementErrors (RevertSite)
open EntryStatementCalls (Suits even)
open EntryStatementValue (Base entryValue)
open StatementAnyRank (Holds OwnEdge Runs)
open StatementClosed (Lower)
open StatementRevertErrorGeneralOrder (RevertErrorBounds)

variable [FreshNames] {C : Contract} {R : RawExpr → RawExpr → Prop}
  {α : Type} [WellFoundedRelation α] [DecidableRel (WellFoundedRelation.rel (α := α))]
  {p : Call → ElabScope → α} {r : RawStmt → List RawExpr} {c : ElabScope → String → Nat}

private abbrev measured (C : Contract) (p : Call → ElabScope → α) :=
  knotWith (ElabV3.weightedRank C p) C

/-- At each reached revert request, a drop of the leading value is a drop of `p`. -/
def Transfer (C : Contract) (R : RawExpr → RawExpr → Prop) (d : Call → ElabScope → Nat)
    (p : Call → ElabScope → α) : Prop :=
  ∀ f args sc i sc', RevertSite C R (measured C p) f args sc i sc' →
    d i sc' < d (.stmt (.revertErr f args)) sc → Lower p i sc' (.revertErr f args) sc

/-- The leading scheme drops with a positive charge for `#callValue` and assigns source loops zero weight. -/
theorem leading_drop {k : DecodeKnot C} {f args sc i sc'} (base : Base r)
    (suits : Suits R c .leading sc) (out : OutputsWithin R k) (paid : 0 < c sc callValueName)
    (site : RevertSite C R k f args sc i sc') :
    sc' = sc ∧ entryValue r (even c .leading) i sc' <
      entryValue r (even c .leading) (.stmt (.revertErr f args)) sc := by
  obtain ⟨same, low⟩ := EntryStatementErrors.revertErr_stays base suits out site
  subst sc'
  simp only [show (even c .leading sc).unit = 0 from rfl, Nat.zero_mul, Nat.add_zero] at low
  exact ⟨rfl, by omega⟩

/-- The revert input of `StatementClosed.Own`, using the actual knot measured by `p`. -/
theorem bounds (base : Base r) (suits : ∀ sc, Suits R c .leading sc)
    (out : OutputsWithin R (measured C p)) (paid : ∀ sc, 0 < c sc callValueName)
    (transfer : Transfer C R (entryValue r (even c .leading)) p) : RevertErrorBounds C R p := by
  have lower {f args sc i sc'} (site : RevertSite C R (measured C p) f args sc i sc') :
      sc' = sc ∧ Lower p i sc' (.revertErr f args) sc :=
    have ⟨same, drop⟩ := leading_drop base (suits sc) out (paid sc) site
    ⟨same, transfer f args sc i sc' site drop⟩
  have statement {f args sc s sc'} (site : RevertSite C R (measured C p) f args sc (.stmt s) sc') :
      WellFoundedRelation.rel (ElabV3.weightedRank C p (.stmt s) sc')
        (ElabV3.weightedRank C p (.stmt (.revertErr f args)) sc) := by
    obtain ⟨rfl, low⟩ := lower site
    exact .right _ low
  exact {
    argument := fun _ _ _ _ _ prep _ member _ request => (lower (.argument prep member request)).2
    encode := fun _ _ _ _ _ prep _ _ _ _ _ ready _ _ _ _ _ reached =>
      statement (.encode prep ready reached)
    memory := fun _ _ _ _ _ prep _ _ _ _ _ ready _ _ _ _ encoded shape _ _ _ _ _ reached =>
      statement (.memory prep ready encoded shape reached) }

/-- The argument input of the arbitrary-rank statement assembly. -/
theorem argument (h : RevertErrorBounds C R p) : Holds (OwnEdge C R .revertErrArgument) p := by
  intro i sc' s sc edge
  cases edge with
  | revertErrArgument prep member request => exact h.argument _ _ _ _ _ prep _ member _ request

/-- The encoding input of `StatementAnyRank.Runs`. -/
abbrev encode (h : RevertErrorBounds C R p) := h.encode

/-- The memory input of `StatementAnyRank.Runs`. -/
abbrev memory (h : RevertErrorBounds C R p) := h.memory

example (runs : Runs C R p) (h : RevertErrorBounds C R p) : Runs C R p :=
  { runs with encode := encode h, memory := memory h }

/-- info: 'Solidity.ElabKnotLaws.RankClosed.ErrorRequestTransfer.bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bounds

end Solidity.ElabKnotLaws.RankClosed.ErrorRequestTransfer
