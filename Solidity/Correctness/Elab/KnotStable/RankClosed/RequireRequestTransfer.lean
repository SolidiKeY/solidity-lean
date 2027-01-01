import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryStatementErrors
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementAnyRank

/-! The custom-error requirement edges at the common rank.

`leading_holds` supplies the strict leading comparison for the hoist, branch,
literal, holder and read edges. `preceding_noRise` supplies a nonincrease in
any earlier entry-value component meeting the error charge conditions.
`bounds` accepts a transfer at those edges and supplies `StatementClosed.Own.requireErr`.
-/

namespace Solidity.ElabKnotLaws.RankClosed.RequireRequestTransfer
open Semantics ElabV2 ElabAgree DispatchReserve
open EntryStatementValue (Base Meets entryValue)
open EntryStatementCalls (Suits even)
open RaisedStatementErrors (RequireSite)
open StatementRequireErrorGeneralOrder (Bounds)
open StatementAnyRank (Carries Holds NoRise OwnEdge)

variable [FreshNames] {C : Contract} {R : RawExpr → RawExpr → Prop}
  {r : RawStmt → List RawExpr} {S : ElabScope → Scheme} {u k : ElabScope → String → Nat}

/-- The five plain edges of the custom-error requirement field. -/
def Edges (C : Contract) (R : RawExpr → RawExpr → Prop) : StatementAnyRank.Edges :=
  fun i sc' s sc =>
    OwnEdge C R .requireErrHoist i sc' s sc ∨
    OwnEdge C R .requireErrBranch i sc' s sc ∨
    OwnEdge C R .requireErrLiteral i sc' s sc ∨
    OwnEdge C R .requireErrHolder i sc' s sc ∨
    OwnEdge C R .requireErrRead i sc' s sc

private theorem toSite {i sc' s sc} (edge : Edges C R i sc' s sc) :
    ∃ c e args st, s = .requireErr c e args ∧ RequireSite C R c e args sc st i sc' := by
  rcases edge with edge | edge | edge | edge | edge
  · cases edge with
    | requireErrHoist lower prep mem req =>
      exact ⟨_, _, _, _, rfl, .hoist ⟨_, lower, prep⟩ mem req⟩
  · cases edge with
    | requireErrBranch lower prep mem =>
      exact ⟨_, _, _, _, rfl, .branch ⟨_, lower, prep⟩ mem⟩
  · cases edge with
    | requireErrLiteral lower prep lit =>
      exact ⟨_, _, _, _, rfl, .literal ⟨_, lower, prep⟩ lit⟩
  · cases edge with
    | requireErrHolder lower prep nonlit out =>
      exact ⟨_, _, _, _, rfl, .holder _ ⟨_, lower, prep⟩ nonlit out⟩
  · cases edge with
    | requireErrRead lower prep nonlit =>
      exact ⟨_, _, _, _, rfl, .read _ ⟨_, lower, prep⟩ nonlit⟩

/-- The measured child at each of the five sites has strictly smaller leading value. -/
theorem leading_holds (meets : ∀ sc, Meets R r S sc (u sc) (k sc)) :
    Holds (Edges C R) (entryValue r S) := by
  intro i sc' s sc edge
  obtain ⟨c, e, args, st, rfl, site⟩ := toSite edge
  have low : Bounds C R (entryValue r S) c e args sc st :=
    EntryStatementValue.requireErr_bounds (meets sc) fun _ _ h => h
  cases site with
  | hoist run mem req =>
    obtain ⟨_, lower, prep⟩ := run
    exact low.hoist lower prep mem req
  | branch run mem =>
    obtain ⟨_, lower, prep⟩ := run
    exact low.branch lower prep mem
  | literal run lit =>
    obtain ⟨_, lower, prep⟩ := run
    exact low.literal lower prep lit
  | holder x run nonlit out =>
    obtain ⟨_, lower, prep⟩ := run
    exact low.holder x lower prep nonlit out
  | read x run nonlit =>
    obtain ⟨_, lower, prep⟩ := run
    exact low.read x lower prep nonlit

/-- A preceding entry-value charge need only satisfy the nonincrease inequality
`entryValue r (even charge part) i sc' ≤ entryValue r (even charge part) (.stmt s) sc`
at each edge, using that edge's child scope. -/
theorem preceding_noRise {charge : ElabScope → String → Nat} {part : Part}
    (base : Base r) (suits : ∀ sc, Suits R charge part sc)
    (top : ∀ sc, charge {sc with top := false} = charge sc) :
    NoRise (Edges C R) (entryValue r (even charge part)) := by
  intro i sc' s sc edge
  obtain ⟨_, _, _, _, rfl, site⟩ := toSite edge
  exact EntryStatementErrors.requireErr_stays base (suits sc) (top sc) site

/-- The input of `StatementClosed.Own.requireErr` at any rank that carries the
leading decrease at these edges. For a natural component placed before an
already decreasing rank, `StatementAnyRank.carries_ahead_iff` gives the exact
additional comparison `D i sc' ≤ D (.stmt s) sc` at the same edge. -/
theorem bounds {α : Type} [WellFoundedRelation α] {p : Call → ElabScope → α}
    (meets : ∀ sc, Meets R r S sc (u sc) (k sc))
    (transfer : Carries (Edges C R) (entryValue r S) p) :
    ∀ c e args sc st, Bounds C R p c e args sc st := by
  have low := (leading_holds meets).carry transfer
  intro c e args sc st
  exact {
    hoist := fun lower prep mem req =>
      low _ _ _ _ (.inl (.requireErrHoist lower prep mem req))
    branch := fun lower prep mem =>
      low _ _ _ _ (.inr (.inl (.requireErrBranch lower prep mem)))
    literal := fun lower prep lit =>
      low _ _ _ _ (.inr (.inr (.inl (.requireErrLiteral lower prep lit))))
    holder := fun _ lower prep nonlit out =>
      low _ _ _ _ (.inr (.inr (.inr (.inl (.requireErrHolder lower prep nonlit out)))))
    read := fun _ lower prep nonlit =>
      low _ _ _ _ (.inr (.inr (.inr (.inr (.requireErrRead lower prep nonlit))))) }

/-- info: 'Solidity.ElabKnotLaws.RankClosed.RequireRequestTransfer.leading_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms leading_holds

/-- info: 'Solidity.ElabKnotLaws.RankClosed.RequireRequestTransfer.preceding_noRise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms preceding_noRise

/-- info: 'Solidity.ElabKnotLaws.RankClosed.RequireRequestTransfer.bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bounds

end Solidity.ElabKnotLaws.RankClosed.RequireRequestTransfer
