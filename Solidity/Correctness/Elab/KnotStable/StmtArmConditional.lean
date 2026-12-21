import Solidity.Correctness.Elab.KnotStable.StmtTraceExistence
import Solidity.Syntax.Elab.MeasureV3.Foundation

/-! Rank-independent part of the Stmt arm of `ElabV2.Stable`, for the weighted
rank over an arbitrary well-founded potential `p`.

`stmtArm` is the `stmtArm` premise of `Solidity.ElabKnotLaws.stableOfArms` at
`μ := ElabV3.weightedRank C p`. Its only assumption is `StmtSelectedDecreases C p`:
at every statement entry, complete reader, state and memo, one `DecodeTraceV2`
certificate of the actual computation `fun K => knotF C K (.stmt s)` at the
measured knot is selected, and `weightedRank C p` strictly decreases from the
entry to each site of that certificate, at the site's own reader. Nothing is
asked at a callback outside the certificate, and neither the cut equality,
stability nor any output is assumed.

Discharging it (`w1t-knot-stable`, `w1t-stmt-trace-existence-rest`, at `rankV3`):
give, per entry, a production-following certificate together with the decrease
of its sites, i.e. a term of `StmtSelectedDecreasesAt`. `SelectedDecreasesAt.ofExport`
accepts instead the decrease at the sites of the witness chosen from the landed
export `knotF_stmt_selected_trace_cut_v2` (`exportSites`). That witness is known
only through the export's statement, and a certificate may record a callback whose
refusal is caught (Examples/ElabTotal/StmtArmConditional.lean (deleted; no longer checked), `caught_site`),
so the predicate lets the discharger supply the certificate; the export route
is one way to do so, not a requirement. -/
namespace Solidity.ElabAgree.StmtArmConditional
open Semantics ElabV2 StmtTraceExistence

variable (C : Contract) [FreshNames]
variable {α : Type} [WellFoundedRelation α]

/-- One certificate of the actual statement computation at `k` whose sites all
lie strictly below the statement's own entry. -/
def SelectedDecreasesAt (μ : Call → ElabScope → α) (k : DecodeKnot C) (s : RawStmt)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) : Prop :=
  ∃ sites, DecodeTraceV2 C k (fun K => knotF C K (.stmt s)) sc st memo sites ∧
    ∀ site ∈ sites, WellFoundedRelation.rel (μ site.entry site.scope) (μ (.stmt s) sc)

/-- The sites of the witness the landed export selects before any rank. -/
noncomputable def exportSites (k : DecodeKnot C) (s : RawStmt)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) : List DecodeSite :=
  Classical.choose (knotF_stmt_selected_trace_cut_v2 C k s sc st memo)

/-- The export's witness is a certificate of the actual computation. -/
theorem exportSites_trace (k : DecodeKnot C) (s : RawStmt)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    DecodeTraceV2 C k (fun K => knotF C K (.stmt s)) sc st memo (exportSites C k s sc st memo) :=
  (Classical.choose_spec (knotF_stmt_selected_trace_cut_v2 C k s sc st memo)).1

/-- Decrease at exactly the export's selected sites selects that same witness. -/
theorem SelectedDecreasesAt.ofExport (μ : Call → ElabScope → α) (k : DecodeKnot C)
    (s : RawStmt) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (decreases : ∀ site ∈ exportSites C k s sc st memo,
      WellFoundedRelation.rel (μ site.entry site.scope) (μ (.stmt s) sc)) :
    SelectedDecreasesAt C μ k s sc st memo :=
  ⟨_, exportSites_trace C k s sc st memo, decreases⟩

variable [DecidableRel (WellFoundedRelation.rel (α := α))]

/-- The export's own cut equality, specialized to the statement's entry level. -/
theorem export_cut (μ : Call → ElabScope → α) (k : DecodeKnot C)
    (s : RawStmt) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (decreases : ∀ site ∈ exportSites C k s sc st memo,
      WellFoundedRelation.rel (μ site.entry site.scope) (μ (.stmt s) sc)) :
    knotF C k (.stmt s) sc st memo =
      knotF C (cut μ (μ (.stmt s) sc) k) (.stmt s) sc st memo :=
  (Classical.choose_spec (knotF_stmt_selected_trace_cut_v2 C k s sc st memo)).2
    μ (μ (.stmt s) sc) decreases

/-- Whole-entry cut equality from the selected certificate, for any knot and rank:
the complete result, context, counter and memo, or the same refusal. -/
theorem selected_cut (μ : Call → ElabScope → α) (k : DecodeKnot C)
    (s : RawStmt) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (selected : SelectedDecreasesAt C μ k s sc st memo) :
    knotF C k (.stmt s) sc st memo =
      knotF C (cut μ (μ (.stmt s) sc) k) (.stmt s) sc st memo := by
  obtain ⟨_, traced, decreases⟩ := selected
  exact traced.cut_run μ (μ (.stmt s) sc) decreases

/-- The selected-site decrease of the weighted rank at one statement entry of the
measured knot, from one complete reader, state and memo. -/
def StmtSelectedDecreasesAt (p : Call → ElabScope → α) (s : RawStmt)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) : Prop :=
  SelectedDecreasesAt C (ElabV3.weightedRank C p)
    (knotWith (ElabV3.weightedRank C p) C) s sc st memo

/-- **The one assumption of the Stmt arm**: at every statement entry the weighted
rank strictly decreases at the sites of one selected certificate, at their recorded readers. -/
def StmtSelectedDecreases (p : Call → ElabScope → α) : Prop :=
  ∀ s sc st memo, StmtSelectedDecreasesAt C p s sc st memo

/-- The Stmt arm at one complete initial state. -/
theorem stmtArm_at (p : Call → ElabScope → α) (s : RawStmt)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (selected : StmtSelectedDecreasesAt C p s sc st memo) :
    knotF C (cut (ElabV3.weightedRank C p) (ElabV3.weightedRank C p (.stmt s) sc)
        (knotWith (ElabV3.weightedRank C p) C)) (.stmt s) sc st memo =
      knotF C (knotWith (ElabV3.weightedRank C p) C) (.stmt s) sc st memo :=
  (selected_cut C _ _ s sc st memo selected).symm

/-- **The `stmtArm` premise of `ElabKnotLaws.stableOfArms`** at the weighted rank
of an arbitrary potential, from the selected-site decreases alone. -/
theorem stmtArm (p : Call → ElabScope → α) (selected : StmtSelectedDecreases C p)
    (s : RawStmt) (sc : ElabScope) :
    (knotF C (cut (ElabV3.weightedRank C p) (ElabV3.weightedRank C p (.stmt s) sc)
        (knotWith (ElabV3.weightedRank C p) C)) (.stmt s)).run sc =
      (knotF C (knotWith (ElabV3.weightedRank C p) C) (.stmt s)).run sc := by
  funext st memo
  exact stmtArm_at C p s sc st memo (selected s sc st memo)

#print axioms stmtArm

end Solidity.ElabAgree.StmtArmConditional
