import Solidity.Examples.ElabTotal.StmtTraceExistence
import Solidity.Syntax.Elab.MeasureV3.Foundation

/-!
# The three-site cut certificate under an arbitrary weighted rank

Toward `Solidity.Goals.hoistElabStmtTraceExists` (step `w1t-stmt-trace-weighted-cut`).
The certificate is the existing `CrossPart.preparation_then_final_trace` of
`if (condition()) { revert; } else { break; }`, with its selected sites `selectedSites`,
is referenced by its private names (the `witness%` macro over `mkPrivateNameCore`)
and not restated. The rank is `μ := ElabV3.weightedRank contract p` for an arbitrary
well-founded potential `p`. The level is `μ (.stmt root) scope`. `ElabV2.fix_eq` cuts the
measured knot `knotWith μ contract` at this level on entry (`weighted_knotWith_entry`).
The certified run is `knotF` over the test callbacks `probe false`, not over
`knotWith μ`; this file proves no result for the measured knot itself.

The only assumption on `p` is `SitesDescend p` (`h_sites`): at those selected
`(call, reached scope)` pairs whose `callRank` component equals the entry's, `p`
strictly decreases. Only the preparation site qualifies (`branch_sites_drop`). The two branch sites
run at `top := false`, so their `callRank` decrease comes from
`ElabScope.callRank_top`, never from `h_sites`.

Step `w1t-stmt-trace-existence-rest` discharges `h_sites` with the concrete
`rankV3` once it lands (or proves a named refutation) and does not edit this file.
No rank, measure or `MeasureV3` definition is made or changed here.
-/

namespace Solidity.Examples.ElabTotal.StmtTraceExistence.WeightedCut
open Semantics ElabV2 ElabAgree ElabAgree.StmtTraceExistence
-- Reference the certificate's private witness, as in ExternalReturnAdmissionV2; no copy.
local macro "witness% " n:ident : term => return Lean.mkIdent (Lean.mkPrivateNameCore
  `Solidity.Examples.ElabTotal.StmtTraceExistence
  (`Solidity.Examples.ElabTotal.StmtTraceExistence ++ n.getId.eraseMacroScopes))
local notation "cutContract" => witness% contract
local notation "cutScope" => witness% scope
local notation "cutBool" => witness% boolState
local notation "cutProbe" => witness% CrossPart.probe
local notation "cutRoot" => witness% CrossPart.root
local notation "cutSeed" => witness% CrossPart.seed
local notation "cutReturned" => witness% CrossPart.returnedMemo
local notation "cutSites" => witness% CrossPart.selectedSites
local notation "cutRootEntry" => witness% CrossPart.root_entry

/-- `h_sites`: at the selected sites whose `callRank` component is the entry's,
the potential strictly decreases. Nothing is assumed at the other sites. -/
def SitesDescend {α : Type} [WellFoundedRelation α] (p : Call → ElabScope → α) : Prop :=
  ∀ site ∈ cutSites,
    (ElabV3.weightedRank cutContract p site.entry site.scope).1 =
      (ElabV3.weightedRank cutContract p (.stmt cutRoot) cutScope).1 →
    WellFoundedRelation.rel (p site.entry site.scope) (p (.stmt cutRoot) cutScope)

/-- Both branch sites run at a strictly lower `callRank`, whatever `p` is, so
`h_sites` assumes nothing there. -/
theorem branch_sites_drop {α : Type} (p : Call → ElabScope → α) :
    ∀ site ∈ cutSites, site.entry ≠ .hoist (.call "condition" []) →
      (ElabV3.weightedRank cutContract p site.entry site.scope).1 ≠
        (ElabV3.weightedRank cutContract p (.stmt cutRoot) cutScope).1 := by
  intro site hs hne
  rcases hs with _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩
  · exact absurd rfl hne
  all_goals exact (by decide : ({ cutScope with top := false } : ElabScope).callRank cutContract ≠
    (cutScope).callRank cutContract)

/-- Each of the three selected sites is strictly below the entry's weighted rank:
preparation by `h_sites`, both branches by the scope's `callRank`. -/
theorem selected_sites_descend {α : Type} [WellFoundedRelation α]
    (p : Call → ElabScope → α) (h_sites : SitesDescend p) :
    ∀ site ∈ cutSites,
      WellFoundedRelation.rel (ElabV3.weightedRank cutContract p site.entry site.scope)
        (ElabV3.weightedRank cutContract p (.stmt cutRoot) cutScope) := by
  intro site hs
  rcases hs with _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩
  · exact Prod.Lex.right _ (h_sites _ (.head _) rfl)
  · exact Prod.Lex.left _ _ (ElabScope.callRank_top cutContract cutScope _ rfl rfl)
  · exact Prod.Lex.left _ _ (ElabScope.callRank_top cutContract cutScope _ rfl rfl)

/-- The existing certified cut equality at `μ := weightedRank contract p` and the
entry's own level, from `h_sites` alone. -/
theorem weighted_cut {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (p : Call → ElabScope → α) (h_sites : SitesDescend p) :
    knotF cutContract (cutProbe false) (.stmt cutRoot) cutScope (cutBool, 3) cutSeed =
      knotF cutContract (cut (ElabV3.weightedRank cutContract p)
        (ElabV3.weightedRank cutContract p (.stmt cutRoot) cutScope) (cutProbe false))
        (.stmt cutRoot) cutScope (cutBool, 3) cutSeed := by
  have h := selected_sites_descend p h_sites
  exact CrossPart.preparation_then_final_cut _ _
    (h _ (.head _)) (h _ (.tail _ (.head _))) (h _ (.tail _ (.tail _ (.head _))))

/-- `knotF` over the certified callbacks, cut at the level `knotWith` uses for this
entry, returns the complete intrinsic result of the certified run. -/
theorem weighted_cut_result {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (p : Call → ElabScope → α) (h_sites : SitesDescend p) :
    knotF cutContract (cut (ElabV3.weightedRank cutContract p)
        (ElabV3.weightedRank cutContract p (.stmt cutRoot) cutScope) (cutProbe false))
        (.stmt cutRoot) cutScope (cutBool, 3) cutSeed =
      .ok (([.of (cutBool).toNCtx (.ite (.simple (.local .here)) .nil .nil)],
        (cutBool, 24)), cutReturned) :=
  (weighted_cut p h_sites).symm.trans CrossPart.preparation_then_final

/-- The level above is the one `knotWith` cuts at when it enters this statement.
This fixes the level only; it does not relate `knotWith μ` to the certified callbacks. -/
theorem weighted_knotWith_entry {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))] (p : Call → ElabScope → α) :
    (knotWith (ElabV3.weightedRank cutContract p) cutContract (.stmt cutRoot)).run cutScope =
      (knotF cutContract (cut (ElabV3.weightedRank cutContract p)
        (ElabV3.weightedRank cutContract p (.stmt cutRoot) cutScope)
        (knotWith (ElabV3.weightedRank cutContract p) cutContract)) (.stmt cutRoot)).run cutScope :=
  fix_eq _ _ _ _

/-! ## Controls -/

/-- A potential charging statements above everything else. -/
private def stmtFirst : Call → ElabScope → Nat
  | .stmt _, _ => 1
  | _, _ => 0

/-- `stmtFirst` satisfies `h_sites`: the preparation call is below the statement. -/
theorem stmtFirst_sites : SitesDescend stmtFirst := by
  intro site hs same
  rcases hs with _ | ⟨_, _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩⟩
  · decide
  all_goals exact absurd same (by decide)

/-- At `stmtFirst`, the cut run is the complete certified result. -/
theorem stmtFirst_result :
    knotF cutContract (cut (ElabV3.weightedRank cutContract stmtFirst)
        (ElabV3.weightedRank cutContract stmtFirst (.stmt cutRoot) cutScope) (cutProbe false))
        (.stmt cutRoot) cutScope (cutBool, 3) cutSeed =
      .ok (([.of (cutBool).toNCtx (.ite (.simple (.local .here)) .nil .nil)],
        (cutBool, 24)), cutReturned) :=
  weighted_cut_result stmtFirst stmtFirst_sites

/-- A flat potential fails `h_sites` at the preparation site. -/
theorem flat_sites_fail : ¬ SitesDescend (fun (_ : Call) (_ : ElabScope) => (0 : Nat)) := by
  intro h
  exact Nat.lt_irrefl 0 (h _ (.head _) rfl)

/-- Without `h_sites`, the cut refuses the preparation callback: the hypothesis
is what the certified result needs. -/
theorem flat_cut_refuses :
    knotF cutContract (cut (ElabV3.weightedRank cutContract (fun _ _ => (0 : Nat)))
        (ElabV3.weightedRank cutContract (fun _ _ => (0 : Nat)) (.stmt cutRoot) cutScope)
        (cutProbe false))
        (.stmt cutRoot) cutScope (cutBool, 3) cutSeed = .error "" := by
  rw [cutRootEntry]
  rfl

#print axioms branch_sites_drop
#print axioms selected_sites_descend
#print axioms stmtFirst_sites
#print axioms weighted_cut
#print axioms weighted_cut_result
#print axioms weighted_knotWith_entry
#print axioms stmtFirst_result
#print axioms flat_sites_fail
#print axioms flat_cut_refuses

end Solidity.Examples.ElabTotal.StmtTraceExistence.WeightedCut
