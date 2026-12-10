import Solidity.Correctness.Elab.KnotStable.StmtTraceExistence.Final

namespace Solidity.ElabAgree.StmtTraceExistence

open Semantics ElabV2

/-- Cut agreement from a single trace of the actual statement computation.
The strict decrease is proved for the sites of that same trace. -/
theorem knotF_stmt_cut_intermediate_v2 (C : Contract) [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : Call → ElabScope → α) (level : α) (k : DecodeKnot C) (s : RawStmt)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (selected : ∃ sites, DecodeTraceV2 C k (fun K => knotF C K (.stmt s)) sc st memo sites ∧
      ∀ site ∈ sites, WellFoundedRelation.rel (μ site.entry site.scope) level) :
    knotF C k (.stmt s) sc st memo = knotF C (cut μ level k) (.stmt s) sc st memo := by
  obtain ⟨_, trace, decreases⟩ := selected
  exact trace.cut_run μ level decreases

#print axioms knotF_stmt_cut_intermediate_v2

end Solidity.ElabAgree.StmtTraceExistence
