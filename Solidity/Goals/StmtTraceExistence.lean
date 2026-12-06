import Solidity.Correctness.Elab.KnotStable.StmtTraceExistence
import Solidity.Tools.Goal

namespace Solidity.Goals
open Semantics ElabV2 ElabAgree

/-- The original H7210 statement-cut headline, with only the two production-trace
existence premises removed. The original V1 reached-decrease hypothesis
and full initial reader, state and memo are retained verbatim. -/
@[goal Solidity.ElabAgree.StmtTraceExistence.hoistElabStmtTraceExists_proof
    "w1t-stmt-trace-existence"]
def hoistElabStmtTraceExists : Prop :=
  ∀ (C : Contract) [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : Call → ElabScope → α) (level : α) (k : DecodeKnot C) (s : RawStmt)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo),
    (∀ site, DecodeReached k (fun K => knotF C K (.stmt s)) sc st memo site →
      WellFoundedRelation.rel (μ site.entry site.scope) level) →
    knotF C k (.stmt s) sc st memo = knotF C (cut μ level k) (.stmt s) sc st memo

end Solidity.Goals
