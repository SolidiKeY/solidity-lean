import Solidity.Syntax.Elab.KnotV2
import Solidity.Correctness.Elab.Total
import Solidity.Correctness.Elab.StmtCongruence

/-! Consumer checks for the exact measured record. The list equations require no
stability; the complete arm equations use exactly the stability hypothesis. -/
namespace Solidity.Examples.ElabTotal.KnotLaws.Fix
open Semantics

section Equations
variable [FreshNames] {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]
variable (μ : ElabV2.Call → ElabScope → α) (C : Contract)

/-- An empty Solidity block leaves no elaborated statements. -/
example : (elabRecV2 μ C ()).elabStmtsP [] = pure [] :=
  ElabKnotLaws.stmts_nil μ C

/-- A nonempty Solidity block threads the head's state into its tail. -/
example (s : RawStmt) (ss : List RawStmt) :
    (elabRecV2 μ C ()).elabStmtsP (s :: ss) = (do
      let P ← (elabRecV2 μ C ()).elabStmtP s
      let Q ← (elabRecV2 μ C ()).elabStmtsP ss
      pure (P ++ Q)) := ElabKnotLaws.stmts_cons μ C s ss

/-- Two source statements retain their order and concatenate their programs. -/
example (s t : RawStmt) :
    (elabRecV2 μ C ()).elabStmtsP [s, t] = (do
      let P ← (elabRecV2 μ C ()).elabStmtP s
      let Q ← (elabRecV2 μ C ()).elabStmtP t
      pure (P ++ Q)) := by
  simp only [ElabKnotLaws.stmts_cons, ElabKnotLaws.stmts_nil,
    pure_bind, bind_assoc, List.append_nil]

/-- A downstream consumer obtains every arm equation from one stability proof. -/
example (h : ElabV2.Stable μ (knotF C) (knotWith μ C)) :
    Goals.ElabKernelFix C (elabRecV2 μ C ()) := ElabKnotLaws.fix μ C h

/-- The exported conjunction gives the single-statement preprocessing arm. -/
example (h : ElabV2.Stable μ (knotF C) (knotWith μ C)) (s : RawStmt) :
    (elabRecV2 μ C ()).elabStmtP s = elabStmtPWith C (elabRecV2 μ C ()) s :=
  congrFun (ElabKnotLaws.fix μ C h).2.2.1 s
end Equations

private def C : Contract := { vars := [] }

-- Concrete evaluation is supplementary to the universal equation proofs.
#guard match (elabStmtsPV2 (ElabV2.rank C) C []).runFrom' { funs := [] } ([], 0) with
  | .ok p => p.isEmpty
  | .error _ => false

#guard match (elabStmtsPV2 (ElabV2.rank C) C [.eval [], .eval []]).runFrom' { funs := [] } ([], 0) with
  | .ok p => p.isEmpty
  | .error _ => false

end Solidity.Examples.ElabTotal.KnotLaws.Fix
