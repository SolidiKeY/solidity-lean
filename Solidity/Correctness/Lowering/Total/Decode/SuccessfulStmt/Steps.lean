import Solidity.Source.Infer

/-! One-step equations for Source statement inference. Recursive successes are
explicit hypotheses at the exact fuel and local context used by the procedure.
These facts do not assert producer completeness. -/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulStmt
open Source

variable {C : Ctx} {k : SCtx} {n : Nat} {L L₁ L₂ : List (String × STy)}

theorem inferN_simple {i : Syn .simple} {d : StmtD C (k := k) L (.simpleStmt i) L₁}
    (h : StmtD.inferSimple C L i = some ⟨L₁, d⟩) :
    StmtD.inferN (n + 1) C L (.simpleStmt i) = some ⟨L₁, d⟩ := h


theorem inferSimple_expr {e : Syn .expr} {τ : STy} {d : Typed (C.at L) e τ}
    (h : Typed.infer (C.at L) e = some ⟨τ, d⟩)
    (hu : (C.inModifier && e.isUnderscore) = false) :
    StmtD.inferSimple C (k := k) L (.exprStmt e) = some ⟨L, .expr d hu⟩ := by
  cases e <;> simp_all [StmtD.inferSimple, Syn.isUnderscore]
  split <;> try simp_all
  split <;> simp_all
  subst_vars
  change (C.inModifier && true) = false at hu
  have hm : C.inModifier = true := by assumption
  rw [hm] at hu
  cases hu






















theorem inferItems_stmt {s : Syn (.stmt k)} {rest : Syn (.list (.item k))}
    {ds : StmtD C L s L₁} {dr : ItemsD C L₁ rest L₂}
    (hs : StmtD.inferN n C L s = some ⟨L₁, ds⟩)
    (hr : ItemsD.inferN n C L₁ rest = some ⟨L₂, dr⟩) :
    ItemsD.inferN (n + 1) C L (.cons (.stmtItem s) rest) = some ⟨L₂, .stmt ds dr⟩ := by
  simp [ItemsD.inferN, hs, hr]


end Solidity.Correctness.Lowering.Total.Decode.SuccessfulStmt
