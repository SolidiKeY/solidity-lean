import Solidity.Syntax.Elab.KnotV2
import Solidity.Correctness.Elab.Total
import Solidity.Correctness.Elab.StmtCongruence

/-! Defining equations of the measured elaborator, conditional only on stability. -/
namespace Solidity.ElabKnotLaws
open Semantics ElabAgree
variable [FreshNames] {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]
attribute [local irreducible] hoistWith elabStmt1With hoistStmtWith
  abiEncodeWith elabTupleWith elabStmtPWith

variable (μ : ElabV2.Call → ElabScope → α) (C : Contract)

/-- The measured block preserves the empty-list equation. -/
theorem stmts_nil : (elabRecV2 μ C ()).elabStmtsP [] = pure [] := rfl

/-- The measured block sequences the head before its tail, including failures. -/
theorem stmts_cons (s : RawStmt) (ss : List RawStmt) :
    (elabRecV2 μ C ()).elabStmtsP (s :: ss) = (do
      let P ← (elabRecV2 μ C ()).elabStmtP s
      let Q ← (elabRecV2 μ C ()).elabStmtsP ss
      pure (P ++ Q)) := rfl

/-- Stability gives the unchanged closed statement arm. -/
theorem stmt_closed
    (h : ElabV2.Stable μ (knotF C) (knotWith μ C)) :
    (elabRecV2 μ C ()).elabStmtP = elabStmtPClosedWith C (elabRecV2 μ C ()) := by
  funext s
  exact congrArg (fun k => k (.stmt s)) (ElabV2.fix_fixed h)

/-- The closed statement arm gives the record's original preprocessing equation. -/
theorem stmt_fixed
    (h : ElabV2.Stable μ (knotF C) (knotWith μ C)) :
    (elabRecV2 μ C ()).elabStmtP = elabStmtPWith C (elabRecV2 μ C ()) := by
  let rc := elabRecV2 μ C ()
  have hp := stmt_closed μ C h
  calc
    rc.elabStmtP = elabStmtPClosedWith C rc := hp
    _ = elabStmtPWith C {rc with elabStmtP := elabStmtPClosedWith C rc} :=
      elabStmtPClosedWith_eq C rc
    _ = elabStmtPWith C rc := by rw [← hp]

private theorem record_update (H : RawExpr → ElabM (SProg C × RawExpr)) :
    let rc := elabRecWithProducers C
      (elabRecWithCallbacks C H (elabStmtPV2 μ C) (@elabCallRetV2 _ _ _ _ μ C))
      (panicProducerWithCallbacks C (elabStmtPV2 μ C) (@elabCallRetV2 _ _ _ _ μ C))
    {rc with
      hoist := H, elabStmtsP := elabStmtsPWith C (elabStmtPV2 μ C),
      hoistArgs := hoistArgsWith C H, hoistBinop := hoistBinopWith C H} = rc := by
  let rc := elabRecWithProducers C
    (elabRecWithCallbacks C H (elabStmtPV2 μ C) (@elabCallRetV2 _ _ _ _ μ C))
    (panicProducerWithCallbacks C (elabStmtPV2 μ C) (@elabCallRetV2 _ _ _ _ μ C))
  have hh : rc.hoist = H := rfl
  have hs : rc.elabStmtsP = elabStmtsPWith C (elabStmtPV2 μ C) := rfl
  have ha : rc.hoistArgs = hoistArgsWith C H := rfl
  have hb : rc.hoistBinop = hoistBinopWith C H := rfl
  change {rc with
    hoist := H, elabStmtsP := elabStmtsPWith C (elabStmtPV2 μ C),
    hoistArgs := hoistArgsWith C H, hoistBinop := hoistBinopWith C H} = rc
  rw [← ha, ← hb, ← hh, ← hs]

/-- The structural closure satisfies the original hoist arm once calls are fixed. -/
theorem hoist_fixed
    (h : ElabV2.Stable μ (knotF C) (knotWith μ C)) :
    (elabRecV2 μ C ()).hoist = hoistWith C (elabRecV2 μ C ()) := by
  have hk := ElabV2.fix_fixed h
  funext e
  rw [show (elabRecV2 μ C ()).hoist e = hoistV2 μ C e from rfl]
  unfold hoistV2 hoistWithCallbacks
  rw [ElabHoist.namedStructural_eq, record_update]
  cases e <;> try rfl
  case call f args =>
    exact congrArg (fun k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C) =>
      k (.hoist (.call f args))) hk

/-- The assembled single-statement callback satisfies its closed arm equation. -/
theorem stmt1_fixed :
    (elabRecV2 μ C ()).elabStmt1 = elabStmt1With C (elabRecV2 μ C ()) := by
  dsimp only [elabRecV2, elabRecWithCallbacks, elabRecWithProducers]
  conv => lhs; rw [elabStmt1ClosedWith_eq]

/-- The assembled capture callback satisfies its original arm equation. -/
theorem hoistStmt_fixed :
    (elabRecV2 μ C ()).hoistStmt = hoistStmtWith C (elabRecV2 μ C ()) := by
  dsimp only [elabRecV2, elabRecWithCallbacks, elabRecWithProducers]
  funext s sc st m
  apply hoistStmtWith_agree C _ _ sc s <;> intros <;> exact agree_refl _ _

/-- All six defining equations for the exact measured record, at every permitted
measure and contract. Stability is the only additional premise. -/
theorem fix
    (h : ElabV2.Stable μ (knotF C) (knotWith μ C)) :
    Goals.ElabKernelFix C (elabRecV2 μ C ()) :=
  ⟨stmts_nil μ C, stmts_cons μ C, stmt_fixed μ C h,
    stmt1_fixed μ C, hoistStmt_fixed μ C, hoist_fixed μ C h⟩

end Solidity.ElabKnotLaws
