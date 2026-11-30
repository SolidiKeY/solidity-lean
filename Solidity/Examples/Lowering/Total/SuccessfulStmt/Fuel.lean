import Solidity.Correctness.Lowering.Total.Decode.SuccessfulStmt.Fuel

/-! Checks for exact-result fuel transport, insufficient fuel, and local-context threading. -/
namespace Solidity.Examples.Lowering.Total.SuccessfulStmt.Fuel
open Source Correctness.Lowering.Total.Decode.SuccessfulStmt
private def C : Ctx := { env := (Syn.unit .nil).env, scope := none, locals := [] }
private def init : Syn .simple := .declVar
  (.varDecl (.elem (.int false 256 (by decide))) none "x") (.some (.lit (.num (.dec 1 0 0))))
private def update : Syn .simple := .exprStmt (.unarySuffix .inc (.ident "x"))
private def body : Syn (.list (.item ⟨false, false⟩)) :=
  .cons (.stmtItem (.simpleStmt init)) (.cons (.stmtItem (.simpleStmt update)) .nil)
private def loop : Syn (.stmt ⟨false, false⟩) :=
  .forStmt (.some init) (.some (.order .lt (.ident "x") (.lit (.num (.dec 3 0 0)))))
    (.some (.unarySuffix .inc (.ident "x"))) (.simpleStmt update)
-- Fuel failure, sequencing context, and initializer visibility/discarding.
#guard !(ItemsD.inferN 0 C [] body).isSome
#guard !(ItemsD.inferN 2 C [] body).isSome
#guard ((ItemsD.inferN 3 C [] body).map (fun r => r.1.map Prod.fst)) == some ["x"]
#guard !(StmtD.inferN 1 C [] loop).isSome
#guard ((StmtD.inferN 2 C [] loop).map (fun r => r.1.map Prod.fst)) == some []
#guard !(StmtD.inferN 2 C [] (.simpleStmt update : Syn (.stmt ⟨false, false⟩))).isSome
private def nested : Syn (.stmt ⟨false, false⟩) := .blockStmt (.block
  (.cons (.uncheckedItem (.block (.cons (.stmtItem (.blockStmt (.block .nil))) .nil))) .nil))
#guard !(StmtD.inferN 4 C [] nested).isSome
#guard (StmtD.inferN 5 C [] nested).isSome
-- These interfaces preserve the exact dependent value, not just its context projection.
#guard loop.nodes.length + 1 < 100
#guard (StmtD.inferN 100 C [] loop).isSome
example {r : StmtInferred C [] loop} (h : StmtD.inferN 100 C [] loop = some r) :
    StmtD.infer C [] loop = some r := stmt_infer_of_inferN h
example {r : StmtInferred C [] loop} (h : StmtD.inferN 100 C [] loop = some r) :
    StmtD.inferN 101 C [] loop = some r ∧
    StmtD.inferN (Syn.blockStmt (.block (.cons (.stmtItem loop) .nil))).nodes.length C [] loop = some r :=
  ⟨stmt_inferN_mono (by decide) h, stmt_infer_childFuel _ (by decide) (stmt_infer_of_inferN h)⟩
example {r : (L' : List (String × STy)) × ItemsD C [] body L'}
    (h : ItemsD.inferN 3 C [] body = some r) :
    ItemsD.inferN 10 C [] body = some r ∧ ItemsD.infer C [] body = some r :=
  ⟨items_inferN_mono (by decide) h, items_infer_of_inferN h⟩
example {r : (L' : List (String × STy)) × ItemsD C [] body L'}
    (h : ItemsD.infer C [] body = some r) :
    ItemsD.inferN (Syn.blockStmt (.block body)).nodes.length C [] body = some r :=
  items_infer_childFuel (.blockStmt (.block body)) (by simp only [Syn.nodes, List.length_cons]; omega) h
end Solidity.Examples.Lowering.Total.SuccessfulStmt.Fuel
