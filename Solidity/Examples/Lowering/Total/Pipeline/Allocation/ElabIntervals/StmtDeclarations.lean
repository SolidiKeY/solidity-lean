import Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals.StmtDeclarations
import Solidity.Correctness.Lowering.Total.FunctionTypeParserLaws.Strings

/-! Concrete controls for the total statement arm, not the public partial knot.
Tuple callbacks below are explicit stand-ins; their floors remain parent
obligations. Equalities observe the complete output, locals, counter and memo. -/
namespace Solidity.Examples.Lowering.Total.Pipeline.Allocation.ElabIntervals.StmtDeclarations
open Solidity.Correctness.Lowering.Total.Pipeline.Allocation.ElabIntervals
open Semantics

private def C : Contract := { vars := [] }
private def sc : ElabScope := { funs := [] }

open Solidity.Correctness.Lowering.Total.FunctionTypeParserLaws
private theorem uintName_notNarrow : narrowTy? "uint" = none := by
  unfold narrowTy?
  rw [Str.startsWith_mk "uint".data "uint".data]
  simp only [show decide ("uint".data.take "uint".data.length = "uint".data) = true from rfl, ↓reduceIte]
  rw [Str.drop_mk "uint".data 4]
  rfl
private theorem uintDecl : elabDeclTy C (.named "uint") = .ok (.uint, 256) := by
  unfold elabDeclTy
  dsimp only
  rw [uintName_notNarrow, show bytesTy? "uint" = none from rfl]
  dsimp only
  rw [show fnTy? "uint" = false from rfl, elabTy]
  rfl
private theorem uintTyW : elabTyW C (.named "uint") = .ok (.uint, []) := by
  simp only [elabTyW, valueRows?, uintName_notNarrow]
  rfl

/-- `uint x;` declares the local without consuming an allocation index. -/
example (rc : ElabRec C) :
    run (elabStmt1With C rc (.decl (.named "uint") "x" none)) sc ([], 7) {} =
      .ok (([.of [] (.declLocal .uint (.user "x") none)],
        ([("x", .val .uint 256)], 7)), {}) := by
  unfold elabStmt1With
  dsimp only
  rw [uintDecl]
  rfl

/-- `uint storage x;` retains the exact data-location refusal. -/
example (rc : ElabRec C) :
    run (elabStmt1With C rc (.declStorage (.named "uint") "x" none)) sc ([], 7) {} =
      .error "x: `storage` on a value type" := by
  unfold elabStmt1With
  dsimp only
  rw [uintTyW]
  rfl

/-- `uint memory x;` retains the exact data-location refusal. -/
example (rc : ElabRec C) :
    run (elabStmt1With C rc (.declMemory (.named "uint") "x" none)) sc ([], 7) {} =
      .error "x: `memory` on a value type" := by
  unfold elabStmt1With
  dsimp only
  rw [uintTyW]
  rfl

private def R : RefTy := .array (.prim .uint)
private def aliases : ECtx := [("p", .alias R), ("q", .alias R)]

/-- `p = q` rebinds an existing storage alias and keeps the entire state. -/
example (rc : ElabRec C) :
    run (elabStmt1With C rc (.assign (.name "p") (.name "q"))) sc (aliases, 7) {} =
      .ok (([.of [(.user "p", .alias R), (.user "q", .alias R)]
        (.rebind .here (.path (.alias (.there .here))))], (aliases, 7)), {}) := by
  unfold elabStmt1With
  dsimp only
  simp only [narrowPost, synthM, synth, checkPath]
  rfl

/-- An initialized scalar uses the ordinary-arm theorem with no callback premise. -/
example (rc : ElabRec C) :
    Above 7 (elabStmt1With C rc (.decl (.named "uint") "x" (some (.num 3)))) := by
  apply stmt_decl_init_above
  intro f args h; cases h

private def tupleRec : ElabRec C :=
  { (default : ElabRec C) with
    elabStmtsP := fun _ => do
      let x ← freshCapture "se"; declare C (toString x) (.val .uint 256); pure []
    elabTuple := fun _ _ _ => do
      let x ← freshCapture "mv"; declare C (toString x) (.val .uint 256); pure [] }

/-- `(uint x,) = (3,4)` runs declaration callbacks before tuple callbacks.
The stand-ins each allocate once, so the complete state ends at counter nine. -/
example :
    run (elabStmt1With C tupleRec
      (.tupleDecl [some (.named "uint", "x"), none] (.tuple [.num 3, .num 4])))
      sc ([], 7) {} = .ok (([], ([("mv8", .val .uint 256), ("se7", .val .uint 256)], 9)), {}) := by
  unfold elabStmt1With
  dsimp only
  simp [tupleRec, RawExpr.mentions, RawExpr.any]
  rfl

/-- `(uint x) = x` refuses the read before either allocating callback runs. -/
example :
    run (elabStmt1With C tupleRec
      (.tupleDecl [some (.named "uint", "x")] (.name "x"))) sc ([], 7) {} =
      .error s!"{(RawExpr.name "x").toStr} reads {"x"}, which the tuple declares" := by
  unfold elabStmt1With
  dsimp only
  simp [tupleRec, RawExpr.mentions, RawExpr.any, List.forIn_cons, List.forIn_nil]
  rfl

-- The printer is partial: this executable control checks its literal spelling;
-- the preceding kernel equality retains the exact production error expression.
#guard (match run (elabStmt1With C tupleRec
    (.tupleDecl [some (.named "uint", "x")] (.name "x"))) sc ([], 7) {} with
  | .error e => e == "x reads x, which the tuple declares"
  | .ok _ => false)

/-- Tuple assignment invokes only the tuple callback, not declarations. -/
example :
    run (elabStmt1With C tupleRec
      (.tupleAssign [some (.name "x")] (.tuple [.num 3]))) sc ([], 7) {} =
      .ok (([], ([("mv7", .val .uint 256)], 8)), {}) := by
  unfold elabStmt1With
  dsimp only [tupleRec]
  rfl

-- Audit the exported floor obligations for the parent's remaining induction.
#print axioms narrowPost_above
#print axioms stmt_declStoragePush_above
#print axioms stmt_declPush_above
#print axioms stmt_assignPush_above
#print axioms stmt_decl_call_above
#print axioms stmt_declStorage_call_above
#print axioms stmt_declMemory_call_above
#print axioms stmt_decl_none_above
#print axioms stmt_decl_init_above
#print axioms stmt_declStorage_none_above
#print axioms stmt_declStorage_init_above
#print axioms stmt_declMemory_none_above
#print axioms stmt_declMemory_init_above
#print axioms stmt_declMemory_new_above
#print axioms stmt_assign_new_above
#print axioms stmt_assign_call_above
#print axioms stmt_assign_plain_above
#print axioms stmt_pushOpAssign_above
#print axioms stmt_pushIncDec_above
#print axioms stmt_push_above
#print axioms stmt_callReceiver_push_empty_above
#print axioms stmt_callReceiver_push_one_above
#print axioms stmt_callReceiver_push_many_above
#print axioms stmt_opAssign_above
#print axioms stmt_incDec_above
#print axioms stmt_assignIncDec_above
#print axioms stmt_pop_above
#print axioms stmt_callReceiver_pop_above
#print axioms stmt_transfer_above
#print axioms stmt_constructor_above
#print axioms stmt_namedCall_above
#print axioms stmt_tupleAssign_above
#print axioms stmt_tupleDecl_above

end Solidity.Examples.Lowering.Total.Pipeline.Allocation.ElabIntervals.StmtDeclarations
