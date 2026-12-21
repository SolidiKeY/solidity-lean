import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulStmt.Steps
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat
import Solidity.Correctness.Lowering.Total.Decode.Callee.Parameters
/-! Concrete component capture and tuple inference, with explicit callback and refusal boundaries. -/
namespace Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.TupleComponents
open Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source
private def C : Contract := { vars := [] }
private def S : Source.Ctx := { env := ⟨[]⟩, scope := none, locals := [] }
private def rows : List (String × Nat) := [("[]", 8), ("[]", 16), ("unused", 7)]
private def u8 : STy := .int ⟨false, 8, by decide⟩
private def ec (memory : Bool) : ECtx :=
  [("se7", if memory then .mem (.array .uint) rows else .alias (.array .uint) rows)]
private def e : RawExpr := .index (.name "se7") (.num 0)
private def after (memory : Bool) : ECtx :=
  ("se1", .val .uint 8 (scalarShape C (ec memory) e)) :: ec memory
private def loc (memory : Bool) : DataLoc := if memory then .memory else .storage
/-- Preparing `(se7[0], b)` with the identity callback captures exactly the first component. -/
theorem prepared (memory b : Bool) : ∃ prog,
    hoistArgsWith C (fun e => pure ([], e)) [e, .bool b] { funs := [] } (ec memory, 1) {} =
      .ok (((prog, [.name "se1", .bool b]), (after memory, 2)), {}) := by
  cases memory with
  | false =>
    unfold e ec after
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hoist_alias_scalar_index_bool_eq]
    exact ⟨_, rfl⟩
  | true =>
    unfold e ec after
    simp only [↓reduceIte]
    rw [hoist_mem_scalar_index_bool_eq]
    exact ⟨_, rfl⟩
/-- The selected `uint8` element retains its actual declaration interpretation. -/
private theorem leaf (l : DataLoc) : ErasedWitness C S l (.named "uint8")
    .uint [("", 8)] (.elem (.int false 8 (by decide))) u8 :=
  .existing (.atom (.integer false 8 (by decide)) (.integer false 8 (by decide))
    (scalar_atom_elab C (.integer false 8 (by decide)) (.integer false 8 (by decide)) rfl))
/-- `(se7[0], b)` and the prepared `(se1, b)` infer the same uint8/bool tuple after actual capture. -/
theorem correspondence (memory b : Bool) :
    RetainedContext (after memory) [("se1", u8), ("se7", .array (loc memory) u8 none)] ∧
    (∃ d, Typed.infer (S.at [("se7", .array (loc memory) u8 none)])
      (.tuple (.some (.index (.ident "se7") (.some (.lit (.num (.dec 0 0 0))))))
        (.cons (.some (.lit (.bool b))) .nil)) = some ⟨.tuple [u8, .bool], d⟩) ∧
    (∃ d, Typed.infer (S.at [("se1", u8), ("se7", .array (loc memory) u8 none)])
      (.tuple (.some (.ident "se1")) (.cons (.some (.lit (.bool b))) .nil)) =
        some ⟨.tuple [u8, .bool], d⟩) := by
  obtain ⟨prog, run⟩ := prepared memory b
  have hl : if memory then loc memory = .memory ∨ loc memory = .calldata
      else loc memory = .storage := by cases memory <;> simp [loc]
  exact (hoist_scalar_array_tuple_context C S [] memory "se7" b (loc memory) hl
    (leaf (loc memory)) rows [] (by decide) .nil run).2
/-- Preparing `(se7[0], true)` refuses a first capture colliding with state variable `se1`. -/
theorem first_collision : hoistArgsWith ({ vars := [("se1", .prim .uint)] } : Contract)
    (fun e => pure ([], e)) [e, .bool true] { funs := [] } (ec false, 1) {} =
      .error "se1 is already declared, or names a state variable" := by
  unfold e ec
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hoist_alias_scalar_index_bool_eq]
  rfl
/-- A direct capture of `(se7[0], true)` is rejected; component preparation is a separate operation. -/
theorem direct_tuple_refused : captureExpr C (.tuple [e, .bool true])
    { funs := [] } (ec false, 1) {} =
      .error "a tuple is the right-hand side of a tuple assignment or of a `return`" :=
  capture_tuple_refused C _ _ _ _ _
/-- The Source tuple `(xs, true)` preserves the storage-array component location under mobility. -/
theorem source_reference_mobility : ∃ d,
    Typed.infer (S.at [("xs", .array .storage u8 none)])
      (.tuple (.some (.ident "xs")) (.cons (.some (.lit (.bool true))) .nil)) =
        some ⟨.tuple [.array .storage u8 none, .bool], d⟩ :=
  infer_head_bool_tuple S [] "xs" (.array .storage u8 none) true
end Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.TupleComponents
