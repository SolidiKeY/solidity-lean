import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulStmt.Steps
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat
import Solidity.Correctness.Lowering.Total.Decode.Callee.Parameters

/-! Controls for non-head storage names, shadowing and retained noncanonical metadata. -/
namespace Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.StorageLookup
open Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source
private def C : Contract := { vars := [] }
private def S : Source.Ctx := { env := ⟨[]⟩, scope := none, locals := [] }
private def u8 : STy := .int ⟨false, 8, by decide⟩
private def rows : List (String × Nat) := [("[]", 8), ("[]", 19), ("unused", 7)]
private def pre : ECtx := [("other", .val .bool 256 [])]
private def suffix : ECtx := [("x", .alias (.array .bool) [])]
private def ec : ECtx := pre ++ ("x", .alias (.array .uint) rows) :: suffix
private def sl : List (String × STy) := [("other", .bool),
  ("x", .array .storage u8 none), ("x", .array .storage .bool none)]
private theorem miss : ∀ entry ∈ pre, Var.ofName entry.1 ≠ Var.ofName "x" := by
  intro entry member
  have same : entry = ("other", LocalTy.val .bool 256 []) := List.mem_singleton.mp member
  subst entry
  decide

/-- `uint8[] storage x` admits duplicate and irrelevant rows without canonicalizing them. -/
theorem noncanonical : RetainedRows (.array .uint) [("[]", 8)] rows := by decide
/-- The admitted metadata is genuinely different from its producer rows. -/
theorem rows_differ : rows ≠ [("[]", 8)] := by decide
private theorem uint_leaf : ErasedWitness C S .storage (.named "uint8")
    .uint [("", 8)] (.elem (.int false 8 (by decide))) u8 :=
  .existing (.atom (.integer false 8 (by decide)) (.integer false 8 (by decide))
    (scalar_atom_elab C (.integer false 8 (by decide)) (.integer false 8 (by decide)) rfl))
private theorem bool_leaf : ErasedWitness C S .storage (.named "bool")
    .bool [] (.elem .bool) .bool :=
  .existing (.atom .boolean .boolean (scalar_atom_elab C .boolean .boolean rfl))
/-- `{ bool[] storage x; { uint8[] storage x; bool other; x; } }` retains both aliases. -/
private theorem context : RetainedContext ec sl :=
  .cons _ (.existing (.scalar (.ofKind .boolean [] rfl)))
    (.cons _ (.storage C S (.array uint_leaf) noncanonical)
      (.cons _ (.storage C S (.array bool_leaf) (by decide)) .nil))

/-- The nearer non-head `x` synthesizes the uint array, regardless of the older bool alias. -/
theorem nonhead_synthesis : ∃ sp,
    synth C ec.toNCtx (.name "x") = .ok (.path (.array .uint) sp) :=
  (storage_prefix_execution C "x" pre suffix (.array .uint) rows miss { funs := [] } 7 {}).1

/-- Capturing `x` preserves arbitrary memo contents, counter and all original metadata. -/
theorem nonhead_capture (sc : ElabScope) (next : Nat) (memo : CallMemo) :
    captureExpr C (.name "x") sc (ec, next) memo =
      .ok ((([], .name "x"), (ec, next)), memo) :=
  (storage_prefix_execution C "x" pre suffix (.array .uint) rows miss sc next memo).2

/-- Actual Source inference selects exactly storage uint8[], not the older storage bool[]. -/
theorem nonhead_source : ∃ d,
    Typed.infer (S.at sl) (.ident "x") = some ⟨.array .storage u8 none, d⟩ := by
  obtain ⟨_, _, τ, _, lookup, inferred, _⟩ :=
    storage_prefix_correspondence C S sl "x" pre suffix (.array .uint) rows miss
      context { funs := [] } 7 {}
  have same : STy.array .storage u8 none = τ := Option.some.inj lookup
  cases same
  exact inferred

/-- An earlier scalar `x` shadows a later alias even behind a nonempty prefix. -/
theorem scalar_shadows_alias :
    synth C (ECtx.toNCtx (pre ++ ("x", .val .bool 256 []) ::
      [("x", .alias (.array .uint) rows)])) (.name "x") =
      .ok (.val .bool (.simple (.local (by exact .there .here)))) := by
  rw [synth]
  rfl

/-- A fresh-spelled non-head alias keeps the original name and both states. -/
theorem fresh_alias (sc : ElabScope) (next : Nat) (memo : CallMemo) :
    captureExpr C (.name "sp7") sc
      (pre ++ [("sp7", .alias (.array .uint) rows)], next) memo =
      .ok ((([], .name "sp7"), (pre ++ [("sp7", .alias (.array .uint) rows)], next)), memo) := by
  exact (storage_prefix_execution C "sp7" pre [] (.array .uint) rows
    (by intro entry member; have h := List.mem_singleton.mp member; subst entry; decide)
    sc next memo).2

end Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.StorageLookup
