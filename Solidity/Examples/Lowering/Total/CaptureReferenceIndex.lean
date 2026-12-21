import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulStmt.Steps
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat
import Solidity.Correctness.Lowering.Total.Decode.Callee.Parameters
import Solidity.Syntax.Elab.KnotV2

/-! Kernel-checked synthesis controls, not capture composition or external EVM tests. -/
namespace Solidity.Examples.Lowering.Total.CaptureReferenceIndex

open Correctness.Lowering.Total.Decode.CaptureReferenceIndex
open Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture

private def C : Contract := { vars := [] }

/-- `a[0]`: reuse the landed storage result with arbitrary retained metadata. -/
example (E : Ty) (rows : List (String × Nat)) (locals : ECtx) :
    synth C (ECtx.toNCtx (("a", .alias (.array E) rows) :: locals))
      (.index (.name "a") (.num 0)) =
      .ok (.path E (.loc (.index (.arr .dyn) (.alias .here)
        (.simple (.lit 0 (by decide)))))) :=
  synth_alias_index_zero C "a" E rows locals

/-- `a[0]`: reuse the landed memory result with arbitrary retained metadata. -/
example (E : Ty) (rows : List (String × Nat)) (locals : ECtx)
    (hm : (Ty.ref (.array E)).mapFree = true) :
    synth C (ECtx.toNCtx (("a", .mem (.array E) rows) :: locals))
      (.index (.name "a") (.num 0)) =
      .ok (.mpath E (.loc (.index .dyn (.var .here hm)
        (.simple (.lit 0 (by decide)))))) :=
  synth_mem_index_zero C "a" E rows locals hm

/-- `a[i]` keeps the supplied metadata and uses the actual uint key slot. -/
theorem storage_variable (rows : List (String × Nat)) (locals : ECtx) :
    synth C (ECtx.toNCtx (("a", .alias (.array (.prim .bool)) rows) ::
      ("i", .val .uint) :: locals)) (.index (.name "a") (.name "i")) =
      .ok (.path (.prim .bool) (.loc (.index (.arr .dyn) (.alias .here)
        (.simple (.local (.there .here)))))) := by
  rw [storage_array C _ _ _ (.prim .bool) _
    (synth_alias_cons C "a" (.array (.prim .bool)) rows (("i", .val .uint) :: locals))]
  simp only [check, checkVia, synth, ECtx.toNCtx, List.map_cons, LocalTy.toLTy,
    NCtx.lookupTy, NCtx.idx, NCtx.find, Except.map]
  rfl

/-- `a[i]` keeps the supplied metadata and uses the actual uint key slot. -/
theorem memory_variable (rows : List (String × Nat)) (locals : ECtx) :
    synth C (ECtx.toNCtx (("a", .mem (.array (.prim .bool)) rows) ::
      ("i", .val .uint) :: locals)) (.index (.name "a") (.name "i")) =
      .ok (.mpath (.prim .bool) (.loc (.index .dyn (.var .here (by decide))
        (.simple (.local (.there .here)))))) := by
  rw [memory_array C _ _ _ (.prim .bool) _
    (synth_mem_cons C "a" (.array (.prim .bool)) rows (("i", .val .uint) :: locals) (by decide))]
  simp only [check, checkVia, synth, ECtx.toNCtx, List.map_cons, LocalTy.toLTy,
    NCtx.lookupTy, NCtx.idx, NCtx.find, Except.map]
  rfl

/-- `a[i]` keeps the supplied metadata and uses the actual uint key slot. -/
theorem storage_fixed_variable (rows : List (String × Nat)) (locals : ECtx) :
    synth C (ECtx.toNCtx (("a", .alias (.fixed (.prim .bool) 3) rows) ::
      ("i", .val .uint) :: locals)) (.index (.name "a") (.name "i")) =
      .ok (.path (.prim .bool) (.loc (.index (.arr .fixed) (.alias .here)
        (.simple (.local (.there .here)))))) := by
  rw [storage_fixed_checked C _ _ _ (.prim .bool) 3 _
    (synth_alias_cons C "a" (.fixed (.prim .bool) 3) rows (("i", .val .uint) :: locals)) (by intro i h; cases h)]
  simp only [check, checkVia, synth, ECtx.toNCtx, List.map_cons, LocalTy.toLTy,
    NCtx.lookupTy, NCtx.idx, NCtx.find, Except.map]
  rfl

/-- `a[i]` keeps the supplied metadata and uses the actual uint key slot. -/
theorem memory_fixed_variable (rows : List (String × Nat)) (locals : ECtx) :
    synth C (ECtx.toNCtx (("a", .mem (.fixed (.prim .bool) 3) rows) ::
      ("i", .val .uint) :: locals)) (.index (.name "a") (.name "i")) =
      .ok (.mpath (.prim .bool) (.loc (.index .fixed (.var .here (by decide))
        (.simple (.local (.there .here)))))) := by
  rw [memory_fixed_checked C _ _ _ (.prim .bool) 3 _
    (synth_mem_cons C "a" (.fixed (.prim .bool) 3) rows (("i", .val .uint) :: locals) (by decide)) (by intro i h; cases h)]
  simp only [check, checkVia, synth, ECtx.toNCtx, List.map_cons, LocalTy.toLTy,
    NCtx.lookupTy, NCtx.idx, NCtx.find, Except.map]
  rfl

/-- `a[i]` keeps the supplied metadata and uses the actual bool key slot. -/
theorem mapping_bool_variable (rows : List (String × Nat)) (locals : ECtx) :
    synth C (ECtx.toNCtx (("a", .alias (.mapping .bool (.prim .uint)) rows) ::
      ("i", .val .bool) :: locals)) (.index (.name "a") (.name "i")) =
      .ok (.path (.prim .uint) (.loc (.index .map (.alias .here)
        (.simple (.local (.there .here)))))) := by
  rw [mapping C _ _ _ .bool (.prim .uint) _
    (synth_alias_cons C "a" (.mapping .bool (.prim .uint)) rows (("i", .val .bool) :: locals))]
  simp only [check, checkVia, synth, ECtx.toNCtx, List.map_cons, LocalTy.toLTy,
    NCtx.lookupTy, NCtx.idx, NCtx.find, Except.map]
  rfl

/-- `bool[3] a; a[2]` returns the complete nonzero in-bounds path. -/
theorem storage_nonzero :
    synth C (ECtx.toNCtx [("a", .alias (.fixed (.prim .bool) 3) [("tag", 17)])])
      (.index (.name "a") (.num 2)) =
      .ok (.path (.prim .bool) (.loc (.index (.arr .fixed) (.alias .here)
        (.simple (.lit 2 (by decide)))))) := by
  rw [storage_fixed_checked C _ _ _ (.prim .bool) 3 _
    (synth_alias_cons C "a" _ _ [])
    (by intro i h; cases h; decide)]
  rw [check]
  rfl

/-- `bool[3] a; a[2]` returns the complete nonzero in-bounds path. -/
theorem memory_nonzero :
    synth C (ECtx.toNCtx [("a", .mem (.fixed (.prim .bool) 3) [("tag", 17)])])
      (.index (.name "a") (.num 2)) =
      .ok (.mpath (.prim .bool) (.loc (.index .fixed (.var .here (by decide))
        (.simple (.lit 2 (by decide)))))) := by
  rw [memory_fixed_checked C _ _ _ (.prim .bool) 3 _
    (synth_mem_cons C "a" _ _ [] (by decide))
    (by intro i h; cases h; decide)]
  rw [check]
  rfl

/-- `a[1]` refuses an incompatible key with the production diagnostic. -/
theorem mapping_wrong_key :
    synth C (ECtx.toNCtx [("a", .alias (.mapping .bool (.prim .uint)))])
      (.index (.name "a") (.num 1)) = .error "a number where a bool is expected" := by
  rw [mapping C _ _ _ .bool (.prim .uint) _
    (synth_alias_cons C "a" _ _ [])]
  rw [check]
  rfl

/-- `a[true]` refuses an incompatible key with the production diagnostic. -/
theorem storage_wrong_key :
    synth C (ECtx.toNCtx [("a", .alias (.array (.prim .bool)))])
      (.index (.name "a") (.bool true)) = .error "a bool where a uint is expected" := by
  rw [storage_array C _ _ _ (.prim .bool) _
    (synth_alias_cons C "a" _ _ [])]
  simp only [check, checkVia, synth]
  rfl

/-- `a[true]` refuses an incompatible key with the production diagnostic. -/
theorem memory_wrong_key :
    synth C (ECtx.toNCtx [("a", .mem (.array (.prim .bool)))])
      (.index (.name "a") (.bool true)) = .error "a bool where a uint is expected" := by
  rw [memory_array C _ _ _ (.prim .bool) _
    (synth_mem_cons C "a" _ _ [] (by decide))]
  simp only [check, checkVia, synth]
  rfl

/-- `a[true]` refuses an incompatible key with the production diagnostic. -/
theorem storage_fixed_wrong_key :
    synth C (ECtx.toNCtx [("a", .alias (.fixed (.prim .bool) 3))])
      (.index (.name "a") (.bool true)) = .error "a bool where a uint is expected" := by
  rw [storage_fixed_checked C _ _ _ (.prim .bool) 3 _
    (synth_alias_cons C "a" _ _ []) (by intro i h; cases h)]
  simp only [check, checkVia, synth]
  rfl

/-- `a[true]` refuses an incompatible key with the production diagnostic. -/
theorem memory_fixed_wrong_key :
    synth C (ECtx.toNCtx [("a", .mem (.fixed (.prim .bool) 3))])
      (.index (.name "a") (.bool true)) = .error "a bool where a uint is expected" := by
  rw [memory_fixed_checked C _ _ _ (.prim .bool) 3 _
    (synth_mem_cons C "a" _ _ [] (by decide)) (by intro i h; cases h)]
  simp only [check, checkVia, synth]
  rfl

/-- `a[2^256]` exceeds both the length and uint range: bounds wins. -/
theorem storage_bounds_before_key :
    synth C (ECtx.toNCtx [("a", .alias (.fixed (.prim .bool) 3))])
      (.index (.name "a") (.num (2^256))) =
      .error s!"index {(2^256 : Nat)} out of bounds of a length-3 array" :=
  storage_bounds C _ _ (.prim .bool) 3 (2^256) _
    (synth_alias_cons C "a" _ _ []) (by decide)

/-- `a[2^256]` exceeds both the length and uint range: bounds wins. -/
theorem memory_bounds_before_key :
    synth C (ECtx.toNCtx [("a", .mem (.fixed (.prim .bool) 3))])
      (.index (.name "a") (.num (2^256))) =
      .error s!"index {(2^256 : Nat)} out of bounds of a length-3 array" :=
  memory_bounds C _ _ (.prim .bool) 3 (2^256) _
    (synth_mem_cons C "a" _ _ [] (by decide)) (by decide)

/-- `unknown[true]` reports the base failure before checking the key. -/
theorem missing_base : synth C [] (.index (.name "unknown") (.bool true)) =
    .error "unknown name unknown" :=
  base_error C [] _ _ _ (by rw [synth]; rfl)

/-- `true[unknown]` reports a non-indexable base before synthesizing the key. -/
theorem scalar_base : synth C [] (.index (.bool true) (.name "unknown")) =
    .error s!"{(RawExpr.bool true).toStr} is indexed, but it is a {Ty.prim .bool}, not a mapping or an array" := by
  apply non_indexable C [] _ _ (.val .bool (.simple (.bool true))) (by rw [synth]; rfl)
  exact fun h => h

end Solidity.Examples.Lowering.Total.CaptureReferenceIndex
