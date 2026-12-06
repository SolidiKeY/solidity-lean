import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.MemoryIndex
/-! Memory and calldata context transport derived from actual nested-array capture. -/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source (Syn STy Typed)
variable (C : Contract) [FreshNames]

/-- Successful indexing discharges the memory map-free guard rather than assuming it. -/
theorem capture_mem_index_zero_mapFree (x : String) (E : Ty)
    (rows : List (String × Nat)) (locals : ECtx) {sc next memo out locals1 next1 memo1}
    (run : captureExpr C (.index (.name x) (.num 0)) sc
      (((x, .mem (.array E) rows) :: locals), next) memo =
        .ok ((out, (locals1, next1)), memo1)) :
    (Ty.ref (.array E)).mapFree = true := by
  cases hm : (Ty.ref (.array E)).mapFree with
  | true => rfl
  | false => rw [capture_mem_index_zero_refused C x E rows locals sc next memo hm] at run; cases run

/-- Actual nested memory capture retains its supplied memory or calldata interpretation.
The output rows and the map-free guard are derived from the successful computation. -/
theorem capture_mem_nested_array_context (S : Source.Ctx) (L : List (String × STy))
    (x : String) (loc : Source.DataLoc) (hl : loc = .memory ∨ loc = .calldata)
    {raw model canonical t τ} (w : ErasedWitness C S loc raw model canonical t τ)
    (rows : List (String × Nat)) (locals : ECtx)
    (aligned : RetainedRows (.array (.array model))
      ((canonical.map fun (k,n) => ("[]" ++ k,n)).map fun (k,n) => ("[]" ++ k,n)) rows)
    (prior : RetainedContext locals L) {sc next memo out locals1 next1 memo1}
    (run : captureExpr C (.index (.name x) (.num 0)) sc
      (((x, .mem (.array (.array model)) rows) :: locals), next) memo =
        .ok ((out, (locals1, next1)), memo1)) :
    RetainedContext locals1
      ((toString (Var.fresh "mv" next), .array loc τ none) ::
        (x, .array loc (.array loc τ none) none) :: L) := by
  have hm := capture_mem_index_zero_mapFree C x (.array model) rows locals run
  rw [capture_mem_index_zero_eq C x (.array model) rows locals sc next memo hm] at run
  cases fresh : checkFresh C ((x, .mem (.array (.array model)) rows) :: locals)
      (toString (Var.fresh "mv" next)) with
  | error err => simp [fresh, Except.map] at run
  | ok u =>
    have eq := Except.ok.inj (by simpa only [fresh, Except.map] using run)
    have bindings := congrArg (fun z => z.1.2.1) eq
    dsimp only at bindings
    rw [← bindings]
    exact .cons _ (.memory C S loc hl (.array w)
      (RetainedRows.array_under (.array model) _ rows (array_rows_root_absent canonical) aligned))
      (.cons x (.memory C S loc hl (.array (.array w)) aligned) prior)
end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
