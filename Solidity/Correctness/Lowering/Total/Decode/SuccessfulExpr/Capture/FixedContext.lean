import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.FixedIndex
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.FixedSource
/-! Retained context correspondence for actual fixed-array reference captures. -/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source (Syn STy Typed)
variable (C : Contract) [FreshNames]

/-- Fixed and dynamic array parents observe the same structural metadata positions. -/
theorem RetainedRows.fixed_under (model : Ty) (n : Nat)
    (canonical rows : List (String × Nat))
    (root : Semantics.lookupBy "" canonical = none)
    (h : RetainedRows (.fixed model n) (canonical.map fun (k,b) => ("[]" ++ k,b)) rows) :
    RetainedRows model canonical (shapeUnder rows "[]") :=
  RetainedRows.array_under model canonical rows root h

/-- A successful fixed memory index has passed its map-free guard before bounds checking. -/
theorem capture_mem_fixed_mapFree (x : String) (E : Ty) (n : Nat)
    (rows : List (String × Nat)) (locals : ECtx) {sc next memo out locals1 next1 memo1}
    (run : captureExpr C (.index (.name x) (.num 0)) sc
      (((x, .mem (.fixed E n) rows) :: locals), next) memo =
        .ok ((out, (locals1, next1)), memo1)) :
    (Ty.ref (.fixed E n)).mapFree = true := by
  cases hm : (Ty.ref (.fixed E n)).mapFree with
  | true => rfl
  | false => rw [capture_mem_fixed_mapping_refused C x E n rows locals sc next memo hm] at run; cases run

/-- Fixed storage capture derives the output rows and context from the successful run. -/
theorem capture_fixed_nested_context (S : Source.Ctx) (L : List (String × STy))
    (x : String) (n : Nat) {raw model canonical t τ}
    (w : ErasedWitness C S .storage raw model canonical t τ)
    (rows : List (String × Nat)) (locals : ECtx)
    (aligned : RetainedRows (.fixed (.array model) n)
      ((canonical.map fun (k,b) => ("[]" ++ k,b)).map fun (k,b) => ("[]" ++ k,b)) rows)
    (prior : RetainedContext locals L) {sc next memo out locals1 next1 memo1}
    (run : captureExpr C (.index (.name x) (.num 0)) sc
      (((x, .alias (.fixed (.array model) n) rows) :: locals), next) memo =
        .ok ((out, (locals1, next1)), memo1)) :
    RetainedContext locals1
      ((toString (Var.fresh "sp" next), .array .storage τ none) ::
        (x, .array .storage (.array .storage τ none) (some n)) :: L) := by
  have hn : 0 < n := by
    cases n with
    | zero => rw [capture_alias_fixed_zero_refused C x (.array model) rows locals sc next memo] at run; cases run
    | succ k => exact Nat.zero_lt_succ k
  rw [capture_alias_fixed_index_zero_eq C x (.array model) n hn rows locals sc next memo] at run
  cases fresh : checkFresh C ((x, .alias (.fixed (.array model) n) rows) :: locals)
      (toString (Var.fresh "sp" next)) with
  | error err => simp [fresh, Except.map] at run
  | ok u =>
    have eq := Except.ok.inj (by simpa only [fresh, Except.map] using run)
    have bindings := congrArg (fun z => z.1.2.1) eq
    dsimp only at bindings
    rw [← bindings]
    exact .cons _ (.storage C S (.array w)
      (RetainedRows.fixed_under (.array model) n _ rows (array_rows_root_absent canonical) aligned))
      (.cons x (.storage C S (.fixed n (arrayLen_positive_literal n hn) (.array w)) aligned) prior)

/-- Fixed memory capture preserves its supplied memory or calldata interpretation. -/
theorem capture_mem_fixed_nested_context (S : Source.Ctx) (L : List (String × STy))
    (x : String) (n : Nat) (loc : Source.DataLoc)
    (hl : loc = .memory ∨ loc = .calldata) {raw model canonical t τ}
    (w : ErasedWitness C S loc raw model canonical t τ)
    (rows : List (String × Nat)) (locals : ECtx)
    (aligned : RetainedRows (.fixed (.array model) n)
      ((canonical.map fun (k,b) => ("[]" ++ k,b)).map fun (k,b) => ("[]" ++ k,b)) rows)
    (prior : RetainedContext locals L) {sc next memo out locals1 next1 memo1}
    (run : captureExpr C (.index (.name x) (.num 0)) sc
      (((x, .mem (.fixed (.array model) n) rows) :: locals), next) memo =
        .ok ((out, (locals1, next1)), memo1)) :
    RetainedContext locals1
      ((toString (Var.fresh "mv" next), .array loc τ none) ::
        (x, .array loc (.array loc τ none) (some n)) :: L) := by
  have hm := capture_mem_fixed_mapFree C x (.array model) n rows locals run
  have hn : 0 < n := by
    cases n with
    | zero => rw [capture_mem_fixed_zero_refused C x (.array model) rows locals sc next memo hm] at run; cases run
    | succ k => exact Nat.zero_lt_succ k
  rw [capture_mem_fixed_index_zero_eq C x (.array model) n hn rows locals sc next memo hm] at run
  cases fresh : checkFresh C ((x, .mem (.fixed (.array model) n) rows) :: locals)
      (toString (Var.fresh "mv" next)) with
  | error err => simp [fresh, Except.map] at run
  | ok u =>
    have eq := Except.ok.inj (by simpa only [fresh, Except.map] using run)
    have bindings := congrArg (fun z => z.1.2.1) eq
    dsimp only at bindings
    rw [← bindings]
    exact .cons _ (.memory C S loc hl (.array w)
      (RetainedRows.fixed_under (.array model) n _ rows (array_rows_root_absent canonical) aligned))
      (.cons x (.memory C S loc hl (.fixed n (arrayLen_positive_literal n hn) (.array w)) aligned) prior)
end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
