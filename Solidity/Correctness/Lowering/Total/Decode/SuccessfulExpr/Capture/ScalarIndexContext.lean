import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.ScalarIndex
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.ScalarIndexRows
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.PrimitiveLocation
/-! Actual scalar array capture derives width, retained context and unchanged Source identity. -/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source (Syn STy Typed)
variable (C : Contract) [FreshNames]

private theorem scalar_map_locals {ec : ECtx} {y : String} {t : LocalTy}
    {next : Nat} {memo : CallMemo} {prog : SProg C} {out ec1 next1 memo1}
    (run : (checkFresh C ec y).map (fun _ =>
      (((prog, RawExpr.name y), ((y, t) :: ec, next + 1)), memo)) =
        .ok ((out, (ec1, next1)), memo1)) : ec1 = (y, t) :: ec := by
  cases fresh : checkFresh C ec y with
  | error err => simp [fresh, Except.map] at run
  | ok u =>
    have eq := Except.ok.inj (by simpa only [fresh, Except.map] using run)
    exact (congrArg (fun z => z.1.2.1) eq).symm

/-- Actual scalar capture recovers the element width and transports its input interpretation.
Storage, memory and calldata inputs retain distinct array types; the new scalar is location-independent. -/
theorem capture_scalar_array_context (S : Source.Ctx) (L : List (String × STy))
    (memory : Bool) (x : String) (loc : Source.DataLoc)
    (hl : if memory then loc = .memory ∨ loc = .calldata else loc = .storage)
    {raw p canonical t τ} (w : ErasedWitness C S loc raw (.prim p) canonical t τ)
    (rows : List (String × Nat)) (locals : ECtx)
    (aligned : RetainedRows (.array (.prim p)) (canonical.map fun (k,n) => ("[]" ++ k,n)) rows)
    (prior : RetainedContext locals L) {sc next memo out locals1 next1 memo1}
    (run : captureExpr C (.index (.name x) (.num 0)) sc
      (((x, if memory then .mem (.array (.prim p)) rows else
        .alias (.array (.prim p)) rows) :: locals), next) memo =
        .ok ((out, (locals1, next1)), memo1)) :
    RetainedContext locals1
      ((toString (Var.fresh "se" next), τ) :: (x, .array loc τ none) :: L) := by
  have input : RetainedBinding (if memory then .mem (.array (.prim p)) rows else
      .alias (.array (.prim p)) rows) (.array loc τ none) := by
    cases memory with
    | false => simp only [Bool.false_eq_true, ↓reduceIte] at hl ⊢; cases hl; exact .storage C S (.array w) aligned
    | true => exact .memory C S loc hl (.array w) aligned
  have bindings : locals1 =
      (toString (Var.fresh "se" next), .val p ((Semantics.lookupBy "[]" rows).getD 256)
        (scalarShape C ((x, if memory then .mem (.array (.prim p)) rows else
          .alias (.array (.prim p)) rows) :: locals) (.index (.name x) (.num 0)))) ::
      (x, if memory then .mem (.array (.prim p)) rows else .alias (.array (.prim p)) rows) :: locals := by
    cases memory with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at run ⊢
      rw [capture_alias_scalar_index_zero_eq] at run
      exact scalar_map_locals C run
    | true =>
      simp only [↓reduceIte] at run ⊢
      rw [capture_mem_scalar_index_zero_eq] at run
      exact scalar_map_locals C run
  rw [bindings]
  exact .cons _ (.scalar C S (w.primitive_location .memory)
    (retainedRows_scalar_index C memory x p rows canonical locals aligned)) (.cons x input prior)
end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
