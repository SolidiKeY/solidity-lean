import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.TupleComponents
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture.ScalarIndexContext
/-! Actual two-component preparation derives both Source tuples and the captured context. -/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source (Syn STy Typed)
variable (C : Contract) [FreshNames]

/-- Successful preparation exposes the actual first capture, without a child-success premise. -/
theorem hoist_index_bool_success (x : String) (b : Bool) {sc locals next memo out locals1 next1 memo1}
    (run : hoistArgsWith C (fun e => pure ([], e)) [.index (.name x) (.num 0), .bool b]
      sc (locals, next) memo = .ok ((out, (locals1, next1)), memo1)) :
    ∃ captured, captureExpr C (.index (.name x) (.num 0)) sc (locals, next) memo =
      .ok ((captured, (locals1, next1)), memo1) ∧ out = (captured.1, [captured.2, .bool b]) := by
  rw [hoist_index_bool_capture_eq] at run
  cases child : captureExpr C (.index (.name x) (.num 0)) sc (locals, next) memo with
  | error err => simp only [child, Except.map] at run; cases run
  | ok z =>
    rcases z with ⟨⟨⟨prog, e⟩, ⟨ec, counter⟩⟩, calls⟩
    have eq := Except.ok.inj (by simpa only [child, Except.map] using run)
    cases eq
    exact ⟨(prog, e), rfl, rfl⟩

private theorem scalar_map_name {ec : ECtx} {y : String} {t : LocalTy}
    {next : Nat} {memo : CallMemo} {prog : SProg C} {out ec1 next1 memo1}
    (run : (checkFresh C ec y).map (fun _ =>
      (((prog, RawExpr.name y), ((y, t) :: ec, next + 1)), memo)) =
        .ok ((out, (ec1, next1)), memo1)) : out.2 = .name y := by
  cases fresh : checkFresh C ec y with
  | error err => simp [fresh, Except.map] at run
  | ok u =>
    have eq := Except.ok.inj (by simpa only [fresh, Except.map] using run)
    exact (congrArg (fun z => z.1.1.2) eq).symm

/-- Storage/memory preparation preserves the selected scalar identity in both actual Source tuples.
The callback is explicitly the identity; this does not assert arbitrary measured hoisting. -/
theorem hoist_scalar_array_tuple_context (S : Source.Ctx) (L : List (String × STy))
    (memory : Bool) (x : String) (b : Bool) (loc : Source.DataLoc)
    (hl : if memory then loc = .memory ∨ loc = .calldata else loc = .storage)
    {raw p canonical t τ} (w : ErasedWitness C S loc raw (.prim p) canonical t τ)
    (rows : List (String × Nat)) (locals : ECtx)
    (aligned : RetainedRows (.array (.prim p)) (canonical.map fun (k,n) => ("[]" ++ k,n)) rows)
    (prior : RetainedContext locals L) {sc next memo out locals1 next1 memo1}
    (run : hoistArgsWith C (fun e => pure ([], e)) [.index (.name x) (.num 0), .bool b] sc
      (((x, if memory then .mem (.array (.prim p)) rows else
        .alias (.array (.prim p)) rows) :: locals), next) memo =
        .ok ((out, (locals1, next1)), memo1)) :
    let y := toString (Var.fresh "se" next)
    let input := (x, STy.array loc τ none) :: L
    out.2 = [.name y, .bool b] ∧
    RetainedContext locals1 ((y, τ) :: input) ∧
    (∃ d, Typed.infer (S.at input)
      (.tuple (.some (.index (.ident x) (.some (.lit (.num (.dec 0 0 0))))))
        (.cons (.some (.lit (.bool b))) .nil)) = some ⟨.tuple [τ.mobile, .bool], d⟩) ∧
    (∃ d, Typed.infer (S.at ((y, τ) :: input))
      (.tuple (.some (.ident y)) (.cons (.some (.lit (.bool b))) .nil)) =
        some ⟨.tuple [τ.mobile, .bool], d⟩) := by
  dsimp only
  obtain ⟨captured, child, output⟩ := hoist_index_bool_success C x b run
  have name : captured.2 = .name (toString (Var.fresh "se" next)) := by
    cases memory with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at child
      rw [capture_alias_scalar_index_zero_eq] at child
      exact scalar_map_name C child
    | true =>
      simp only [↓reduceIte] at child
      rw [capture_mem_scalar_index_zero_eq] at child
      exact scalar_map_name C child
  refine ⟨by rw [output, name], capture_scalar_array_context C S L memory x loc hl w rows locals aligned prior child, ?_, ?_⟩
  · exact infer_array_index_bool_tuple S L x loc τ b
  · exact infer_head_bool_tuple S ((x, .array loc τ none) :: L) _ τ b
end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
