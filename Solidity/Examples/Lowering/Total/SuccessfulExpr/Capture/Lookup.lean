import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulStmt.Steps
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat
import Solidity.Correctness.Lowering.Total.Decode.Callee.Parameters
/-! Deeper retained locals preserve first-match Source inference and shadowing. -/
namespace Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.Lookup
open Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture
open Source
private def S : Source.Ctx := { env := ⟨[]⟩, scope := none, locals := [] }
private def u8 : STy := .int ⟨false, 8, by decide⟩
private def ec : ECtx := [("other", .val .bool 256 []), ("x", .val .bool 256 []),
  ("x", .val .uint 8 [])]
private def sl : List (String × STy) := [("other", .bool), ("x", .bool), ("x", u8)]
/-- `{ uint8 x; { bool x; bool other; x; } }` retains both bindings in order. -/
private theorem context : RetainedContext ec sl :=
  .cons _ (.existing (.scalar (.ofKind .boolean [] rfl)))
    (.cons _ (.existing (.scalar (.ofKind .boolean [] rfl)))
      (.cons _ (.existing (.scalar (.ofKind (.integer ⟨false, 8, by decide⟩) [] rfl))) .nil))
/-- `{ uint8 x; { bool x; bool other; x; } }` infers the deeper first `x` as bool. -/
theorem deeper_shadow : ∃ d, Typed.infer (S.at sl) (.ident "x") = some ⟨.bool, d⟩ := by
  obtain ⟨τ, _, found, d, inferred⟩ := context.infer_lookup S "x" (binding := .val .bool 256 []) rfl
  have same : STy.bool = τ := Option.some.inj found
  cases same
  exact ⟨d, inferred⟩
/-- A missing local `missing` remains missing; this does not assert global-resolution refusal. -/
theorem missing_local : Semantics.lookupBy "missing" sl = none :=
  (context.lookup_none_iff "missing").mp rfl
end Solidity.Examples.Lowering.Total.SuccessfulExpr.Capture.Lookup
