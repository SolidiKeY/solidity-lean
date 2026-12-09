import Solidity.Source.InferV2.UdvtTyping

/-!
Controls for Source inference v2 on UDVT `wrap` and `unwrap`
(`Solidity/Source/InferV2/Udvt.lean`): successful and nested conversions, a
mismatched nominal identity, a rejected underlying conversion and the retained
v1 refusals.  `type W is uint256; type V is uint256;` with locals `w : W`,
`v : V`, `b : bool`.
-/
namespace Solidity.Examples.Source.InferUdvtV2

open Solidity.Source Solidity.Source.InferV2

def wDecl : Decl := ⟨.udvt, "W", none, true, .udvt "W" (.int false 256 (by decide))⟩
def vDecl : Decl := ⟨.udvt, "V", none, true, .udvt "V" (.int false 256 (by decide))⟩
def wTy : STy := .udvt ⟨none, "W"⟩
def vTy : STy := .udvt ⟨none, "V"⟩
def uint : STy := .int IntTy.u256

def Γ : Ctx :=
  { env := ⟨[wDecl, vDecl]⟩, scope := none, locals := [("w", wTy), ("v", vTy), ("b", .bool)] }

def one : Syn .expr := .lit (.num (.dec 1 0 0))
def w : Syn .expr := .ident "w"

/-! ## v1 facts, unchanged -/

/-- v1 refuses both conversions; v2 does not change `Typed.infer`. -/
example : Typed.infer Γ (wrapE "W" one) = none := rfl
example : Typed.infer Γ (unwrapE "W" w) = none := rfl

/-- A v1 answer is the v2 answer. -/
example : inferTy Γ w = some wTy := rfl

/-! ## Successful conversions -/

example : inferTy Γ (wrapE "W" one) = some wTy := rfl
example : inferTy Γ (unwrapE "W" w) = some uint := rfl

/-- With a v1 operand the v2 answers are instances of the v1 rules. -/
example (u : Syn .unit) : UdvtTyped Γ u (wrapE "W" one) wTy := inferTy_wrap_udvt u rfl rfl rfl
example (u : Syn .unit) : UdvtTyped Γ u (unwrapE "W" w) uint := inferTy_unwrap_udvt u rfl rfl rfl
example (u : Syn .unit) (dx : Typed Γ w wTy) : HasType Γ (unwrapE "W" w) uint ∨ UdvtTyped Γ u (unwrapE "W" w) uint :=
  TypedV2.sound u (.unwrap (T := "W") (d := wDecl) (el := .int false 256 (by decide)) rfl rfl (.v1 dx)) (by trivial)
example (u : Syn .unit) (h : UdvtTyped Γ u (wrapE "W" one) wTy) : HasTypeV2 Γ (wrapE "W" one) wTy := .of_udvt h

/-! ## Nested conversions -/

example : HasTypeV2 Γ (wrapE "W" (unwrapE "W" w)) wTy := inferTy_sound rfl
example : inferTy Γ (unwrapE "W" (wrapE "W" one)) = some uint := rfl
/-- Re-tagging goes through the underlying type. -/
example : inferTy Γ (wrapE "V" (unwrapE "W" w)) = some vTy := rfl
example : inferTy Γ (unwrapE "V" (wrapE "V" (unwrapE "W" (wrapE "W" one)))) = some uint := rfl
/-- Through parentheses. -/
example : inferTy Γ (wrapE "V" (.tuple (.some (unwrapE "W" w)) .nil)) = some vTy := rfl

/-- A nested derivation by the checked steps: `V.wrap(W.unwrap(w))`. -/
theorem retag : ∃ t, TypedV2.infer Γ (wrapE "V" (unwrapE "W" w)) = some ⟨vTy, t⟩ :=
  ⟨_, infer_wrap (d := vDecl) rfl rfl rfl
    (infer_unwrap (d := wDecl) rfl rfl rfl (infer_of_v1 (r := ⟨_, .loc (i := 0) rfl rfl⟩) rfl)) rfl⟩

/-! ## Refusals -/

/-- **Limit**: a conversion below a v1 operator is not typed; a consumer captures it first. -/
example : inferTy Γ (.addSub .add (unwrapE "W" w) one) = none := rfl

/-- **Mismatched nominal identity**: `V.unwrap(w)` with `w : W`. -/
example : inferTy Γ (unwrapE "V" w) = none := rfl
theorem unwrap_mismatch : TypedV2.infer Γ (unwrapE "V" w) = none :=
  infer_unwrap_mismatch (d := vDecl) (T' := ⟨none, "W"⟩) rfl rfl
    (infer_of_v1 (r := ⟨_, .loc (i := 0) rfl rfl⟩) rfl) (by decide)
/-- Also below another conversion. -/
example : inferTy Γ (wrapE "W" (unwrapE "V" (wrapE "W" one))) = none := rfl

/-- **Rejected underlying conversion**: `bool` does not convert to `uint256`. -/
example : inferTy Γ (wrapE "W" (.ident "b")) = none := rfl
theorem wrap_bool_refused : TypedV2.infer Γ (wrapE "W" (.ident "b")) = none :=
  infer_wrap_refused (d := wDecl) (el := .int false 256 (by decide)) rfl rfl rfl (infer_of_v1 rfl) rfl
/-- `wrap` does not unwrap its operand implicitly, nor re-tag it. -/
example : inferTy Γ (wrapE "W" w) = none := rfl
example : inferTy Γ (unwrapE "W" one) = none := rfl
/-- No such type. -/
example : inferTy Γ (wrapE "X" one) = none := rfl

end Solidity.Examples.Source.InferUdvtV2
