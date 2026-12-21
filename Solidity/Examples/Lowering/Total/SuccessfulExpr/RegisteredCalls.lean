import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr
import Solidity.Correctness.Lowering.Total.CalleeInference

/-! Registered calls retain raw arguments, first-match refusal, and live Source
lookup. These kernel-reduced examples check syntax and inference, not execution
faithfulness or complete successful-producer coverage. -/
namespace Solidity.Examples.Lowering.Total.SuccessfulExpr.RegisteredCalls

open Solidity.Correctness.Lowering.Total
open Solidity.Correctness.Lowering.Total.Decode
open Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.RegisteredCalls
open CallSpellExt
open Source (Syn STy)

/-- A registered spelling that deliberately ignores even unspellable children. -/
def constant : CallSpelling := ⟨"#constant", fun _ => some (.lit (.bool true))⟩
/-- An entry that claims the same name but refuses its arguments. -/
def refusal : CallSpelling := ⟨"#constant", fun _ => none⟩
/-- Raw child with no standalone registered expression spelling. -/
def hidden : RawExpr := .tuple []
/-- An ordinary call containing a registered child. -/
def nested : RawExpr := .call "f" [.call "#constant" [hidden]]
/-- The expected canonical spelling retains the ordinary outer call. -/
def nestedSource : Syn .expr :=
  .call (.ident "f") (.positional (.cons (.lit (.bool true)) .nil))

example : Calls.expr tablesS [constant] hidden = none := rfl
example : Calls.expr tablesS [constant] (.call "#constant" [hidden]) = some (.lit (.bool true)) := rfl
example : Calls.expr tablesS [constant] nested = some nestedSource := rfl
example : Calls.expr tablesS [refusal, constant] (.call "#constant" []) = none := rfl
example : Calls.expr tablesS [constant, refusal] (.call "#constant" []) = some (.lit (.bool true)) := rfl

/-- A claimed child needs no child-spelling hypothesis. -/
theorem nested_spelling : ExprX tablesS [constant] nested nestedSource :=
  .call "f" rfl (.cons (.claimed (c := constant) rfl rfl) .nil)

/-- Decomposition exposes the ordinary outer call despite the claimed child. -/
example : ∃ ts, ExprsX tablesS [constant] [.call "#constant" [hidden]] ts ∧
    nestedSource = .call (.ident "f") (.positional ts) := by
  rcases call_cases nested_spelling with ⟨c, hc, _⟩ | ⟨_, ts, hs, ht⟩
  · change none = some c at hc
    cases hc
  · exact ⟨ts, hs, ht⟩

/-- The first claiming entry refuses; a later successful entry cannot rescue it. -/
example : Calls.expr tablesS [refusal, constant] (.call "#constant" []) = none ∧
    ¬ ∃ t, ExprX tablesS [refusal, constant] (.call "#constant" []) t :=
  claimed_refused (c := refusal) rfl rfl

/-- `function f(bool p) internal returns (bool r) {}`. -/
def fn : FunDecl :=
  { sourceDecl := some { name := "f", callable := .local .internalFn },
    params := [("p", .prim .bool)], rets := [("r", .prim .bool)], body := [] }
/-- Run the registered spelling and actual inference in the assembled live scope. -/
def infer (fs : List (Name × FunDecl)) (locals : List (String × STy))
    (e : RawExpr) : Option STy := do
  let u ← Callee.withFunctions tablesS [constant] "C" .nil fs
  let t ← Calls.expr tablesS [constant] e
  let out ← Source.Typed.infer { env := u.env, scope := some "C", locals } t
  pure out.1

-- Registered child inference followed by live internal selection.
#guard infer [("f", fn)] [] nested = some .bool
-- The same source spelling is refused when a local shadows the live callee.
#guard infer [("f", fn)] [("f", .bool)] nested = none
-- Missing and ambiguous live callees are both refused.
#guard infer [] [] nested = none
#guard infer [("f", fn), ("f", fn)] [] nested = none
-- An unresolved ordinary child fails before callee selection.
#guard infer [("f", fn)] [] (.call "f" [.name "missing"]) = none

/-- The exported inference theorem consumes the registered child's actual
boolean equation and selects the live declaration at the call's recursive fuel. -/
example {Γ : Source.Ctx} {d : Source.Decl} {ps rs : List STy}
    (hf : (Γ.functions "f").filter (CalleeSelection.fits Γ [.bool]) = [d])
    (hd : d.fnSig Γ.env = some (ps, rs)) :
    ∃ dt, Source.Typed.inferN 4 Γ nestedSource = some ⟨STy.ret rs, dt⟩ := by
  have h := inferN_live_call (T := tablesS) (R := [constant])
    (args := [.call "#constant" [hidden]]) (da := .cons (.bool true) .nil)
    (n := 3) rfl (.cons (.claimed (c := constant) rfl rfl) .nil) rfl hf hd
  exact ⟨_, h.2.2⟩

/-- Shadowing is uniform in the old context, not only in the concrete checks. -/
example (Γ : Source.Ctx) :
    Calls.expr tablesS [constant] nested = some nestedSource ∧
    Source.Typed.inferN 4 (Γ.push "f" .bool) nestedSource = none :=
  inferN_shadowed (da := .cons (.bool true) .nil) rfl
    (.cons (.claimed (c := constant) rfl rfl) .nil) rfl

/-- The registered spelling itself is inferred without any faithfulness premise. -/
example (Γ : Source.Ctx) (n : Nat) :
    Source.Typed.inferN (n + 1) Γ (.lit (.bool true)) = some ⟨.bool, .bool true⟩ := rfl

/-- Empty scalar arguments still select the live model binding. -/
example [FreshNames] (H : RawExpr → ElabM (SProg ({ vars := [] } : Contract) × RawExpr))
    (stmt : RawStmt → ElabM (SProg ({ vars := [] } : Contract))) :
    hoistCallArgsWith { vars := [] } H stmt "f" [] { funs := [("f", fn)] } ([], 0) {} =
      .ok ((([], []), ([], 0)), {}) := by
  rw [hoistCallArgs_scalar_binding (fd := fn) _ _ _ _ _ _ rfl rfl rfl rfl]
  rfl

/-- Argument preparation alone also succeeds without a callee: it is not a
certificate of model-to-Source declaration binding. -/
example [FreshNames] (H : RawExpr → ElabM (SProg ({ vars := [] } : Contract) × RawExpr))
    (stmt : RawStmt → ElabM (SProg ({ vars := [] } : Contract))) :
    hoistCallArgsWith { vars := [] } H stmt "f" [] { funs := [] } ([], 0) {} =
      .ok ((([], []), ([], 0)), {}) := rfl

/-- The successful producer theorem reaches the shared statement traversal. -/
example [FreshNames] (H : RawExpr → ElabM (SProg ({ vars := [] } : Contract) × RawExpr))
    (stmt : RawStmt → ElabM (SProg ({ vars := [] } : Contract))) :
    ∃ ts, ExprsX tablesS [constant] [] ts ∧
      ExprX tablesS [constant] (.call "f" []) (.call (.ident "f") (.positional ts)) ∧
      Calls.expr tablesS [constant] (.call "f" []) = some (.call (.ident "f") (.positional ts)) ∧
      Tables.WithExpr.stmt tablesS (Calls.expr tablesS [constant]) .body (.ret (some (.call "f" []))) =
        some (.returnStmt (.some (.call (.ident "f") (.positional ts)))) :=
  hoistCallArgs_spelling (T := tablesS) (R := [constant]) (f := "f") (args := [])
    { vars := [] } H stmt rfl
    (fun a h => by cases h) (fun a h => by cases h)
    { funs := [] } ([], 0) {} ([], []) ([], 0) {} rfl

/-- A successful empty-argument producer reaches actual Source inference in the
live context. Argument preparation itself does not certify the live binding. -/
example [FreshNames] {Γ : Source.Ctx} {d : Source.Decl} {ps rs : List STy}
    (H : RawExpr → ElabM (SProg ({ vars := [] } : Contract) × RawExpr))
    (stmt : RawStmt → ElabM (SProg ({ vars := [] } : Contract)))
    (hf : (Γ.functions "f").filter (CalleeSelection.fits Γ []) = [d])
    (hd : d.fnSig Γ.env = some (ps, rs)) :
    ∃ ts, ∃ dt,
      Calls.expr tablesS [constant] (.call "f" []) =
        some (.call (.ident "f") (.positional ts)) ∧
      Source.Typed.inferN 2 Γ (.call (.ident "f") (.positional ts)) =
        some ⟨STy.ret rs, dt⟩ := by
  obtain ⟨ts, da, _, hs, hi⟩ := hoistCallArgs_infer
    (T := tablesS) (R := [constant]) (f := "f") (args := []) (σs := []) (n := 1)
    { vars := [] } H stmt rfl
    (fun a h => by cases h) (fun a h => by cases h)
    (sc := { funs := [] }) (st := ([], 0)) (m := {})
    (out := ([], [])) (st' := ([], 0)) (m' := {}) rfl
    (by intro ts h; cases h; simp [CalleeInference.argExprs])
    (by intro ts h; cases h; simp [CalleeInference.argExprs])
    (by intro ts h i e σ he hσ; simp at hσ) hf hd
  exact ⟨ts, _, hs, hi⟩

/-- Even a successful registered spelling cannot bypass callee-request refusal. -/
example (r : Request) (c : CalleeRequest) :
    Calls.decode tablesS [constant] { r with callee := some c } = none :=
  callee_request_refused rfl

end Solidity.Examples.Lowering.Total.SuccessfulExpr.RegisteredCalls
