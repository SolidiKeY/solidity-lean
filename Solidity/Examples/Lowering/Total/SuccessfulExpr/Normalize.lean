import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Normalize

/-! Concrete normalization and Source inference checks. These do not assert external EVM
agreement or value preservation of the producer's rational folding. -/
namespace Solidity.Examples.Lowering.Total.SuccessfulExpr.Normalize
open Source
open Solidity.Correctness.Lowering.Total
open Decode.SuccessfulExpr.Normalize CallSpellExt

private def Γ : Source.Ctx := { env := (Syn.unit .nil).env, scope := none, locals := [] }

-- Folding uses the complete rational expression, including fractional children.
example : (RawExpr.binop .mul (.binop .div (.num 1) (.num 2)) (.num 4)).foldConst = .ok (.num 2) := rfl
example : (RawExpr.binop .sub (.num 1) (.num 3)).foldConst = .ok (.unop .neg (.num 2)) := rfl
example : (RawExpr.binop .div (.num 1) (.num 2)).foldConst = .error "a non-integral rational constant" := rfl
-- Division by zero is left unchanged, not certified as a successful evaluation.
example : (RawExpr.binop .div (.num 1) (.num 0)).foldConst =
  .ok (.binop .div (.num 1) (.num 0)) := rfl

example (T : Decode.Tables) (R : Registry) :
    ∃ t, ExprX T R (.unop .neg (.num 2)) t :=
  foldConst_spells (Γ := Γ)
    (.binop (op := .sub) rfl (.num 1) (.num 3) rfl) rfl

example (T : Decode.Tables) (R : Registry) :
    ∃ t τ, ∃ d : Typed Γ t τ, ExprX T R (.num 3) t ∧
      Typed.inferN 1 Γ t = some ⟨τ, d⟩ :=
  foldConst_inferN 0 (.binop (op := .add) rfl (.num 1) (.num 2) rfl) rfl rfl

example : (RawExpr.binop .div (.num 1) (.num 2)).foldConst =
    .error "a non-integral rational constant" :=
  foldConst_fraction_refused rfl rfl

-- The original wrapping tag is retained when rational folding leaves it alone.
example (C : Contract) (T : Decode.Tables) (R : Registry) :
    ∃ t τ, ∃ d : Typed Γ t τ,
      Nonempty (Decode.SuccessfulExpr.Input T R C (.binop .addW (.num 1) (.num 2)) t) ∧
      Typed.inferN 1 Γ t = some ⟨τ, d⟩ :=
  foldConst_input_inferN C 0
    (.wrapping .add (.existing (.num 1)) (.existing (.num 2))) rfl rfl

-- Claimed spellings retain arbitrary tables/registries on the unchanged branch.
example (T : Decode.Tables) (R : Registry) {f args c t τ}
    {d : Typed Γ t τ} (hr : R.lookup f = some c) (hs : c.spell args = some t)
    (hi : Typed.inferN 1 Γ t = some ⟨τ, d⟩) :
    ∃ t τ, ∃ d : Typed Γ t τ, ExprX T R (.call f args) t ∧
      Typed.inferN 1 Γ t = some ⟨τ, d⟩ :=
  foldConst_inferN 0 (.claimed hr hs) hi rfl

-- Actual named-function ordering: reversed pure operands are reordered.
private def funs : List (Name × FunDecl) :=
  [("f", { params := [("a", .prim .uint), ("b", .prim .uint)], body := [] })]
#guard match RawExpr.orderNamed funs (.named "f" ["b", "a"] [.num 2, .num 1]) with
  | .ok (.call "f" [.num 1, .num 2]) => true
  | _ => false
#guard (RawExpr.orderNamed funs (.named "f" ["b", "a"]
  [.incDec .postInc (.name "x"), .num 1])).isOk = false
#guard (RawExpr.orderNamed funs (.named "f" ["a", "a"] [.num 1, .num 2])).isOk = false
-- The producer permits missing values when names pass its guard, padding zero.
example : RawExpr.orderNamed funs (.named "f" ["a", "b"] []) =
  .ok (.call "f" [.num 0, .num 0]) := rfl

-- Source independently checks the declaration-ordered positional constructor.
private def structΓ : Source.Ctx :=
  { Γ with env := (Syn.unit (.cons
      (.topPart (.struct "S" (.structMember (.elem .bool) "a") .nil)) .nil)).env }
private def structArgs : Syn (.list .expr) := .cons (.lit (.bool true)) .nil
example : ∃ d, Typed.inferN 3 structΓ (.call (.ident "S") (.positional structArgs)) =
    some ⟨.struct .memory ⟨none, "S"⟩, d⟩ :=
  ⟨_, inferN_structNew (fs := [("a", .bool)]) rfl rfl rfl rfl rfl⟩
#guard (Typed.inferN 3 structΓ (.call (.ident "S")
  (.positional (.cons (.lit (.num (.dec 1 0 0))) .nil)))).isNone

-- A real successful struct callback on exactly the declaration-ordered call.
example (C : Contract) [FreshNames] (rc : ElabRec C)
    (hC : (C.structFields "S").map (·.1) = ["a", "b"])
    (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo) :
    ∃ t τ, ∃ d : Typed Γ t τ, ExprX Decode.tables1 registry1 (.bool true) t ∧
      Typed.inferN 1 Γ t = some ⟨τ, d⟩ := by
  let rc' := { rc with hoist := fun
    | .call "S" [.num 1, .num 2] => pure ([], .bool true)
    | _ => throw "unexpected ordered call" }
  have run : hoistWith C rc' (.named "S" ["b", "a"] [.num 2, .num 1]) sc st m =
      .ok ((([], .bool true), st), m) := by
    apply (Decode.SuccessfulExpr.named_run C rc' _ _ _ _ _ _ _ _ _).mpr
    simp only [hC]
    exact ⟨rfl, rfl, by simp [RawExpr.hasIncDec, RawExpr.any], rfl⟩
  exact named_inferN C rc' _ _ _ 1 sc st st m m ([], .bool true) run
    (by intro p st₁ m₁ hp; simp only [hC] at hp; cases hp; exact ⟨_, _, .bool true, .bool true, rfl⟩)

example (C : Contract) [FreshNames] (rc : ElabRec C)
    (hC : (C.structFields "S").map (·.1) = ["a", "b"])
    (sc : ElabScope) (st st' : ECtx × Nat) (m m' : CallMemo)
    (out : SProg C × RawExpr) :
    hoistWith C rc (.named "S" ["b", "a"] [.incDec .postInc (.name "x"), .num 1])
      sc st m ≠ .ok ((out, st'), m') :=
  named_effect_refused C rc _ _ _ (by rw [hC]; simp [RawExpr.hasIncDec, RawExpr.any]) sc st st' m m' out

end Solidity.Examples.Lowering.Total.SuccessfulExpr.Normalize
