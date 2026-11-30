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

/-- Recursive children of `f({b: 2, a: 1})` run at the actual producer fuel. -/
private theorem children12 : [.num 1, .num 2].mapM
    (RawExpr.mapMFuel (orderNamedStep funs)
      (orderNamedFuel (.named "f" ["b", "a"] [.num 2, .num 1]))) = .ok [.num 1, .num 2] := rfl
/-- `f({b: 2, a: 1})` normalizes to `f(1, 2)`. -/
private theorem named12 : (RawExpr.named "f" ["b", "a"] [.num 2, .num 1]).orderNamed funs =
    .ok (.call "f" [.num 1, .num 2]) := by
  apply (orderNamed_named_run funs "f" "f" _ _ _ _ rfl).mpr
  exact ⟨rfl, by simp [RawExpr.hasIncDec, RawExpr.any], _, rfl, children12⟩

example (T : Decode.Tables) (R : Registry) (hc : R.claims "f" = false) :
    ExprX T R (.call "f" [.num 1, .num 2])
      (.call (.ident "f") (.positional (.cons (Decode.num 1) (.cons (Decode.num 2) .nil)))) :=
  orderNamed_spells (funs := funs) rfl named12 children12 hc
    (.cons (.num 1) (.cons (.num 2) .nil))

private def callΓ : Source.Ctx :=
  { Γ with scope := some "C", env := (Syn.unit (.cons (.contract false "C" .none .nil
      (.cons (.function (.ident "f")
        (.cons (.param (.elem (.int false 256 (by decide))) none (some "a"))
          (.cons (.param (.elem (.int false 256 (by decide))) none (some "b")) .nil))
        (some .internal) none .nil false none .nil (.some (.block .nil))) .nil)) .nil)).env }
private def nums12 : Syn (.list .expr) := .cons (Decode.num 1) (.cons (Decode.num 2) .nil)
example (T : Decode.Tables) (R : Registry) (hc : R.claims "f" = false) :
    ∃ dt, ExprX T R (.call "f" [.num 1, .num 2]) (.call (.ident "f") (.positional nums12)) ∧
      Typed.inferN 4 callΓ (.call (.ident "f") (.positional nums12)) = some ⟨.tuple [], dt⟩ :=
  ⟨_, orderNamed_inferN (funs := funs) rfl named12 children12 hc
    (.cons (.num 1) (.cons (.num 2) .nil)) rfl
    ⟨rfl, rfl, fun _ h => by cases h⟩ rfl⟩
#guard (Typed.inferN 4 {callΓ with locals := [("f", .bool)]}
  (.call (.ident "f") (.positional nums12))).isNone

private def claimedF : Registry := [{ name := "f", spell := fun _ => some (.lit (.bool true)) }]
example : ExprX Decode.tables1 claimedF (.call "f" [.num 1, .num 2]) (.lit (.bool true)) ∧
    Typed.inferN 1 Γ (.lit (.bool true)) = some ⟨.bool, .bool true⟩ :=
  orderNamed_claimed_inferN (funs := funs) (d := (funs[0]).2) rfl named12 children12 rfl rfl rfl

-- Boundary of the old carrier alone: a claimed spelling can erase raw wrapping.
-- These are not a semantic counterexample for the successful producer domain.
private def eraseR : Registry := [{ name := "#erase", spell := fun _ => some (.lit (.bool true)) }]
private def hiddenWrap : RawExpr := .call "#erase" [.binop .addW (.name "x") (.num 1)]
example (C : Contract) : Nonempty
    (Decode.SuccessfulExpr.Input Decode.tables1 eraseR C hiddenWrap (.lit (.bool true))) :=
  ⟨.existing (.claimed rfl rfl)⟩
example : Typed.inferN 1 Γ (.lit (.bool true)) = some ⟨.bool, .bool true⟩ := rfl
example : hiddenWrap.any (fun | .binop .addW _ _ => true | _ => false) = true := by
  simp [hiddenWrap, RawExpr.any]
example : (Syn.lit (.bool true)).binOp? = none := rfl

example (out : RawExpr) :
    (RawExpr.named "f" ["a", "a"] [.num 1, .num 2]).orderNamed funs ≠ .ok out :=
  orderNamed_names_refused (d := (funs[0]).2) rfl rfl
example (out : RawExpr) :
    (RawExpr.named "f" ["b", "a"] [.incDec .postInc (.name "x"), .num 1]).orderNamed funs ≠ .ok out :=
  orderNamed_effect_refused (d := (funs[0]).2) rfl (by simp [funs, RawExpr.hasIncDec, RawExpr.any])
example : (RawExpr.named "S" ["b", "a"] [.num 2, .num 1]).orderNamed funs =
    .ok (.named "S" ["b", "a"] [.num 2, .num 1]) := by
  apply (orderNamed_unresolved_run funs "S" _ _ _ rfl).mpr
  exact ⟨_, rfl, rfl⟩

-- Operation-level boundary: wrapping the parent must retain checked children.
-- This checks the existing primitives, not a complete annotated evaluator.
private def max8 (D : Source.Layout) : Source.Val D (.int IntTy.u8) := .int 255 (by decide)
private def one8 (D : Source.Layout) : Source.Val D (.int IntTy.u8) := .int 1 (by decide)
private def zero8 (D : Source.Layout) : Source.Val D (.int IntTy.u8) := .int 0 (by decide)
example (D : Source.Layout) :
    (do let child ← Source.binVal true .add (max8 D) (one8 D)
        Decode.SuccessfulExpr.WrapOp.apply .add child (.val (zero8 D))) =
      Source.panic .arithmetic := rfl
example (D : Source.Layout) :
    (do let child ← Source.binVal false .add (max8 D) (one8 D)
        Decode.SuccessfulExpr.WrapOp.apply .add child (.val (zero8 D))) =
      .ok (zero8 D) := rfl

/-- `f({b: 2, a: 1})`: actual selected declaration/signature discharge inference. -/
example (T : Decode.Tables) (R : Registry) (hc : R.claims "f" = false) :
    ∃ dt, ExprX T R (.call "f" [.num 1, .num 2]) (.call (.ident "f") (.positional nums12)) ∧
      Typed.inferN 4 callΓ (.call (.ident "f") (.positional nums12)) = some ⟨.tuple [], dt⟩ :=
  ⟨_, orderNamed_selected_inferN (Γ := callΓ) (T := T) (n := 3) (rs := [])
    (funs := funs) (d := (funs[0]).2) rfl named12 children12 hc
    (.cons (.num 1) (.cons (.num 2) .nil)) rfl rfl rfl⟩

-- The operation evaluator preserves actual Source timeout, including its state.
example {E : Source.Env} {Δ : Source.RCtx} (G : Source.Glob E) (F : Source.Fr)
    (a b : Source.RExpr E Δ .bool) (st : Source.Locals E.layout Δ × Source.St E) :
    evalWrapE .add G F 0 a b none true st = (.error .timeout, st) :=
  evalWrapE_child_halt .add G F 0 a b none true st st .timeout rfl

end Solidity.Examples.Lowering.Total.SuccessfulExpr.Normalize
