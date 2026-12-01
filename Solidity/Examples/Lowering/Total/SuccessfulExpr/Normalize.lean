import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Normalize

/-! Concrete normalization and Source inference checks. These do not assert external EVM
agreement or value preservation of the producer's rational folding. -/
namespace Solidity.Examples.Lowering.Total.SuccessfulExpr.Normalize
open Source
open Solidity.Correctness.Lowering.Total
open Decode.SuccessfulExpr.Normalize CallSpellExt

private def Γ : Source.Ctx := { env := (Syn.unit .nil).env, scope := none, locals := [] }

private def rejectingRec (C : Contract) (rc : ElabRec C) : ElabRec C :=
  { rc with hoist := (fun _ => throw "child callback")
            hoistBinop := (fun _ _ _ => throw "binary callback") }

-- Whole rational folding must not replay the fractional child. All state is retained.
example (C : Contract) [FreshNames] (rc : ElabRec C) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) :
    hoistWith C (rejectingRec C rc)
      (.binop .mul (.binop .div (.num 1) (.num 2)) (.num 4)) sc st memo =
        .ok ((([], .num 2), st), memo) := by
  rw [foldConst_hoist_num C (rejectingRec C rc) rfl]
  rfl

-- A fractional whole is refused before either rejecting callback is consulted.
example (C : Contract) [FreshNames] (rc : ElabRec C) :
    hoistWith C (rejectingRec C rc) (.binop .div (.num 1) (.num 2)) =
      throw "a non-integral rational constant" :=
  foldConst_hoist_error C (rejectingRec C rc) rfl

-- Negative folded literals still traverse the actual unary child callback.
example (C : Contract) [FreshNames] (rc : ElabRec C) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) :
    hoistWith C (rejectingRec C rc) (.binop .sub (.num 1) (.num 3)) sc st memo =
      .error "child callback" := by
  rw [foldConst_hoist_neg C (rejectingRec C rc) rfl]
  rfl

-- Division by zero stays unfurled and reaches the ordinary binary callback.
example (C : Contract) [FreshNames] (rc : ElabRec C) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) :
    hoistWith C (rejectingRec C rc) (.binop .div (.num 1) (.num 0)) sc st memo =
      .error "binary callback" := rfl

-- Folding uses the complete rational expression, including fractional children.
example : (RawExpr.binop .mul (.binop .div (.num 1) (.num 2)) (.num 4)).foldConst = .ok (.num 2) := rfl
example : (RawExpr.binop .sub (.num 1) (.num 3)).foldConst = .ok (.unop .neg (.num 2)) := rfl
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

private def structTypes : List STy := [.bool]
private def structTypedArgs : TypedArgs structΓ structArgs structTypes :=
  ((TypedArgs.inferN 2 structΓ structArgs).get (by decide)).2
private def structTyped : Typed structΓ (.call (.ident "S") (.positional structArgs))
    (.struct .memory ⟨none, "S"⟩) := .structNew rfl rfl structTypedArgs rfl
private def structBuilt (mode : Decode.AnnotatedExpr.Mode) :
    Decode.AnnotatedExpr.Expr structΓ.env structΓ.tys (.struct .memory ⟨none, "S"⟩) :=
  ⟨structTyped.toR, Decode.AnnotatedExpr.Mode.node false (fun _ => mode)⟩
private def structFuns : List (Name × FunDecl) :=
  [("S", { params := [("a", .prim .bool)], body := [] })]

-- Join actual named production to the selected struct derivation and full member modes.
example (T : Decode.Tables) (mode : Decode.AnnotatedExpr.Mode) :
    (.named "S" ["a"] [.bool true] : RawExpr).orderNamed structFuns =
        .ok (.call "S" [.bool true]) ∧
      ExprX T [] (.call "S" [.bool true]) (.call (.ident "S") (.positional structArgs)) ∧
      Typed.inferN 3 structΓ (.call (.ident "S") (.positional structArgs)) =
        some ⟨.struct .memory ⟨none, "S"⟩, structTyped⟩ ∧
      (∀ path, (structBuilt mode).mode (0 :: path) = mode path) := by
  have h := orderNamed_struct_infer_eval (Γ := structΓ) (T := T) (R := [])
    (funs := structFuns) (f := "S") (g := "S") (ns := ["a"]) (args := [.bool true])
    (da := structTypedArgs) (n := 2) (fs := [("a", .bool)])
    rfl rfl rfl rfl rfl (.cons (.bool true) .nil) rfl rfl rfl rfl rfl mode false
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

-- Member conversion is a helper edge, with the original boolean expression at [0,0].
example (mode : Decode.AnnotatedExpr.Mode) :
    (structBuilt mode).at [0, 0] = some
      ⟨.bool, ⟨.bool true, mode.child 0⟩⟩ := rfl

-- All fields are evaluated and checked before the unchanged allocation action runs.
example (mode : Decode.AnnotatedExpr.Mode) (G : Glob structΓ.env) (F : Fr)
    (plan : FailureExecution.RuntimePlan) (known : Bool) :
    (structBuilt mode).eval G F 4 plan known =
      (do pure (.val (← allocRef (Data.struct
        (.cons (.val (.bool true)) .nil))))) := by
  cases known <;> rfl

-- The real helper timeout precedes allocation; named success cannot bypass it.
example (mode : Decode.AnnotatedExpr.Mode) (G : Glob structΓ.env) (F : Fr) :
    (structBuilt mode).eval G F 1 = EM.halt .timeout := rfl

-- Missing raw values pass the names guard and pad zero, which Source then refuses.
example : (.named "S" ["a"] [] : RawExpr).orderNamed structFuns =
    .ok (.call "S" [.num 0]) := rfl
#guard (Typed.inferN 3 structΓ (.call (.ident "S")
  (.positional (.cons (.lit (.num (.dec 0 0 0))) .nil)))).isNone

private def structEntry : CallSpelling :=
  ⟨"#struct", fun _ => some (.call (.ident "S") (.positional structArgs))⟩
-- A registry can generate a member while named selection omits an opaque raw payload.
example (T : Decode.Tables) (mode : Decode.AnnotatedExpr.Mode) :
    ∃ dt, (.named "#struct" [] [.binop .addW (.num 1) (.num 2)] : RawExpr).orderNamed
        [("#struct", { params := [], body := [] })] = .ok (.call "#struct" []) ∧
      ExprX T [structEntry] (.call "#struct" [])
        (.call (.ident "S") (.positional structArgs)) ∧
      Typed.inferN 3 structΓ (.call (.ident "S") (.positional structArgs)) =
        some ⟨.struct .memory ⟨none, "S"⟩, dt⟩ := by
  have h := orderNamed_claimed_struct_infer_eval (Γ := structΓ) (T := T) (R := [structEntry])
    (funs := [("#struct", { params := [], body := [] })]) (f := "#struct") (g := "#struct")
    (ns := []) (args := [.binop .addW (.num 1) (.num 2)]) (target := "S")
    (da := structTypedArgs) (n := 2) (fs := [("a", .bool)])
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl mode false
  exact ⟨_, h.1, h.2.1, h.2.2.1⟩

private def selectedStructRec (C : Contract) (rc : ElabRec C)
    (st' : ECtx × Nat) (memo' : CallMemo) (out : RawExpr) : ElabRec C :=
  { rc with hoist := fun
      | .call "S" [.bool true] => fun _ _ _ => .ok ((([], out), st'), memo')
      | _ => throw "unexpected selected struct callback" }

-- The real unresolved named-struct hoist uses C's field selection and preserves
-- the callback's actual output state/memo, rather than a declared-function surrogate.
example (C : Contract) [FreshNames] (rc : ElabRec C)
    (fields : (C.structFields "S").map Prod.fst = ["a"])
    (sc : ElabScope) (st st' : ECtx × Nat) (memo memo' : CallMemo)
    (T : Decode.Tables) (mode : Decode.AnnotatedExpr.Mode) :
    ∃ dt, hoistWith C (selectedStructRec C rc st' memo' (.call "S" [.bool true]))
        (.named "S" ["a"] [.bool true]) sc st memo =
          .ok ((([], .call "S" [.bool true]), st'), memo') ∧
      ExprX T [] (.call "S" [.bool true]) (.call (.ident "S") (.positional structArgs)) ∧
      Typed.inferN 3 structΓ (.call (.ident "S") (.positional structArgs)) =
        some ⟨.struct .memory ⟨none, "S"⟩, dt⟩ ∧
      (∀ path, (structBuilt mode).mode (0 :: path) = mode path) := by
  have h := named_struct_callback_infer_eval (Γ := structΓ) (T := T) (R := []) C
    (selectedStructRec C rc st' memo' (.call "S" [.bool true])) "S" ["a"] [.bool true]
    sc st st' memo memo' [] (.call "S" [.bool true]) (da := structTypedArgs) (n := 2)
    (fs := [("a", .bool)])
    (by rw [fields]; rfl) (by rw [fields]; rfl) (by rw [fields]; rfl)
    (by simp only [fields]; rfl) (.call "S" rfl (.cons (.bool true) .nil))
    rfl rfl rfl rfl rfl mode false
  exact ⟨_, h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

-- That same real callback may return a registered spelling with generated arguments.
example (C : Contract) [FreshNames] (rc : ElabRec C)
    (fields : (C.structFields "S").map Prod.fst = ["a"])
    (sc : ElabScope) (st st' : ECtx × Nat) (memo memo' : CallMemo)
    (T : Decode.Tables) (mode : Decode.AnnotatedExpr.Mode) :
    ∃ dt, hoistWith C (selectedStructRec C rc st' memo' (.call "#struct" []))
        (.named "S" ["a"] [.bool true]) sc st memo =
          .ok ((([], .call "#struct" []), st'), memo') ∧
      ExprX T [structEntry] (.call "#struct" [])
        (.call (.ident "S") (.positional structArgs)) ∧
      Typed.inferN 3 structΓ (.call (.ident "S") (.positional structArgs)) =
        some ⟨.struct .memory ⟨none, "S"⟩, dt⟩ := by
  have h := named_struct_callback_infer_eval (Γ := structΓ) (T := T) (R := [structEntry]) C
    (selectedStructRec C rc st' memo' (.call "#struct" [])) "S" ["a"] [.bool true]
    sc st st' memo memo' [] (.call "#struct" []) (da := structTypedArgs) (n := 2)
    (fs := [("a", .bool)])
    (by rw [fields]; rfl) (by rw [fields]; rfl) (by rw [fields]; rfl)
    (by simp only [fields]; rfl) (.claimed rfl rfl)
    rfl rfl rfl rfl rfl mode false
  exact ⟨_, h.1, h.2.1, h.2.2.1⟩

-- Even valid struct/name/effect guards do not suppress a callback's actual error.
example (C : Contract) [FreshNames] (rc : ElabRec C)
    (fields : (C.structFields "S").map Prod.fst = ["a"])
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    hoistWith C (rejectingRec C rc) (.named "S" ["a"] [.bool true]) sc st memo =
      .error "child callback" := by
  change (if ((C.structFields "S").map Prod.fst).isEmpty then throw _ else _ :
    ElabM (SProg C × RawExpr)) sc st memo = _
  simp only [fields]
  rfl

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

private def callΓ : Source.Ctx :=
  { Γ with scope := some "C", env := (Syn.unit (.cons (.contract false "C" .none .nil
      (.cons (.function (.ident "f")
        (.cons (.param (.elem (.int false 256 (by decide))) none (some "a"))
          (.cons (.param (.elem (.int false 256 (by decide))) none (some "b")) .nil))
        (some .internal) none .nil false none .nil (.some (.block .nil))) .nil)) .nil)).env }
private def nums12 : Syn (.list .expr) := .cons (Decode.num 1) (.cons (Decode.num 2) .nil)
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
-- Actual local children succeed before the wrapping subtraction.
example {E : Source.Env} (G : Source.Glob E) (F : Source.Fr) (s : Source.St E) :
    evalWrapE .sub G F 2 (.local .here) (.local .here) none true
      (.cons (one8 E.layout) .nil, s) = (.ok (.val (zero8 E.layout)), .cons (one8 E.layout) .nil, s) := by
  apply (evalWrapE_child_values .sub G F 2 _ _ none true _ _ (one8 E.layout) (.val (one8 E.layout)) ?_).trans rfl
  cases hp : G.pipeline <;> simp only [Source.evalPair, hp] <;> rfl

-- Modular normalization, real Source inference and refusal/shadow boundaries.
example (T : Decode.Tables) (R : Registry) :
    (.call "addmod" [.num 1,.num 2,.num 3] : RawExpr).orderNamed [] =
      .ok (.modular .addmod (.num 1) (.num 2) (.num 3)) :=
  (orderNamed_modular (T := T) (R := R) rfl rfl rfl rfl rfl (.num 1) (.num 2) (.num 3)).1
example : (.call "addmod" [] : RawExpr).orderNamed [] =
    .error "addmod takes three uint arguments" := rfl
example : ∃ d, Typed.inferN 5 Γ
    (.call (.ident "addmod") (.positional (.cons (Decode.num 1) (.cons (Decode.num 2) (.cons (Decode.num 3) .nil))))) =
      some ⟨.int Source.IntTy.u256, d⟩ := ⟨_, inferN_builtin (σs := [.rational (Source.Q.ofInt 1), .rational (Source.Q.ofInt 2), .rational (Source.Q.ofInt 3)]) rfl rfl rfl rfl⟩
example : Typed.inferN 5 Γ
    (.call (.ident "addmod") (.positional (.cons (Decode.num 1) (.cons (Decode.num 2) (.cons (Decode.num 0) .nil))))) = none := rfl
example : (.call "addmod" [] : RawExpr).orderNamed
    [("addmod", {params := [], body := []})] = .ok (.call "addmod" []) := rfl

-- Structural parents rebuild the actual recursively normalized children.
example (T : Decode.Tables) (R : Registry) :
    (.field (.name "x") "f" : RawExpr).orderNamed [] = .ok (.field (.name "x") "f") ∧
      ExprX T R (.field (.name "x") "f") (.member (.ident "x") "f") :=
  orderNamed_field rfl (.name "x")
example (T : Decode.Tables) (R : Registry) :
    (.index (.name "xs") (.call "addmod" [.num 1,.num 2,.num 3]) : RawExpr).orderNamed [] =
      .ok (.index (.name "xs") (.modular .addmod (.num 1) (.num 2) (.num 3))) ∧
      ExprX T R (.index (.name "xs") (.modular .addmod (.num 1) (.num 2) (.num 3)))
        (.index (.ident "xs") (.some (.call (.ident "addmod")
          (.positional (.cons (Decode.num 1) (.cons (Decode.num 2) (.cons (Decode.num 3) .nil))))))) :=
  orderNamed_index rfl rfl (.name "xs") (.modular .addmod (.num 1) (.num 2) (.num 3))
private def indexΓ : Source.Ctx := { Γ with locals := [("xs", .array .memory (.int IntTy.u256) none)] }
example : ∃ d, Typed.inferN 6 indexΓ
    (.index (.ident "xs") (.some (.call (.ident "addmod")
      (.positional (.cons (Decode.num 1) (.cons (Decode.num 2) (.cons (Decode.num 3) .nil))))))) =
      some ⟨.int IntTy.u256, d⟩ :=
  ⟨_, Decode.SuccessfulExpr.inferN_indexArray rfl
    (inferN_builtin (σs := [.rational (Q.ofInt 1), .rational (Q.ofInt 2), .rational (Q.ofInt 3)]) rfl rfl rfl rfl) rfl rfl⟩
example : Typed.inferN 6 indexΓ (.index (.ident "xs") (.some (.lit (.bool true)))) = none := rfl

-- Ordinary constructor families use actual child equations, including effects and tuples.
example (T : Decode.Tables) (R : Registry) :
    (.binop .add (.num 1) (.num 2) : RawExpr).orderNamed [] = .ok (.binop .add (.num 1) (.num 2)) ∧
      ExprX T R (.binop .add (.num 1) (.num 2)) (.addSub .add (Decode.num 1) (Decode.num 2)) :=
  orderNamed_binary rfl rfl rfl (.num 1) (.num 2)
example (T : Decode.Tables) (R : Registry) :
    (.unop .not (.bool true) : RawExpr).orderNamed [] = .ok (.unop .not (.bool true)) ∧
      ∃ t, ExprX T R (.unop .not (.bool true)) t := orderNamed_unary rfl (.bool true)
example (T : Decode.Tables) (R : Registry) :
    (.incDec .postInc (.name "x") : RawExpr).orderNamed [] = .ok (.incDec .postInc (.name "x")) ∧
      ∃ t, ExprX T R (.incDec .postInc (.name "x")) t := orderNamed_incDec rfl (.name "x")
example (T : Decode.Tables) (R : Registry) :
    (.ternary (.bool true) (.num 1) (.num 2) : RawExpr).orderNamed [] =
      .ok (.ternary (.bool true) (.num 1) (.num 2)) ∧
      ExprX T R (.ternary (.bool true) (.num 1) (.num 2)) (.cond (.lit (.bool true)) (Decode.num 1) (Decode.num 2)) :=
  orderNamed_ternary rfl rfl rfl (.bool true) (.num 1) (.num 2)
example (T : Decode.Tables) (R : Registry) :
    (.assign (.name "x") (.num 1) : RawExpr).orderNamed [] = .ok (.assign (.name "x") (.num 1)) ∧
      ExprX T R (.assign (.name "x") (.num 1)) (.assign .assign (.ident "x") (Decode.num 1)) :=
  orderNamed_assign rfl rfl (.name "x") (.num 1)
example (T : Decode.Tables) (R : Registry) :
    (.opAssign .add (.name "x") (.num 1) : RawExpr).orderNamed [] = .ok (.opAssign .add (.name "x") (.num 1)) ∧
      ExprX T R (.opAssign .add (.name "x") (.num 1)) (.assign .add (.ident "x") (Decode.num 1)) :=
  orderNamed_opAssign rfl rfl rfl (.name "x") (.num 1)
example (T : Decode.Tables) (R : Registry) :
    (.tuple [.num 1,.bool true] : RawExpr).orderNamed [] = .ok (.tuple [.num 1,.bool true]) ∧
      ExprX T R (.tuple [.num 1,.bool true]) (.tuple (.some (Decode.num 1)) (.cons (.some (.lit (.bool true))) .nil)) :=
  orderNamed_tuple rfl (.num 1) (.bool true) .nil
example : (.field (.call "addmod" []) "f" : RawExpr).orderNamed [] = .error "addmod takes three uint arguments" := rfl
example : (RawExpr.num 7).orderNamed [] = .ok (.num 7) := orderNamed_leaf True.intro
example : (RawExpr.call "f" []).orderNamed [] = .ok (.call "f" []) ∧
    ExprX Decode.tables1 claimedF (.call "f" []) (.lit (.bool true)) :=
  orderNamed_claimed_call rfl rfl rfl rfl
example (C : Contract) (T : Decode.Tables) (R : Registry) :
    (RawExpr.binop .addW (.num 1) (.num 2)).orderNamed [] = .ok (.binop .addW (.num 1) (.num 2)) ∧
      Nonempty (Decode.SuccessfulExpr.Input T R C (.binop .addW (.num 1) (.num 2)) (.addSub .add (Decode.num 1) (Decode.num 2))) :=
  orderNamed_wrapping C .add rfl rfl (.existing (.num 1)) (.existing (.num 2))
example (C : Contract) (T : Decode.Tables) (R : Registry) {U t} (lookup : T.typeName U = some t) :
    (RawExpr.newArr U (.num 3)).orderNamed [] = .ok (.newArr U (.num 3)) ∧
      Nonempty (Decode.SuccessfulExpr.Input T R C (.newArr U (.num 3)) (.call (.new t) (.positional (.cons (Decode.num 3) .nil)))) :=
  orderNamed_newArr C rfl lookup (.existing (.num 3))

private def arrayName : Syn .typeName := .array (.elem .bool) .none
private def arrayTables : Decode.Tables :=
  { Decode.tables1 with typeName := fun _ => some arrayName }
private def arraySize : Typed Γ (Decode.num 3) (.rational (Q.ofInt 3)) :=
  ((Typed.inferN 1 Γ (Decode.num 3)).get (by decide)).2
private def arrayTyped : Typed Γ (.call (.new arrayName)
    (.positional (.cons (Decode.num 3) .nil))) (.array .memory .bool none) :=
  .newArray rfl rfl arraySize rfl
private def arrayBuilt (mode : Decode.AnnotatedExpr.Mode) :
    Decode.AnnotatedExpr.Expr Γ.env Γ.tys (.array .memory .bool none) :=
  ⟨arrayTyped.toR, Decode.AnnotatedExpr.Mode.node true (fun _ => mode)⟩

-- A non-v1 type table joins actual allocation normalization, Source inference and size modes.
example (C : Contract) (R : Registry) (mode : Decode.AnnotatedExpr.Mode) :
    (.newArr (.array (.named "bool")) (.num 3) : RawExpr).orderNamed [] =
        .ok (.newArr (.array (.named "bool")) (.num 3)) ∧
      Nonempty (Decode.SuccessfulExpr.Input arrayTables R C
        (.newArr (.array (.named "bool")) (.num 3))
        (.call (.new arrayName) (.positional (.cons (Decode.num 3) .nil)))) ∧
      Typed.inferN 2 Γ (.call (.new arrayName) (.positional (.cons (Decode.num 3) .nil))) =
        some ⟨.array .memory .bool none, arrayTyped⟩ ∧
      (arrayBuilt mode).at [0] = some ⟨.rational (Q.ofInt 3), ⟨arraySize.toR, mode⟩⟩ := by
  have h := orderNamed_newArr_infer_eval (Γ := Γ) (T := arrayTables) (R := R) C
    (funs := []) (U := .array (.named "bool")) (raw := .num 3) (raw' := .num 3)
    (d := arraySize) (n := 1)
    rfl rfl (.existing (.num 3)) rfl rfl rfl rfl mode true
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

-- Successful evaluation keeps the real heap allocation rather than a pure reference claim.
example (mode : Decode.AnnotatedExpr.Mode) (G : Glob Γ.env) (F : Fr)
    (plan : FailureExecution.RuntimePlan) (known : Bool) :
    (arrayBuilt mode).eval G F 3 plan known =
      (do pure (.val (← allocRef (← EM.lift (newData (.array .memory .bool none) 3))))) := by
  cases known <;> rfl
example (mode : Decode.AnnotatedExpr.Mode) (G : Glob Γ.env) (F : Fr) :
    (arrayBuilt mode).eval G F 1 = EM.halt .timeout := rfl

private def largeSize : Typed Γ (Decode.num 18446744073709551616)
    (.rational (Q.ofInt 18446744073709551616)) :=
  ((Typed.inferN 1 Γ (Decode.num 18446744073709551616)).get (by decide)).2
private def largeArray : Decode.AnnotatedExpr.Expr Γ.env Γ.tys (.array .memory .bool none) :=
  ⟨(Typed.newArray (Γ := Γ) (t := arrayName) rfl rfl largeSize rfl).toR, fun _ => false⟩
-- A successfully inferred length at exactly 2^64 still panics before allocation.
example : (Typed.inferN 2 Γ (.call (.new arrayName)
    (.positional (.cons (Decode.num 18446744073709551616) .nil)))).isSome = true := rfl
example (G : Glob Γ.env) (F : Fr) :
    largeArray.eval G F 3 = EM.lift (panic .alloc) := rfl

-- Positional calls and pre-existing modular nodes take distinct producer root paths.
example (T : Decode.Tables) (R : Registry) (hc : R.claims "f" = false) :
    (RawExpr.call "f" [.num 1,.num 2]).orderNamed funs = .ok (.call "f" [.num 1,.num 2]) ∧
      ExprX T R (.call "f" [.num 1,.num 2]) (.call (.ident "f") (.positional nums12)) :=
  orderNamed_call rfl rfl hc (.cons (.num 1) (.cons (.num 2) .nil))
example (T : Decode.Tables) (R : Registry) :
    (RawExpr.modular .addmod (.num 1) (.num 2) (.num 3)).orderNamed [] =
      .ok (.modular .addmod (.num 1) (.num 2) (.num 3)) ∧
      ExprX T R (.modular .addmod (.num 1) (.num 2) (.num 3))
        (.call (.ident "addmod") (.positional (.cons (Decode.num 1) (.cons (Decode.num 2) (.cons (Decode.num 3) .nil))))) :=
  orderNamed_modular_node rfl rfl rfl (.num 1) (.num 2) (.num 3)


-- Ordinary parents retain nested wrapping carriers, not just their erased spellings.
example (C : Contract) (T : Decode.Tables) (R : Registry) :
    (RawExpr.field (.binop .addW (.num 1) (.num 2)) "f").orderNamed [] =
      .ok (.field (.binop .addW (.num 1) (.num 2)) "f") ∧
      Nonempty (Decode.SuccessfulExpr.Input T R C (.field (.binop .addW (.num 1) (.num 2)) "f")
        (.member (.addSub .add (Decode.num 1) (Decode.num 2)) "f")) :=
  orderNamed_input_field C rfl (.wrapping .add (.existing (.num 1)) (.existing (.num 2)))
example (C : Contract) (T : Decode.Tables) (R : Registry) :
    (RawExpr.index (.name "xs") (.binop .subW (.num 3) (.num 1))).orderNamed [] =
      .ok (.index (.name "xs") (.binop .subW (.num 3) (.num 1))) ∧
      Nonempty (Decode.SuccessfulExpr.Input T R C (.index (.name "xs") (.binop .subW (.num 3) (.num 1)))
        (.index (.ident "xs") (.some (.addSub .sub (Decode.num 3) (Decode.num 1))))) :=
  orderNamed_input_index C rfl rfl (.existing (.name "xs"))
    (.wrapping .sub (.existing (.num 3)) (.existing (.num 1)))
example (C : Contract) (T : Decode.Tables) (R : Registry) :
    (RawExpr.ternary (.bool true) (.binop .mulW (.num 2) (.num 3)) (.num 0)).orderNamed [] =
      .ok (.ternary (.bool true) (.binop .mulW (.num 2) (.num 3)) (.num 0)) ∧
      Nonempty (Decode.SuccessfulExpr.Input T R C (.ternary (.bool true) (.binop .mulW (.num 2) (.num 3)) (.num 0))
        (.cond (.lit (.bool true)) (.mulDivMod .mul (Decode.num 2) (Decode.num 3)) (Decode.num 0))) :=
  orderNamed_input_ternary C rfl rfl rfl (.existing (.bool true))
    (.wrapping .mul (.existing (.num 2)) (.existing (.num 3))) (.existing (.num 0))
example : (RawExpr.call "mulmod" [.incDec .postInc (.name "x")]).orderNamed [] =
    .error "mulmod takes three uint arguments" := orderNamed_step_error rfl


-- Carrier checks only: inference, writability and dynamic mode placement remain separate.
example (C : Contract) (T : Decode.Tables) (R : Registry) :
    Nonempty (Decode.SuccessfulExpr.Input T R C (.binop .add (.binop .mulW (.num 2) (.num 3)) (.num 1))
      (.addSub .add (.mulDivMod .mul (Decode.num 2) (Decode.num 3)) (Decode.num 1))) :=
  (orderNamed_input_binary (funs := []) (a := .binop .mulW (.num 2) (.num 3)) (b := .num 1) C rfl rfl rfl
    (.wrapping .mul (.existing (.num 2)) (.existing (.num 3))) (.existing (.num 1))).2
example (C : Contract) (T : Decode.Tables) (R : Registry) :
    ∃ t, Nonempty (Decode.SuccessfulExpr.Input T R C (.unop .toUint (.binop .addW (.num 1) (.num 2))) t) :=
  (orderNamed_input_unary (funs := []) (a := .binop .addW (.num 1) (.num 2)) C rfl
    (.wrapping .add (.existing (.num 1)) (.existing (.num 2)))).2
example (C : Contract) (T : Decode.Tables) (R : Registry) :
    ∃ t, Nonempty (Decode.SuccessfulExpr.Input T R C (.incDec .postInc (.index (.name "xs") (.binop .addW (.num 1) (.num 2)))) t) :=
  (orderNamed_input_incDec (funs := []) (a := .index (.name "xs") (.binop .addW (.num 1) (.num 2))) C rfl
    (.index (.existing (.name "xs")) (.wrapping .add (.existing (.num 1)) (.existing (.num 2))))).2
example (C : Contract) (T : Decode.Tables) (R : Registry) :
    Nonempty (Decode.SuccessfulExpr.Input T R C (.assign (.name "x") (.binop .subW (.num 3) (.num 1)))
      (.assign .assign (.ident "x") (.addSub .sub (Decode.num 3) (Decode.num 1)))) :=
  (orderNamed_input_assign (funs := []) (l := .name "x") (r := .binop .subW (.num 3) (.num 1)) C rfl rfl (.existing (.name "x"))
    (.wrapping .sub (.existing (.num 3)) (.existing (.num 1)))).2
example (C : Contract) (T : Decode.Tables) (R : Registry) :
    Nonempty (Decode.SuccessfulExpr.Input T R C (.opAssign .add (.name "x") (.binop .mulW (.num 2) (.num 3)))
      (.assign .add (.ident "x") (.mulDivMod .mul (Decode.num 2) (Decode.num 3)))) :=
  (orderNamed_input_opAssign (funs := []) (l := .name "x") (r := .binop .mulW (.num 2) (.num 3)) C rfl rfl rfl (.existing (.name "x"))
    (.wrapping .mul (.existing (.num 2)) (.existing (.num 3)))).2


example (C : Contract) (T : Decode.Tables) (R : Registry) :
    Nonempty (Decode.SuccessfulExpr.Input T R C (.modular .addmod (.binop .addW (.num 1) (.num 2)) (.num 3) (.num 7))
      (.call (.ident "addmod") (.positional (.cons (.addSub .add (Decode.num 1) (Decode.num 2))
        (.cons (Decode.num 3) (.cons (Decode.num 7) .nil)))))) :=
  (orderNamed_input_modular (funs := []) (a := .binop .addW (.num 1) (.num 2)) (b := .num 3) (k := .num 7) C rfl rfl rfl
    (.wrapping .add (.existing (.num 1)) (.existing (.num 2))) (.existing (.num 3)) (.existing (.num 7))).2


-- Call/tuple tails retain their whole carriers, rather than only erased spellings.
example (C : Contract) (T : Decode.Tables) (R : Registry) (hc : R.claims "f" = false) :
    Nonempty (Decode.SuccessfulExpr.Input T R C (.call "f" [.binop .addW (.num 1) (.num 2)])
      (.call (.ident "f") (.positional (.cons (.addSub .add (Decode.num 1) (Decode.num 2)) .nil)))) := by
  let pairs : List (RawExpr × Syn .expr) :=
    [(.binop .addW (.num 1) (.num 2), .addSub .add (Decode.num 1) (Decode.num 2))]
  exact (orderNamed_input_call (funs := []) (args := [.binop .addW (.num 1) (.num 2)]) C pairs
    rfl rfl hc (fun i => Fin.cases (.wrapping .add (.existing (.num 1)) (.existing (.num 2)))
      (fun j => Fin.elim0 j) i)).2
example (C : Contract) (T : Decode.Tables) (R : Registry) :
    Nonempty (Decode.SuccessfulExpr.Input T R C (.tuple [.num 1, .bool true, .binop .subW (.num 3) (.num 1)])
      (.tuple (.some (Decode.num 1)) (.cons (.some (.lit (.bool true)))
        (.cons (.some (.addSub .sub (Decode.num 3) (Decode.num 1))) .nil)))) := by
  let pairs : List (RawExpr × Syn .expr) :=
    [(.binop .subW (.num 3) (.num 1), .addSub .sub (Decode.num 3) (Decode.num 1))]
  exact (orderNamed_input_tuple (funs := [])
    (args := [.num 1, .bool true, .binop .subW (.num 3) (.num 1)]) C pairs rfl
    (.existing (.num 1)) (.existing (.bool true))
    (fun i => Fin.cases (.wrapping .sub (.existing (.num 3)) (.existing (.num 1)))
      (fun j => Fin.elim0 j) i)).2
example (C : Contract) (T : Decode.Tables) (R : Registry) :
    Nonempty (Decode.SuccessfulExpr.Input T R C (.modular .addmod (.binop .addW (.num 1) (.num 2)) (.num 3) (.num 7))
      (.call (.ident "addmod") (.positional (.cons (.addSub .add (Decode.num 1) (Decode.num 2))
        (.cons (Decode.num 3) (.cons (Decode.num 7) .nil)))))) :=
  (orderNamed_input_modular_call (funs := []) (f := "addmod")
    (a := .binop .addW (.num 1) (.num 2)) (b := .num 3) (k := .num 7) C rfl rfl rfl rfl rfl
    (.wrapping .add (.existing (.num 1)) (.existing (.num 2))) (.existing (.num 3)) (.existing (.num 7))).2

-- The actual whole rational fold has a typed constant computation for every annotation.
example (T : Decode.Tables) (R : Registry) :
    ∃ t q, ∃ d : Typed Γ t (.rational q), ExprX T R (.num 2) t ∧
      (∀ n, Typed.inferN (n + 1) Γ t = some ⟨.rational q, d⟩) ∧
      (∀ (mode : Decode.AnnotatedExpr.Mode) (G : Source.Glob Γ.env) (F : Source.Fr) (n : Nat)
        (plan : Source.FailureExecution.RuntimePlan) (known : Bool),
        (Decode.AnnotatedExpr.Expr.mk d.toR mode).eval G F (n + 1) plan known = pure (.const q)) := by
  rcases foldConst_annotated_literal (T := T) (R := R) (Γ := Γ)
    (e := .binop .mul (.binop .div (.num 1) (.num 2)) (.num 4)) rfl with same | literal
  · cases same
  · exact literal
example (mode : Decode.AnnotatedExpr.Mode) (G : Source.Glob Γ.env) (F : Source.Fr)
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool) :
    (Decode.AnnotatedExpr.Expr.mk (.const (Q.ofInt 2)) mode :
      Decode.AnnotatedExpr.Expr Γ.env Γ.tys (.rational (Q.ofInt 2))).eval G F 0 plan known =
        Source.EM.halt .timeout := rfl


-- This is a local callback contract: the real selected call, state and memo are tested.
example (C : Contract) [FreshNames] (rc : ElabRec C) (T : Decode.Tables) (R : Registry)
    (hC : (C.structFields "S").map (·.1) = ["a", "b"])
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (mode : Decode.AnnotatedExpr.Mode) (G : Source.Glob Γ.env) (F : Source.Fr)
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool) :
    ∃ t, ∃ d : Typed Γ t .bool, Nonempty (Decode.SuccessfulExpr.Input T R C (.bool true) t) ∧
      Typed.inferN 1 Γ t = some ⟨.bool, d⟩ ∧
      (Decode.AnnotatedExpr.Expr.mk d.toR mode).eval G F 1 plan known = pure (.val (.bool true)) := by
  let rc' := { rc with hoist := fun
    | .call "S" [.num 1, .num 2] => pure ([], .bool true)
    | _ => throw "unexpected ordered call" }
  have run : hoistWith C rc' (.named "S" ["b", "a"] [.num 2, .num 1]) sc st memo =
      .ok ((([], .bool true), st), memo) := by
    apply (Decode.SuccessfulExpr.named_run C rc' _ _ _ _ _ _ _ _ _).mpr
    simp only [hC]
    exact ⟨rfl, rfl, by simp [RawExpr.hasIncDec, RawExpr.any], rfl⟩
  apply named_annotated_eval C rc' _ _ _ 1 sc st st memo memo ([], .bool true)
    mode G F 1 plan known _ run
  intro p st₁ m₁ hp
  simp only [hC] at hp
  cases hp
  refine ⟨_, .bool true, ⟨.existing (.bool true)⟩, rfl, ?_⟩
  cases known <;> rfl

-- These constructors consume only the lower annotated API; no proof-module
-- dependency on RegisteredAnnotation is introduced, including after M1.
private def byteSyntax (k : Nat) : Syn .expr :=
  .call (.elemType (.int false 8 (by decide)) (by decide)) (.positional (.cons (Decode.num k) .nil))
private def byteEntry : CallSpelling := ⟨"byte", fun
  | [.num k] => some (byteSyntax k)
  | _ => none⟩
private def d255 : Typed Γ (byteSyntax 255) (.int IntTy.u8) :=
  ((Typed.inferN 4 Γ (byteSyntax 255)).get (by rfl)).2
private def d1 : Typed Γ (byteSyntax 1) (.int IntTy.u8) :=
  ((Typed.inferN 4 Γ (byteSyntax 1)).get (by rfl)).2
private theorem common8 : STy.common? Γ.isBase Γ.mapFree (.int IntTy.u8) (.int IntTy.u8) =
    some (.int IntTy.u8) := rfl
private def wrappingBytes : Decode.AnnotatedExpr.Expr Γ.env Γ.tys (.int IntTy.u8) :=
  Decode.AnnotatedExpr.Expr.binary .add false
    ((⟨d255.toR, fun _ => true⟩ : Decode.AnnotatedExpr.Expr Γ.env Γ.tys _).convert true (common?_left common8))
    ((⟨d1.toR, fun _ => false⟩ : Decode.AnnotatedExpr.Expr Γ.env Γ.tys _).convert true (common?_right common8))

-- Actual registered child spellings and actual child inferN produce the parent.
example (C : Contract) (T : Decode.Tables) :
    ∃ dt : Typed Γ (.addSub .add (byteSyntax 255) (byteSyntax 1)) (.int IntTy.u8),
      Typed.inferN 5 Γ (.addSub .add (byteSyntax 255) (byteSyntax 1)) = some ⟨_, dt⟩ ∧
      wrappingBytes.erase = dt.toR ∧ wrappingBytes.mode [] = false ∧
      (∀ path, wrappingBytes.mode (0 :: 0 :: path) = true) ∧
      (∀ path, wrappingBytes.mode (1 :: 0 :: path) = false) := by
  have h := orderNamed_wrapping_arith (Γ := Γ) (T := T) (R := [byteEntry]) C .add
    (funs := []) (a := .call "byte" [.num 255]) (b := .call "byte" [.num 1])
    (da := d255) (db := d1) (n := 4) rfl rfl
    (.existing (.claimed rfl rfl)) (.existing (.claimed rfl rfl))
    rfl rfl rfl rfl common8 rfl rfl (fun _ => true) (fun _ => false) true
  exact ⟨_, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

private def boolAssignΓ : Source.Ctx := { Γ with locals := [("x", .bool)] }
private def boolAssignLoc : Source.LVal boolAssignΓ (.ident "x") .bool :=
  ((Source.LVal.inferN 3 boolAssignΓ (.ident "x")).get (by decide)).2
private def boolAssignRhs : Typed boolAssignΓ (.lit (.bool true)) .bool :=
  ((Typed.inferN 3 boolAssignΓ (.lit (.bool true))).get (by decide)).2
private def boolAssigned : Typed boolAssignΓ (.assign .assign (.ident "x") (.lit (.bool true))) .bool :=
  .assign boolAssignLoc boolAssignRhs rfl rfl
private def boolAssignBuilt (locationMode valueMode : Decode.AnnotatedExpr.Mode) :
    Decode.AnnotatedExpr.Expr boolAssignΓ.env boolAssignΓ.tys .bool :=
  Decode.AnnotatedExpr.Expr.assign false ⟨boolAssignLoc.toR, locationMode⟩
    ((⟨boolAssignRhs.toR, valueMode⟩ : Decode.AnnotatedExpr.Expr boolAssignΓ.env boolAssignΓ.tys .bool).convert false (.inl rfl))

-- Independent normalized carriers and actual immediate inference construct the real assignment.
example (C : Contract) (T : Decode.Tables) (R : Registry)
    (locationMode valueMode : Decode.AnnotatedExpr.Mode) :
    (.assign (.name "x") (.bool true) : RawExpr).orderNamed [] =
        .ok (.assign (.name "x") (.bool true)) ∧
      Nonempty (Decode.SuccessfulExpr.Input T R C (.assign (.name "x") (.bool true))
        (.assign .assign (.ident "x") (.lit (.bool true)))) ∧
      Typed.inferN 4 boolAssignΓ (.assign .assign (.ident "x") (.lit (.bool true))) =
        some ⟨.bool, boolAssigned⟩ ∧
      (boolAssignBuilt locationMode valueMode).erase = boolAssigned.toR ∧
      (boolAssignBuilt locationMode valueMode).at [1, 0] =
        some ⟨.bool, ⟨boolAssignRhs.toR, valueMode⟩⟩ := by
  have h := orderNamed_assign_infer_eval (Γ := boolAssignΓ) (T := T) (R := R) C
    (funs := []) (l := .name "x") (r := .bool true)
    (lhs := boolAssignLoc) (rhs := boolAssignRhs) (n := 3)
    rfl rfl (.existing (.name "x")) (.existing (.bool true))
    rfl rfl rfl rfl locationMode valueMode false
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2.1⟩

-- Full computation retains the actual local write and result; this is not just a value check.
example (locationMode valueMode : Decode.AnnotatedExpr.Mode)
    (G : Glob boolAssignΓ.env) (F : Fr) :
    (boolAssignBuilt locationMode valueMode).eval G F 4 = (do
      Source.writeLoc {F with checked := false} 3 (.local .here) (.bool true)
      pure (.val (.bool true))) := by
  rw [boolAssignBuilt, Decode.AnnotatedExpr.Expr.eval_assign]
  rfl

-- The RHS helper's zero horizon fails before resolving or writing the local.
example (locationMode valueMode : Decode.AnnotatedExpr.Mode)
    (G : Glob boolAssignΓ.env) (F : Fr) :
    (boolAssignBuilt locationMode valueMode).eval G F 1 = EM.halt .timeout := rfl

-- Raw normalization success does not erase the actual implicit-conversion refusal.
example : (.assign (.name "x") (.num 1) : RawExpr).orderNamed [] =
    .ok (.assign (.name "x") (.num 1)) := rfl
#guard (Typed.inferN 4 boolAssignΓ (.assign .assign (.ident "x") (Decode.num 1))).isNone

private def normalizedCopyΓ : Source.Ctx := {Γ with locals :=
  [("xs", .array .storage (.array .storage (.int IntTy.u256) none) none),
   ("ys", .array .memory (.int IntTy.u256) none)]}
private def normalizedCopyTarget : Syn .expr := .index (.ident "xs") (.some (Decode.num 1))
private def normalizedCopyLoc : Source.LVal normalizedCopyΓ normalizedCopyTarget
    (.array .storage (.int IntTy.u256) none) :=
  ((Source.LVal.inferN 3 normalizedCopyΓ normalizedCopyTarget).get (by rfl)).2
private def normalizedCopyRhs : Typed normalizedCopyΓ (.ident "ys")
    (.array .memory (.int IntTy.u256) none) :=
  ((Typed.inferN 3 normalizedCopyΓ (.ident "ys")).get (by rfl)).2
private def normalizedCopyTyped : Typed normalizedCopyΓ
    (.assign .assign normalizedCopyTarget (.ident "ys")) (.array .storage (.int IntTy.u256) none) :=
  .assignCopy normalizedCopyLoc normalizedCopyRhs rfl rfl
private def normalizedCopyBuilt (lm vm : Decode.AnnotatedExpr.Mode) :=
  Decode.AnnotatedExpr.Expr.assignCopy false ⟨normalizedCopyLoc.toR, lm⟩
    ⟨normalizedCopyRhs.toR, vm⟩ (by rfl)

-- Actual normalized copy selects the failed-implicit-conversion branch and keeps
-- the memory-array RHS type, without inventing a conversion expression.
example (C : Contract) (T : Decode.Tables) (R : Registry) (lm vm : Decode.AnnotatedExpr.Mode) :
    ∃ dt, (.assign (.index (.name "xs") (.num 1)) (.name "ys") : RawExpr).orderNamed [] =
        .ok (.assign (.index (.name "xs") (.num 1)) (.name "ys")) ∧
      Typed.inferN 4 normalizedCopyΓ (.assign .assign normalizedCopyTarget (.ident "ys")) =
        some ⟨.array .storage (.int IntTy.u256) none, dt⟩ ∧
      (normalizedCopyBuilt lm vm).erase = dt.toR ∧
      (normalizedCopyBuilt lm vm).at [1] = some
        ⟨.array .memory (.int IntTy.u256) none, ⟨normalizedCopyRhs.toR, vm⟩⟩ := by
  have h := orderNamed_assignCopy_infer_eval (Γ := normalizedCopyΓ) (T := T) (R := R) C
    (funs := []) (l := .index (.name "xs") (.num 1)) (r := .name "ys")
    (lhs := normalizedCopyLoc) (rhs := normalizedCopyRhs) (n := 3)
    rfl rfl (.existing (.index (.name "xs") (.num 1))) (.existing (.name "ys"))
    rfl rfl rfl rfl rfl lm vm false
  exact ⟨_, h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1⟩
example (lm vm : Decode.AnnotatedExpr.Mode) (G : Glob normalizedCopyΓ.env) (F : Fr) :
    (normalizedCopyBuilt lm vm).eval G F 1 = EM.halt .timeout := rfl

private def normalizedCompoundΓ : Source.Ctx := {Γ with locals := [("x", .int IntTy.u8)]}
private def normalizedCompoundLoc : Source.LVal normalizedCompoundΓ (.ident "x") (.int IntTy.u8) :=
  ((Source.LVal.inferN 2 normalizedCompoundΓ (.ident "x")).get (by rfl)).2
private def normalizedCompoundRhs : Typed normalizedCompoundΓ (Decode.num 0) (.rational (Q.ofInt 0)) :=
  ((Typed.inferN 2 normalizedCompoundΓ (Decode.num 0)).get (by rfl)).2
private def normalizedCompoundTyped : Typed normalizedCompoundΓ
    (.assign .div (.ident "x") (Decode.num 0)) (.int IntTy.u8) :=
  .compound normalizedCompoundLoc normalizedCompoundRhs rfl
private def normalizedCompoundBuilt (lm vm : Decode.AnnotatedExpr.Mode) :=
  Decode.AnnotatedExpr.Expr.compound .div false ⟨normalizedCompoundLoc.toR, lm⟩
    ⟨normalizedCompoundRhs.toR, vm⟩ (by rfl)

-- Actual inference admits this compound division; its original RHS remains rational zero.
example (C : Contract) (T : Decode.Tables) (R : Registry) (lm vm : Decode.AnnotatedExpr.Mode) :
    ∃ dt, (.opAssign .div (.name "x") (.num 0) : RawExpr).orderNamed [] =
        .ok (.opAssign .div (.name "x") (.num 0)) ∧
      Typed.inferN 3 normalizedCompoundΓ (.assign .div (.ident "x") (Decode.num 0)) =
        some ⟨.int IntTy.u8, dt⟩ ∧
      (normalizedCompoundBuilt lm vm).erase = dt.toR ∧
      (normalizedCompoundBuilt lm vm).at [1] = some
        ⟨.rational (Q.ofInt 0), ⟨normalizedCompoundRhs.toR, vm⟩⟩ := by
  have h := orderNamed_compound_infer_eval (Γ := normalizedCompoundΓ) (T := T) (R := R) C
    (funs := []) (op := .div) (l := .name "x") (r := .num 0)
    (lhs := normalizedCompoundLoc) (rhs := normalizedCompoundRhs) (n := 2)
    rfl rfl rfl (.existing (.name "x")) (.existing (.num 0)) rfl rfl rfl lm vm false
  exact ⟨_, h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1⟩

-- The actual compound kernel retains the local read, arithmetic failure and write sequencing.
example (lm vm : Decode.AnnotatedExpr.Mode) (G : Glob normalizedCompoundΓ.env) (F : Fr) :
    (normalizedCompoundBuilt lm vm).eval G F 4 = (do
      let old ← Source.readLoc {F with checked := false} (.local .here)
      let new ← EM.lift (Source.binVal false .div old (intWrap IntTy.u8 0))
      Source.writeLoc {F with checked := false} 3 (.local .here) new
      pure (.val new)) := by
  rw [normalizedCompoundBuilt, Decode.AnnotatedExpr.Expr.eval_compound]
  rfl
example (lm vm : Decode.AnnotatedExpr.Mode) (G : Glob normalizedCompoundΓ.env) (F : Fr) :
    (normalizedCompoundBuilt lm vm).eval G F 1 = EM.halt .timeout := rfl
example : Source.binVal (D := Γ.env.layout) false .div (intWrap IntTy.u8 5) (intWrap IntTy.u8 0) =
    Source.panic .divZero := rfl
-- Frozen decoding still refuses wrapping compound syntax; normalization alone does not admit it.
#guard Decode.assignOp .addW = none

private def normalizedUpdateBuilt (op : IncDec) (mode : Decode.AnnotatedExpr.Mode) :=
  Decode.AnnotatedExpr.Expr.incDec op.isIncrement op.isPre true ⟨normalizedCompoundLoc.toR, mode⟩

-- All four actual raw tags normalize to their canonical inferred Source update,
-- retaining the original lvalue helper and its entire mode subtree.
example (C : Contract) (T : Decode.Tables) (R : Registry) (op : IncDec)
    (mode : Decode.AnnotatedExpr.Mode) :
    ∃ dt : Typed normalizedCompoundΓ (updateSpelling op (.ident "x")) (.int IntTy.u8),
      (.incDec op (.name "x") : RawExpr).orderNamed [] = .ok (.incDec op (.name "x")) ∧
      Nonempty (Decode.SuccessfulExpr.Input T R C (.incDec op (.name "x"))
        (updateSpelling op (.ident "x"))) ∧
      Typed.inferN 3 normalizedCompoundΓ (updateSpelling op (.ident "x")) = some ⟨_, dt⟩ ∧
      (normalizedUpdateBuilt op mode).erase = dt.toR ∧
      (normalizedUpdateBuilt op mode).mode.child 0 = mode := by
  have h := orderNamed_update_infer_eval (Γ := normalizedCompoundΓ) (T := T) (R := R) C op
    (funs := []) (a := .name "x") (lhs := normalizedCompoundLoc) (n := 2)
    rfl (.existing (.name "x")) rfl rfl mode true
  rcases h with ⟨run, carrier, dt, inferred, resolved, _, modes, _⟩
  exact ⟨dt, run, carrier, inferred, resolved, modes⟩

-- Prefix/postfix have identical writes and deliberately different results.
-- The arbitrary remaining machine state is retained under either pipeline.
example (op : IncDec) (mode : Decode.AnnotatedExpr.Mode)
    (G : Glob normalizedCompoundΓ.env) (F : Fr) (state : Source.St normalizedCompoundΓ.env) :
    let next : Int := if op.isIncrement then 8 else 6
    let result : Int := if op.isPre then next else 7
    ((normalizedUpdateBuilt op mode).eval G F 2).run
      (.cons (intWrap IntTy.u8 7) .nil, state) =
      (.ok (.val (intWrap IntTy.u8 result)), (.cons (intWrap IntTy.u8 next) .nil, state)) := by
  cases op <;> rfl

-- Checked arithmetic fails before either prefix/postfix write, preserving all state.
example (pre : Bool) (mode : Decode.AnnotatedExpr.Mode)
    (G : Glob normalizedCompoundΓ.env) (F : Fr) (state : Source.St normalizedCompoundΓ.env) :
    ((normalizedUpdateBuilt (if pre then .preInc else .postInc) mode).eval G F 2).run
      (.cons (intWrap IntTy.u8 255) .nil, state) =
      (.error (.revert (panicData .arithmetic)), (.cons (intWrap IntTy.u8 255) .nil, state)) := by
  cases pre <;> rfl
example (pre : Bool) (mode : Decode.AnnotatedExpr.Mode)
    (G : Glob normalizedCompoundΓ.env) (F : Fr) (state : Source.St normalizedCompoundΓ.env) :
    ((normalizedUpdateBuilt (if pre then .preDec else .postDec) mode).eval G F 2).run
      (.cons (intWrap IntTy.u8 0) .nil, state) =
      (.error (.revert (panicData .arithmetic)), (.cons (intWrap IntTy.u8 0) .nil, state)) := by
  cases pre <;> rfl
example (op : IncDec) (mode : Decode.AnnotatedExpr.Mode) (G : Glob normalizedCompoundΓ.env) (F : Fr) :
    (normalizedUpdateBuilt op mode).eval G F 1 = EM.halt .timeout := rfl

-- Successful lvalue inference alone does not bypass the numeric guard.
example (op : IncDec) :
    (Typed.inferN 3 boolAssignΓ (updateSpelling op (.ident "x"))).isNone = true := by
  cases op <;> rfl
-- Generic resolved annotations never grant admission to forbidden unchecked raw syntax.
example (op : IncDec) : (RawExpr.incDec op (.name "x")).uncheck =
    .error "`++` or `−−` inside an expression in `unchecked`" := by
  cases op <;> rfl

private def normalizedDeleteEntry : CallSpelling :=
  ⟨"#delete", fun _ => some (.unaryPrefix .delete (.ident "x"))⟩
private def normalizedDeletePayload : List RawExpr := [.tuple [.num 1, .bool true]]
private def normalizedDeleteTyped : Typed normalizedCompoundΓ
    (.unaryPrefix .delete (.ident "x")) (.tuple []) :=
  .delete normalizedCompoundLoc rfl rfl
private def normalizedDeleteBuilt (mode : Decode.AnnotatedExpr.Mode) :
    Decode.AnnotatedExpr.Expr normalizedCompoundΓ.env normalizedCompoundΓ.tys (.tuple []) :=
  ⟨normalizedDeleteTyped.toR, Decode.AnnotatedExpr.Mode.node true (fun _ => mode)⟩

-- A registered normalized parent may ignore raw data and generate its location;
-- actual Source lvalue inference and refusal guards still derive the chosen deletion.
example (T : Decode.Tables) (mode : Decode.AnnotatedExpr.Mode) :
    ∃ dt, (.call "#delete" normalizedDeletePayload : RawExpr).orderNamed [] =
        .ok (.call "#delete" normalizedDeletePayload) ∧
      ExprX T [normalizedDeleteEntry] (.call "#delete" normalizedDeletePayload)
        (.unaryPrefix .delete (.ident "x")) ∧
      Typed.inferN 3 normalizedCompoundΓ (.unaryPrefix .delete (.ident "x")) =
        some ⟨.tuple [], dt⟩ ∧
      (normalizedDeleteBuilt mode).mode.child 0 = mode := by
  have h := orderNamed_claimed_delete_infer_eval (Γ := normalizedCompoundΓ) (T := T)
    (R := [normalizedDeleteEntry]) (funs := []) (f := "#delete")
    (args := normalizedDeletePayload) (lhs := normalizedCompoundLoc) (n := 2)
    rfl rfl rfl rfl rfl rfl rfl mode true
  exact ⟨_, h.1, h.2.1, h.2.2.1, h.2.2.2.2.1⟩

-- Actual local deletion writes zero and returns unit, retaining arbitrary remaining state.
example (mode : Decode.AnnotatedExpr.Mode) (G : Glob normalizedCompoundΓ.env) (F : Fr)
    (state : Source.St normalizedCompoundΓ.env) :
    ((normalizedDeleteBuilt mode).eval G F 2).run (.cons (intWrap IntTy.u8 7) .nil, state) =
      (.ok RVal.unit, (.cons (intWrap IntTy.u8 0) .nil, state)) := rfl
example (mode : Decode.AnnotatedExpr.Mode) (G : Glob normalizedCompoundΓ.env) (F : Fr) :
    (normalizedDeleteBuilt mode).eval G F 1 = EM.halt .timeout := rfl

-- A registered parent's success cannot bypass refusal while normalizing its raw data.
example : (.call "#delete" [.call "addmod" []] : RawExpr).orderNamed [] =
    .error "addmod takes three uint arguments" := rfl

private def deleteMappingΓ : Source.Ctx :=
  { Γ with locals := [("x", .mapping (.int IntTy.u256) (.int IntTy.u8))] }
private def deleteStorageΓ : Source.Ctx :=
  { Γ with locals := [("x", .array .storage (.int IntTy.u8) none)] }
private def deleteCalldataΓ : Source.Ctx :=
  { Γ with locals := [("x", .array .calldata (.int IntTy.u8) none)] }
-- Lvalue lookup succeeds, while the actual independent deletion guards refuse.
example : (Source.LVal.inferN 2 deleteMappingΓ (.ident "x")).isSome = true := rfl
example : (Source.LVal.inferN 2 deleteStorageΓ (.ident "x")).isSome = true := rfl
example : (Source.LVal.inferN 2 deleteCalldataΓ (.ident "x")).isSome = true := rfl
#guard (Typed.inferN 3 deleteMappingΓ (.unaryPrefix .delete (.ident "x"))).isNone
#guard (Typed.inferN 3 deleteStorageΓ (.unaryPrefix .delete (.ident "x"))).isNone
#guard (Typed.inferN 3 deleteCalldataΓ (.unaryPrefix .delete (.ident "x"))).isNone

-- Both pipelines evaluate that constructed unchecked parent to uint8 zero.
example (G : Glob Γ.env) (F : Fr) : wrappingBytes.eval G F 6 =
    pure (.val (intWrap IntTy.u8 0)) := by
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩
  cases pipeline <;> rfl

-- Constant collapse retains the wrapping carrier but needs no child typing.
example (C : Contract) (T : Decode.Tables) (R : Registry) :
    ∃ dt : Typed Γ (.addSub .add (Decode.num 1) (Decode.num 2)) (.rational (Q.ofInt 3)),
      Typed.inferN 1 Γ (.addSub .add (Decode.num 1) (Decode.num 2)) = some ⟨_, dt⟩ ∧
      (∀ (mode : Decode.AnnotatedExpr.Mode) (G : Glob Γ.env) (F : Fr) (fuel : Nat)
        (plan : FailureExecution.RuntimePlan) (known : Bool),
        (Decode.AnnotatedExpr.Expr.mk dt.toR mode).eval G F (fuel + 1) plan known =
          pure (.const (Q.ofInt 3))) := by
  obtain ⟨dt, _, _, infer, _, evaluate⟩ := orderNamed_wrapping_const
    (Γ := Γ) (T := T) (R := R) C .add (funs := [])
    (a := .num 1) (b := .num 2) rfl rfl (.existing (.num 1)) (.existing (.num 2)) rfl
  exact ⟨dt, infer 0, evaluate⟩

private def d2 : Typed Γ (byteSyntax 2) (.int IntTy.u8) :=
  ((Typed.inferN 4 Γ (byteSyntax 2)).get (by rfl)).2
private def d8 : Typed Γ (Decode.num 8) (.rational (Q.ofInt 8)) := .const rfl rfl rfl
private def wrappingPower : Decode.AnnotatedExpr.Expr Γ.env Γ.tys (.int IntTy.u8) :=
  Decode.AnnotatedExpr.Expr.shiftLike .exp false
    ((⟨d2.toR, fun _ => true⟩ : Decode.AnnotatedExpr.Expr Γ.env Γ.tys _).convert true shiftTy_conv)
    ⟨d8.toR, fun _ => false⟩ (by rfl)

-- Power uses the actual inferred base conversion and unconverted amount.
example (C : Contract) (T : Decode.Tables) :
    ∃ dt : Typed Γ (.exp (byteSyntax 2) (Decode.num 8)) (.int IntTy.u8),
      Typed.inferN 5 Γ (.exp (byteSyntax 2) (Decode.num 8)) = some ⟨_, dt⟩ ∧
      wrappingPower.erase = dt.toR ∧ wrappingPower.mode [] = false ∧
      (∀ path, wrappingPower.mode (0 :: 0 :: path) = true) ∧
      (∀ path, wrappingPower.mode (1 :: path) = false) := by
  have h := orderNamed_wrapping_pow (Γ := Γ) (T := T) (R := [byteEntry]) C
    (funs := []) (a := .call "byte" [.num 2]) (b := .num 8)
    (da := d2) (db := d8) (n := 4) rfl rfl
    (.existing (.claimed rfl rfl)) (.existing (.num 8))
    rfl rfl rfl rfl rfl rfl (fun _ => true) (fun _ => false) true
  exact ⟨_, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

example (G : Glob Γ.env) (F : Fr) : wrappingPower.eval G F 6 =
    pure (.val (intWrap IntTy.u8 0)) := by
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩
  cases pipeline <;> rfl

-- Changing only this constructed parent's mode exposes the checked overflow.
example (G : Glob Γ.env) (F : Fr) :
    ({ wrappingPower with mode := fun path => if path.isEmpty then true else wrappingPower.mode path }).eval G F 6 =
      EM.lift (panic .arithmetic) := by
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩
  cases pipeline <;> rfl

private def dSub : Typed Γ (.addSub .sub (byteSyntax 1) (byteSyntax 255)) (.int IntTy.u8) :=
  ((Typed.inferN 4 Γ (.addSub .sub (byteSyntax 1) (byteSyntax 255))).get (by rfl)).2
private def checkedChild : Decode.AnnotatedExpr.Expr Γ.env Γ.tys (.int IntTy.u8) :=
  Decode.AnnotatedExpr.Expr.binary .add false
    ((⟨d255.toR, fun _ => true⟩ : Decode.AnnotatedExpr.Expr Γ.env Γ.tys _).convert true (common?_left common8))
    ((⟨dSub.toR, fun _ => true⟩ : Decode.AnnotatedExpr.Expr Γ.env Γ.tys _).convert true (common?_right common8))

-- The unchecked parent cannot suppress a checked arithmetic child.
example (C : Contract) (T : Decode.Tables) :
    ∃ dt, Typed.inferN 5 Γ (.addSub .add (byteSyntax 255)
        (.addSub .sub (byteSyntax 1) (byteSyntax 255))) = some ⟨.int IntTy.u8, dt⟩ ∧
      checkedChild.erase = dt.toR := by
  have h := orderNamed_wrapping_arith (Γ := Γ) (T := T) (R := [byteEntry]) C .add
    (funs := []) (a := .call "byte" [.num 255])
    (b := .binop .sub (.call "byte" [.num 1]) (.call "byte" [.num 255]))
    (da := d255) (db := dSub) (n := 4) rfl rfl
    (.existing (.claimed rfl rfl))
    (.existing (.binop rfl (.claimed rfl rfl) (.claimed rfl rfl) rfl))
    rfl rfl rfl rfl common8 rfl rfl (fun _ => true) (fun _ => true) true
  exact ⟨_, h.2.2.1, h.2.2.2.1⟩

example (G : Glob Γ.env) (F : Fr) : checkedChild.eval G F 10 = EM.lift (panic .arithmetic) := by
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩
  cases pipeline <;> rfl

private def dBool (v : Bool) : Typed Γ (.lit (.bool v)) .bool :=
  ((Typed.inferN 4 Γ (.lit (.bool v))).get (by rfl)).2
private def selectedBranch (v : Bool) : Decode.AnnotatedExpr.Expr Γ.env Γ.tys (.int IntTy.u8) :=
  Decode.AnnotatedExpr.Expr.conditional true ⟨(dBool v).toR, fun _ => false⟩
    (((⟨d255.toR, fun _ => true⟩ : Decode.AnnotatedExpr.Expr Γ.env Γ.tys _).convert true mobile_conv).convert true (common?_left common8))
    (((⟨dSub.toR, fun _ => true⟩ : Decode.AnnotatedExpr.Expr Γ.env Γ.tys _).convert true mobile_conv).convert true (common?_right common8))

-- The actual inferred conditional retains both conversions and every child mode.
example (C : Contract) (T : Decode.Tables) (v : Bool) :
    ∃ dt, Typed.inferN 5 Γ (.cond (.lit (.bool v)) (byteSyntax 255)
        (.addSub .sub (byteSyntax 1) (byteSyntax 255))) = some ⟨.int IntTy.u8, dt⟩ ∧
      (selectedBranch v).erase = dt.toR ∧
      (selectedBranch v).mode [0] = false ∧ (selectedBranch v).mode [2, 0, 0] = true := by
  have h := orderNamed_ternary_infer_eval (Γ := Γ) (T := T) (R := [byteEntry]) C
    (funs := []) (c := .bool v) (a := .call "byte" [.num 255])
    (b := .binop .sub (.call "byte" [.num 1]) (.call "byte" [.num 255]))
    (dc := dBool v) (da := d255) (db := dSub) (n := 4) rfl rfl rfl
    (.existing (.bool v)) (.existing (.claimed rfl rfl))
    (.existing (.binop rfl (.claimed rfl rfl) (.claimed rfl rfl) rfl))
    rfl rfl rfl common8 (fun _ => false) (fun _ => true) (fun _ => true) true
  exact ⟨_, h.2.2.1, h.2.2.2.1, rfl, rfl⟩

-- The unselected checked underflow never executes, in either pipeline.
example (G : Glob Γ.env) (F : Fr) :
    (selectedBranch true).eval G F 12 = pure (.val (intWrap IntTy.u8 255)) := by
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩
  cases pipeline <;> rfl

-- Selecting the same checked branch retains its arithmetic refusal.
example (G : Glob Γ.env) (F : Fr) :
    (selectedBranch false).eval G F 12 = EM.lift (panic .arithmetic) := by
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩
  cases pipeline <;> rfl

private def panicBoolSyntax : Syn .expr :=
  .equality .eq (.addSub .sub (byteSyntax 1) (byteSyntax 255)) (byteSyntax 1)
private def dPanicBool : Typed Γ panicBoolSyntax .bool :=
  ((Typed.inferN 5 Γ panicBoolSyntax).get (by rfl)).2
private def logicalBuilt (disjunction first : Bool) : Decode.AnnotatedExpr.Expr Γ.env Γ.tys .bool :=
  Decode.AnnotatedExpr.Expr.binary (if disjunction then .or else .and) true
    ⟨(dBool first).toR, fun _ => false⟩ ⟨dPanicBool.toR, fun _ => true⟩

-- Both operands are actually inferred, including the branch that may not run.
example (C : Contract) (T : Decode.Tables) (disjunction first : Bool) :
    ∃ dt, Typed.inferN 6 Γ (if disjunction then .or (.lit (.bool first)) panicBoolSyntax
        else .and (.lit (.bool first)) panicBoolSyntax) = some ⟨.bool, dt⟩ ∧
      (logicalBuilt disjunction first).erase = dt.toR ∧
      (logicalBuilt disjunction first).mode [0] = false ∧
      (logicalBuilt disjunction first).mode [1] = true := by
  have h := orderNamed_logical_infer_eval (Γ := Γ) (T := T) (R := [byteEntry]) C disjunction
    (funs := []) (a := .bool first)
    (b := .binop .eqB (.binop .sub (.call "byte" [.num 1]) (.call "byte" [.num 255]))
      (.call "byte" [.num 1])) (da := dBool first) (db := dPanicBool) (n := 5)
    (by cases disjunction <;> rfl) (by cases disjunction <;> rfl)
    (.existing (.bool first))
    (.existing (.binop rfl (.binop rfl (.claimed rfl rfl) (.claimed rfl rfl) rfl)
      (.claimed rfl rfl) rfl)) rfl rfl (fun _ => false) (fun _ => true) true
  cases disjunction <;> exact ⟨_, h.2.2.1, h.2.2.2.1, rfl, rfl⟩

-- True disjunction and false conjunction skip the same checked-underflow operand.
example (G : Glob Γ.env) (F : Fr) (disjunction : Bool) :
    (logicalBuilt disjunction disjunction).eval G F 12 = pure (.val (.bool disjunction)) := by
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩
  cases pipeline <;> cases disjunction <;> rfl

-- The opposite first value evaluates the right operand and preserves its panic.
example (G : Glob Γ.env) (F : Fr) (disjunction : Bool) :
    (logicalBuilt disjunction (!disjunction)).eval G F 12 = EM.lift (panic .arithmetic) := by
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩
  cases pipeline <;> cases disjunction <;> rfl

-- Short-circuiting still needs the actual immediate child tick.
example (G : Glob Γ.env) (F : Fr) (disjunction : Bool) :
    (logicalBuilt disjunction disjunction).eval G F 1 = EM.halt .timeout := by
  cases disjunction <;> rfl

private def modTerms : Syn (.list .expr) :=
  .cons (Decode.num 1) (.cons (Decode.num 2) (.cons (Decode.num 5) .nil))
private def modTypes : List STy :=
  [.rational (Q.ofInt 1), .rational (Q.ofInt 2), .rational (Q.ofInt 5)]
private def dModArgs : TypedArgs Γ modTerms modTypes :=
  ((TypedArgs.inferN 4 Γ modTerms).get (by rfl)).2
private def namedModDecl : FunDecl :=
  { params := [("a", .prim .uint), ("b", .prim .uint), ("k", .prim .uint)], body := [] }
private def modBuilt (mode : Decode.AnnotatedExpr.Mode) :=
  Decode.AnnotatedExpr.Expr.builtin true .addmod ⟨dModArgs.toR, mode⟩ (by rfl)

-- Declaration order, original recursive fuel and actual child inference are joined.
example (T : Decode.Tables) (mode : Decode.AnnotatedExpr.Mode) :
    ∃ dt, (.named "addmod" ["k", "b", "a"] [.num 5, .num 2, .num 1] : RawExpr).orderNamed
        [("addmod", namedModDecl)] = .ok (.call "addmod" [.num 1, .num 2, .num 5]) ∧
      Typed.inferN 5 Γ (.call (.ident "addmod") (.positional modTerms)) =
        some ⟨.int IntTy.u256, dt⟩ ∧ (modBuilt mode).erase = dt.toR ∧
      (∀ path, (modBuilt mode).mode (0 :: path) = mode path) := by
  have h := orderNamed_builtin_infer_eval (Γ := Γ) (T := T) (R := [])
    (funs := [("addmod", namedModDecl)]) (f := "addmod") (g := "addmod")
    (ns := ["k", "b", "a"]) (args := [.num 5, .num 2, .num 1]) (d := namedModDecl)
    (da := dModArgs) (n := 4) rfl rfl (by simp [namedModDecl, RawExpr.hasIncDec, RawExpr.any]) rfl
    rfl (.cons (.num 1) (.cons (.num 2) (.cons (.num 5) .nil))) rfl rfl rfl rfl mode true
  exact ⟨_, h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1⟩

-- Both pipelines evaluate the declaration-ordered operands, not their original order.
example (G : Glob Γ.env) (F : Fr) (mode : Decode.AnnotatedExpr.Mode) :
    (modBuilt mode).eval G F 10 = pure (.val (intWrap IntTy.u256 3)) := by
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩
  cases pipeline <;> rfl

-- A missing zipped value is really padded with zero; Source may still refuse it.
example : (.named "addmod" ["a", "b", "k"] [.num 1, .num 2] : RawExpr).orderNamed
      [("addmod", namedModDecl)] = .ok (.call "addmod" [.num 1, .num 2, .num 0]) ∧
    Typed.inferN 5 Γ (.call (.ident "addmod") (.positional
      (.cons (Decode.num 1) (.cons (Decode.num 2) (.cons (Decode.num 0) .nil))))) = none := by
  constructor
  · apply (orderNamed_named_run _ _ _ _ _ _ namedModDecl rfl).mpr
    exact ⟨rfl, rfl, _, rfl, rfl⟩
  · rfl

private def namedBuiltinEntry : CallSpelling :=
  ⟨"#named", fun _ => some (.call (.ident "addmod") (.positional modTerms))⟩

-- An opaque registered payload need not have a typed child or match Source arity.
example (T : Decode.Tables) (mode : Decode.AnnotatedExpr.Mode) :
    ∃ dt, (.named "#named" [] [.binop .addW (.num 1) (.num 2)] : RawExpr).orderNamed
        [("#named", { params := [], body := [] })] = .ok (.call "#named" []) ∧
      ExprX T [namedBuiltinEntry] (.call "#named" [])
        (.call (.ident "addmod") (.positional modTerms)) ∧
      Typed.inferN 5 Γ (.call (.ident "addmod") (.positional modTerms)) =
        some ⟨.int IntTy.u256, dt⟩ ∧ (modBuilt mode).erase = dt.toR := by
  have h := orderNamed_claimed_builtin_infer_eval (Γ := Γ) (T := T) (R := [namedBuiltinEntry])
    (funs := [("#named", { params := [], body := [] })]) (f := "#named") (g := "#named")
    (ns := []) (args := [.binop .addW (.num 1) (.num 2)]) (target := "addmod")
    (da := dModArgs) (n := 4) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl mode true
  exact ⟨_, h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

private def internalTypes : List STy := [.rational (Q.ofInt 1), .rational (Q.ofInt 2)]
private def internalArgs : TypedArgs callΓ nums12 internalTypes :=
  ((TypedArgs.inferN 3 callΓ nums12).get (by rfl)).2
private def internalDecl : Decl := (callΓ.functions "f")[0]'(by decide)
private theorem internalSelected :
    (callΓ.functions "f").filter (CalleeSelection.fits callΓ internalTypes) = [internalDecl] := rfl
private theorem internalSig :
    internalDecl.fnSig callΓ.env = some ([.int IntTy.u256, .int IntTy.u256], []) := rfl
private def internalBuilt (mode : Decode.AnnotatedExpr.Mode) :
    Decode.AnnotatedExpr.Expr callΓ.env callΓ.tys (.tuple []) :=
  ⟨(CalleeSelection.typedCall internalArgs internalSelected internalSig).toR,
    Decode.AnnotatedExpr.Mode.node false (fun _ => mode)⟩

-- The actual selected declaration and conversions join named ordering and inference.
example (T : Decode.Tables) (mode : Decode.AnnotatedExpr.Mode) :
    ∃ dt, (.named "f" ["b", "a"] [.num 2, .num 1] : RawExpr).orderNamed funs =
        .ok (.call "f" [.num 1, .num 2]) ∧
      Typed.inferN 4 callΓ (.call (.ident "f") (.positional nums12)) = some ⟨.tuple [], dt⟩ ∧
      (internalBuilt mode).erase = dt.toR ∧
      (∀ path, (internalBuilt mode).mode (0 :: path) = mode path) := by
  have h := orderNamed_internal_infer_eval (Γ := callΓ) (T := T) (R := [])
    (funs := funs) (f := "f") (g := "f") (d := (funs[0]).2)
    (ns := ["b", "a"]) (args := [.num 2, .num 1]) (da := internalArgs) (n := 3)
    rfl rfl (by simp [funs, RawExpr.hasIncDec, RawExpr.any]) children12 rfl
    (.cons (.num 1) (.cons (.num 2) .nil)) rfl internalSelected internalSig mode false
  exact ⟨_, h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

-- Helper conversions keep the rational expression at its real indexed occurrence.
example (mode : Decode.AnnotatedExpr.Mode) :
    (internalBuilt mode).at [0, 0] = some
      ⟨.rational (Q.ofInt 1), ⟨.const (Q.ofInt 1), mode.child 0⟩⟩ := rfl

-- The argument helper's zero fuel is not bypassed by internal dispatch.
example (G : Glob callΓ.env) (F : Fr) (mode : Decode.AnnotatedExpr.Mode) :
    (internalBuilt mode).eval G F 1 = EM.halt .timeout := rfl

-- Real dispatch still refuses a missing callee body, after converting the arguments.
example (G : Glob callΓ.env) (F : Fr) (mode : Decode.AnnotatedExpr.Mode)
    (missing : G.prog.body (G.dispatchFn F.contract internalDecl) = none) :
    (internalBuilt mode).eval G F 6 = EM.halt (.stuck "function without a body") := by
  change (do
    let (r, _) ← EM.sub (L0 callΓ.env)
      (Source.callInternal G {F with checked := false} 5 internalDecl
        (.cons (intWrap IntTy.u256 1) (.cons (intWrap IntTy.u256 2) .nil)) [] none true)
    pure r) = _
  rw [Source.callInternal, missing]
  rfl

private def internalEntry : CallSpelling :=
  ⟨"#internal", fun _ => some (.call (.ident "f") (.positional nums12))⟩

-- Registration may generate two typed arguments from an empty selected raw list.
example (T : Decode.Tables) (mode : Decode.AnnotatedExpr.Mode) :
    ∃ dt, (.named "#internal" [] [.binop .addW (.num 1) (.num 2)] : RawExpr).orderNamed
        [("#internal", { params := [], body := [] })] = .ok (.call "#internal" []) ∧
      ExprX T [internalEntry] (.call "#internal" []) (.call (.ident "f") (.positional nums12)) ∧
      Typed.inferN 4 callΓ (.call (.ident "f") (.positional nums12)) = some ⟨.tuple [], dt⟩ ∧
      (internalBuilt mode).erase = dt.toR := by
  have h := orderNamed_claimed_internal_infer_eval (Γ := callΓ) (T := T) (R := [internalEntry])
    (funs := [("#internal", { params := [], body := [] })]) (f := "#internal") (g := "#internal")
    (ns := []) (args := [.binop .addW (.num 1) (.num 2)]) (target := "f") (da := internalArgs) (n := 3)
    rfl rfl rfl rfl rfl rfl rfl internalSelected internalSig mode false
  exact ⟨_, h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

private def unaryΓ (τ : STy) : Source.Ctx := { Γ with locals := [("x", τ)] }
private def unaryLocal (τ : STy) : Typed (unaryΓ τ) (.ident "x") τ :=
  ((Typed.inferN 2 (unaryΓ τ) (.ident "x")).get (by rfl)).2
private def unaryI8 : IntTy := ⟨true, 8, by decide⟩
private def unaryFixed : FixTy := ⟨true, 8, 0, by decide⟩
private def notBuilt (mode : Decode.AnnotatedExpr.Mode) :=
  annotatedUnary .not true (⟨(unaryLocal .bool).toR, mode⟩ : Decode.AnnotatedExpr.Expr _ _ .bool)
private def negBuilt (checked : Bool) (mode : Decode.AnnotatedExpr.Mode) :=
  annotatedUnary .neg checked
    (⟨(unaryLocal (.int unaryI8)).toR, mode⟩ : Decode.AnnotatedExpr.Expr _ _ (.int unaryI8))
private def bitsBuilt (mode : Decode.AnnotatedExpr.Mode) :=
  annotatedUnary .bitNot true
    (⟨(unaryLocal (.int IntTy.u8)).toR, mode⟩ : Decode.AnnotatedExpr.Expr _ _ (.int IntTy.u8))

-- Join actual normalization to the chosen Boolean parent and its complete child annotation.
example (C : Contract) (T : Decode.Tables) (R : Registry) (mode : Decode.AnnotatedExpr.Mode) :
    ∃ dt, (.unop .not (.name "x") : RawExpr).orderNamed [] = .ok (.unop .not (.name "x")) ∧
      Nonempty (Decode.SuccessfulExpr.Input T R C (.unop .not (.name "x"))
        (.unaryPrefix .not (.ident "x"))) ∧
      Typed.inferN 3 (unaryΓ .bool) (.unaryPrefix .not (.ident "x")) = some ⟨.bool, dt⟩ ∧
      (notBuilt mode).erase = dt.toR ∧ (notBuilt mode).mode.child 0 = mode := by
  have h := orderNamed_not_infer_eval (Γ := unaryΓ .bool) (T := T) (R := R) C
    (funs := []) (a := .name "x") (da := unaryLocal .bool) (n := 2)
    rfl (.existing (.name "x")) rfl mode true
  exact ⟨_, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1⟩

-- Signed, fixed and bitwise procedural branches retain their actual returned derivations.
example (C : Contract) (T : Decode.Tables) (R : Registry) (mode : Decode.AnnotatedExpr.Mode) :
    ∃ dt, Typed.inferN 3 (unaryΓ (.int unaryI8)) (.unaryPrefix .neg (.ident "x")) =
      some ⟨.int unaryI8, dt⟩ ∧ (negBuilt false mode).erase = dt.toR := by
  have h := orderNamed_neg_int_infer_eval (Γ := unaryΓ (.int unaryI8)) (T := T) (R := R) C
    (funs := []) (a := .name "x") (da := unaryLocal (.int unaryI8)) (n := 2)
    rfl (.existing (.name "x")) rfl rfl rfl mode false
  exact ⟨_, h.2.2.1, h.2.2.2.1⟩
example (C : Contract) (T : Decode.Tables) (R : Registry) (mode : Decode.AnnotatedExpr.Mode) :
    ∃ dt, Typed.inferN 3 (unaryΓ (.fixed unaryFixed)) (.unaryPrefix .neg (.ident "x")) =
      some ⟨.fixed unaryFixed, dt⟩ ∧
      (annotatedUnary .neg true ⟨(unaryLocal (.fixed unaryFixed)).toR, mode⟩).erase = dt.toR := by
  have h := orderNamed_neg_fixed_infer_eval (Γ := unaryΓ (.fixed unaryFixed)) (T := T) (R := R) C
    (funs := []) (a := .name "x") (da := unaryLocal (.fixed unaryFixed)) (n := 2)
    rfl (.existing (.name "x")) rfl rfl mode true
  exact ⟨_, h.2.2.1, h.2.2.2.1⟩
example (C : Contract) (T : Decode.Tables) (R : Registry) (mode : Decode.AnnotatedExpr.Mode) :
    ∃ dt, Typed.inferN 3 (unaryΓ (.int IntTy.u8)) (.unaryPrefix .bitNot (.ident "x")) =
      some ⟨.int IntTy.u8, dt⟩ ∧ (bitsBuilt mode).erase = dt.toR := by
  have h := orderNamed_bnot_infer_eval (Γ := unaryΓ (.int IntTy.u8)) (T := T) (R := R) C
    (funs := []) (a := .name "x") (da := unaryLocal (.int IntTy.u8)) (n := 2)
    rfl (.existing (.name "x")) rfl rfl rfl mode true
  exact ⟨_, h.2.2.1, h.2.2.2.1⟩

-- All state outside the result survives actual local unary evaluation under either pipeline.
example (G : Glob (unaryΓ .bool).env) (F : Fr) (state : Source.St (unaryΓ .bool).env)
    (mode : Decode.AnnotatedExpr.Mode) (b : Bool) :
    ((notBuilt mode).eval G F 2).run (.cons (.bool b) .nil, state) =
      (.ok (.val (.bool !b)), (.cons (.bool b) .nil, state)) := by
  cases b <;> rfl
example (G : Glob (unaryΓ (.int IntTy.u8)).env) (F : Fr)
    (state : Source.St (unaryΓ (.int IntTy.u8)).env) (mode : Decode.AnnotatedExpr.Mode) :
    ((bitsBuilt mode).eval G F 2).run (.cons (intWrap IntTy.u8 7) .nil, state) =
      (.ok (.val (intWrap IntTy.u8 248)), (.cons (intWrap IntTy.u8 7) .nil, state)) := rfl
example (G : Glob (unaryΓ (.int unaryI8)).env) (F : Fr)
    (state : Source.St (unaryΓ (.int unaryI8)).env) (mode : Decode.AnnotatedExpr.Mode) :
    ((negBuilt true mode).eval G F 2).run (.cons (intWrap unaryI8 (-128)) .nil, state) =
      (.error (.revert (panicData .arithmetic)), (.cons (intWrap unaryI8 (-128)) .nil, state)) := rfl
example (G : Glob (unaryΓ (.int unaryI8)).env) (F : Fr)
    (state : Source.St (unaryΓ (.int unaryI8)).env) (mode : Decode.AnnotatedExpr.Mode) :
    ((negBuilt false mode).eval G F 2).run (.cons (intWrap unaryI8 (-128)) .nil, state) =
      (.ok (.val (intWrap unaryI8 (-128))), (.cons (intWrap unaryI8 (-128)) .nil, state)) := rfl

-- A wrapping parent cannot overwrite the checked child mode or swallow its panic.
private def nestedNegBuilt (inner : Bool) := annotatedUnary .neg false (negBuilt inner (fun _ => false))
example (inner : Bool) :
    ∃ dt : Typed (unaryΓ (.int unaryI8))
        (.unaryPrefix .neg (.unaryPrefix .neg (.ident "x"))) (.int unaryI8),
      Typed.inferN 4 (unaryΓ (.int unaryI8))
        (.unaryPrefix .neg (.unaryPrefix .neg (.ident "x"))) = some ⟨_, dt⟩ ∧
      (nestedNegBuilt inner).erase = dt.toR :=
  ⟨.neg (.neg (unaryLocal _) rfl) rfl, rfl, rfl⟩
example (G : Glob (unaryΓ (.int unaryI8)).env) (F : Fr)
    (state : Source.St (unaryΓ (.int unaryI8)).env) :
    ((nestedNegBuilt true).eval G F 3).run (.cons (intWrap unaryI8 (-128)) .nil, state) =
      (.error (.revert (panicData .arithmetic)), (.cons (intWrap unaryI8 (-128)) .nil, state)) := rfl
example (G : Glob (unaryΓ (.int unaryI8)).env) (F : Fr)
    (state : Source.St (unaryΓ (.int unaryI8)).env) :
    ((nestedNegBuilt false).eval G F 3).run (.cons (intWrap unaryI8 (-128)) .nil, state) =
      (.ok (.val (intWrap unaryI8 (-128))), (.cons (intWrap unaryI8 (-128)) .nil, state)) := rfl

-- Zero helper fuel and actual wrong-type guards remain refusals.
example (G : Glob (unaryΓ .bool).env) (F : Fr) (mode : Decode.AnnotatedExpr.Mode) :
    (notBuilt mode).eval G F 1 = EM.halt .timeout := rfl
example : Typed.inferN 3 (unaryΓ (.int IntTy.u8)) (.unaryPrefix .not (.ident "x")) = none := rfl
example : Typed.inferN 3 (unaryΓ (.int IntTy.u8)) (.unaryPrefix .neg (.ident "x")) = none := rfl
example : Typed.inferN 3 (unaryΓ .bool) (.unaryPrefix .bitNot (.ident "x")) = none := rfl

-- A whole constant branch collapses before runtime children, at positive parent inference fuel.
example (C : Contract) (T : Decode.Tables) (R : Registry) (mode : Decode.AnnotatedExpr.Mode) :
    ∃ dt, (.unop .neg (.num 3) : RawExpr).orderNamed [] = .ok (.unop .neg (.num 3)) ∧
      Typed.inferN 1 Γ (.unaryPrefix .neg (Decode.num 3)) = some ⟨.rational (Q.ofInt (-3)), dt⟩ ∧
      dt.toR = .const (Q.ofInt (-3)) := by
  have h := orderNamed_unary_const_infer_eval (Γ := Γ) (T := T) (R := R) C false
    (funs := []) (a := .num 3) (sa := Decode.num 3) (n := 0)
    rfl (.existing (.num 3)) rfl mode
  exact ⟨_, h.1, h.2.2.1, h.2.2.2.1⟩
example (C : Contract) (T : Decode.Tables) (R : Registry) (mode : Decode.AnnotatedExpr.Mode) :
    ∃ dt, Typed.inferN 1 Γ (.unaryPrefix .bitNot (Decode.num 3)) =
      some ⟨.rational (Q.ofInt (-4)), dt⟩ ∧ dt.toR = .const (Q.ofInt (-4)) := by
  have h := orderNamed_unary_const_infer_eval (Γ := Γ) (T := T) (R := R) C true
    (funs := []) (a := .num 3) (sa := Decode.num 3) (n := 0)
    rfl (.existing (.num 3)) rfl mode
  exact ⟨_, h.2.2.1, h.2.2.2.1⟩

private def castTarget (signed : Bool) (σ : STy) : STy :=
  (if signed then Decode.intElem else Decode.uintElem).ty σ.convLoc
private def castValue {D : Source.Layout} (signed : Bool) (σ : STy) (k : Int) : Source.Val D (castTarget signed σ) := by
  cases signed <;> exact intWrap _ k
private def castLocalTyped (signed : Bool) :
    Typed (unaryΓ (.int IntTy.u8)) (castSpelling signed (.ident "x"))
      (castTarget signed (.int IntTy.u8)) :=
  .convElem (unaryLocal _) rfl (by cases signed <;> rfl)
private def castLocalBuilt (signed : Bool) (mode : Decode.AnnotatedExpr.Mode) :=
  (⟨(castLocalTyped signed).toR, Decode.AnnotatedExpr.Mode.node false (fun _ => mode)⟩ :
    Decode.AnnotatedExpr.Expr _ _ (castTarget signed (.int IntTy.u8)))

-- Both cast-shaped raw forms normalize to the actual Source elementary call,
-- not to a unary kernel or a registry-specific alternative spelling.
example (C : Contract) (T : Decode.Tables) (R : Registry) (signed : Bool)
    (mode : Decode.AnnotatedExpr.Mode) :
    ∃ dt, (.unop (if signed then .toInt else .toUint) (.name "x") : RawExpr).orderNamed [] =
        .ok (.unop (if signed then .toInt else .toUint) (.name "x")) ∧
      Nonempty (Decode.SuccessfulExpr.Input T R C
        (.unop (if signed then .toInt else .toUint) (.name "x")) (castSpelling signed (.ident "x"))) ∧
      Typed.inferN 3 (unaryΓ (.int IntTy.u8)) (castSpelling signed (.ident "x")) =
        some ⟨castTarget signed (.int IntTy.u8), dt⟩ ∧
      (castLocalBuilt signed mode).erase = dt.toR ∧
      (castLocalBuilt signed mode).mode.child 0 = mode := by
  have h := orderNamed_cast_infer_eval (Γ := unaryΓ (.int IntTy.u8)) (T := T) (R := R) C signed
    (funs := []) (a := .name "x") (da := unaryLocal (.int IntTy.u8)) (n := 2)
    (by cases signed <;> rfl) (.existing (.name "x")) rfl
    (by cases signed <;> rfl) mode false
  exact ⟨_, h.1, h.2.1, h.2.2.1, rfl, h.2.2.2.2.2.1⟩

-- Real local conversion preserves arbitrary locals/machine state under either pipeline.
example (G : Glob (unaryΓ (.int IntTy.u8)).env) (F : Fr)
    (state : Source.St (unaryΓ (.int IntTy.u8)).env) (signed : Bool)
    (mode : Decode.AnnotatedExpr.Mode) :
    ((castLocalBuilt signed mode).eval G F 2).run (.cons (intWrap IntTy.u8 255) .nil, state) =
      (.ok (.val (castValue signed (.int IntTy.u8) 255)),
        (.cons (intWrap IntTy.u8 255) .nil, state)) := by
  cases signed <;> rfl

private def castLiteralTyped (signed : Bool) : Typed Γ (castSpelling signed (Decode.num 3))
    (castTarget signed (.rational (Q.ofInt 3))) :=
  .convElem (.const rfl rfl rfl) rfl (by cases signed <;> rfl)
private def castLiteralBuilt (signed : Bool) (mode : Decode.AnnotatedExpr.Mode) :=
  (⟨(castLiteralTyped signed).toR, Decode.AnnotatedExpr.Mode.node false (fun _ => mode)⟩ :
    Decode.AnnotatedExpr.Expr _ _ (castTarget signed (.rational (Q.ofInt 3))))

-- A cast of a literal remains a real explicit conversion with a constant child;
-- unlike unary constant collapse it cannot bypass that child's inference horizon.
example (signed : Bool) (mode : Decode.AnnotatedExpr.Mode) :
    Typed.inferN 2 Γ (castSpelling signed (Decode.num 3)) = some ⟨_, castLiteralTyped signed⟩ ∧
      (castLiteralBuilt signed mode).at [0] =
        some ⟨.rational (Q.ofInt 3), ⟨.const (Q.ofInt 3), mode⟩⟩ := by
  cases signed <;> exact ⟨rfl, rfl⟩
example (signed : Bool) : Typed.inferN 1 Γ (castSpelling signed (Decode.num 3)) = none := by
  cases signed <;> rfl
example (G : Glob Γ.env) (F : Fr) (signed : Bool) (mode : Decode.AnnotatedExpr.Mode) :
    (castLiteralBuilt signed mode).eval G F 2 = pure (.val (castValue signed (.rational (Q.ofInt 3)) 3)) := by
  cases signed <;> rfl
example (G : Glob Γ.env) (F : Fr) (signed : Bool) (mode : Decode.AnnotatedExpr.Mode) :
    (castLiteralBuilt signed mode).eval G F 1 = EM.halt .timeout := by
  cases signed <;> rfl

-- Actual Source explicit-conversion guards reject Boolean and negative-to-uint constants.
example (signed : Bool) : Typed.inferN 3 (unaryΓ .bool) (castSpelling signed (.ident "x")) = none := by
  cases signed <;> rfl
example : Typed.inferN 3 Γ (castSpelling false (.unaryPrefix .neg (Decode.num 1))) = none := rfl

private def castNegTyped : Typed (unaryΓ (.int unaryI8))
    (castSpelling true (.unaryPrefix .neg (.ident "x"))) (castTarget true (.int unaryI8)) :=
  .convElem (.neg (unaryLocal _) rfl) rfl rfl
private def castNegBuilt :=
  (⟨castNegTyped.toR, Decode.AnnotatedExpr.Mode.node false (fun _ => (negBuilt true (fun _ => false)).mode)⟩ :
    Decode.AnnotatedExpr.Expr _ _ (castTarget true (.int unaryI8)))

-- The actual inferred unchecked conversion retains its checked child's whole mode.
example : Typed.inferN 4 (unaryΓ (.int unaryI8))
    (castSpelling true (.unaryPrefix .neg (.ident "x"))) = some ⟨_, castNegTyped⟩ ∧
    castNegBuilt.at [0] = some ⟨.int unaryI8, negBuilt true (fun _ => false)⟩ := ⟨rfl, rfl⟩
example (G : Glob (unaryΓ (.int unaryI8)).env) (F : Fr)
    (state : Source.St (unaryΓ (.int unaryI8)).env) :
    (castNegBuilt.eval G F 3).run (.cons (intWrap unaryI8 (-128)) .nil, state) =
      (.error (.revert (panicData .arithmetic)), (.cons (intWrap unaryI8 (-128)) .nil, state)) := rfl

private def writeOne : Typed normalizedCompoundΓ
    (.assign .assign (.ident "x") (Decode.num 1)) (.int IntTy.u8) :=
  .assign normalizedCompoundLoc (.const rfl rfl rfl) rfl rfl
private def writeTwo : Typed normalizedCompoundΓ
    (.assign .assign (.ident "x") (Decode.num 2)) (.int IntTy.u8) :=
  .assign normalizedCompoundLoc (.const rfl rfl rfl) rfl rfl
private theorem writesCommon : STy.common? normalizedCompoundΓ.isBase normalizedCompoundΓ.mapFree
    (.int IntTy.u8) (.int IntTy.u8) = some (.int IntTy.u8) := rfl
private def orderedWrites := Decode.AnnotatedExpr.Expr.binary .add true
  ((⟨writeOne.toR, fun _ => false⟩ : Decode.AnnotatedExpr.Expr _ _ _).convert true (common?_left writesCommon))
  ((⟨writeTwo.toR, fun _ => true⟩ : Decode.AnnotatedExpr.Expr _ _ _).convert true (common?_right writesCommon))

-- Actual normalized stateful children produce the chosen ordinary arithmetic parent,
-- including both common-type conversion edges and independent whole child modes.
example (C : Contract) (T : Decode.Tables) (R : Registry) :
    ∃ dt, (.binop .add (.assign (.name "x") (.num 1)) (.assign (.name "x") (.num 2)) : RawExpr).orderNamed [] =
        .ok (.binop .add (.assign (.name "x") (.num 1)) (.assign (.name "x") (.num 2))) ∧
      Typed.inferN 4 normalizedCompoundΓ
        (.addSub .add (.assign .assign (.ident "x") (Decode.num 1))
          (.assign .assign (.ident "x") (Decode.num 2))) = some ⟨.int IntTy.u8, dt⟩ ∧
      orderedWrites.erase = dt.toR ∧
      (∀ path, orderedWrites.mode (0 :: 0 :: path) = false) ∧
      (∀ path, orderedWrites.mode (1 :: 0 :: path) = true) := by
  have h := orderNamed_arith_infer_eval (Γ := normalizedCompoundΓ) (T := T) (R := R) C
    (funs := []) (op := .add) (f := Syn.addSub .add)
    (a := .assign (.name "x") (.num 1)) (b := .assign (.name "x") (.num 2))
    (da := writeOne) (db := writeTwo) (n := 3) rfl rfl rfl
    (.assign (.existing (.name "x")) (.existing (.num 1)))
    (.assign (.existing (.name "x")) (.existing (.num 2)))
    rfl rfl rfl rfl writesCommon rfl rfl (fun _ => false) (fun _ => true) true
  exact ⟨_, h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

-- Same result, different last write: both full pipeline computations preserve
-- arbitrary remaining machine state. Runtime fuel includes the real conversion helpers.
example (G : Glob normalizedCompoundΓ.env) (F : Fr) (state : Source.St normalizedCompoundΓ.env)
    (before : Source.Val normalizedCompoundΓ.env.layout (.int IntTy.u8)) :
    let last : Int := match G.pipeline with | .legacy => 1 | .viaIR => 2
    (orderedWrites.eval G F 6).run (.cons before .nil, state) =
      (.ok (.val (intWrap IntTy.u8 3)), (.cons (intWrap IntTy.u8 last) .nil, state)) := by
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩
  cases pipeline <;> rfl
example (G : Glob normalizedCompoundΓ.env) (F : Fr) :
    orderedWrites.eval G F 2 = EM.halt .timeout := by
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩
  cases pipeline <;> rfl

private def localDivTyped : Typed normalizedCompoundΓ
    (.mulDivMod .div (.ident "x") (.ident "x")) (.int IntTy.u8) :=
  .arith rfl (unaryLocal _) (unaryLocal _) writesCommon rfl rfl
private def localDivBuilt := Decode.AnnotatedExpr.Expr.binary .div true
  ((⟨(unaryLocal (.int IntTy.u8)).toR, fun _ => false⟩ : Decode.AnnotatedExpr.Expr _ _ _).convert true
    (common?_left writesCommon))
  ((⟨(unaryLocal (.int IntTy.u8)).toR, fun _ => true⟩ : Decode.AnnotatedExpr.Expr _ _ _).convert true
    (common?_right writesCommon))

-- A nonconstant divisor is admitted by actual inference but can panic dynamically.
example : Typed.inferN 3 normalizedCompoundΓ (.mulDivMod .div (.ident "x") (.ident "x")) =
    some ⟨.int IntTy.u8, localDivTyped⟩ ∧ localDivBuilt.erase = localDivTyped.toR := ⟨rfl, rfl⟩
example (G : Glob normalizedCompoundΓ.env) (F : Fr) (state : Source.St normalizedCompoundΓ.env) :
    (localDivBuilt.eval G F 4).run (.cons (intWrap IntTy.u8 0) .nil, state) =
      (.error (.revert (panicData .divZero)), (.cons (intWrap IntTy.u8 0) .nil, state)) := by
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩
  cases pipeline <;> rfl
-- A constant zero divisor and a nonnumeric common type remain actual inference refusals.
example : Typed.inferN 3 normalizedCompoundΓ (.mulDivMod .div (.ident "x") (Decode.num 0)) = none := rfl
example : Typed.inferN 3 Γ (.addSub .add (.lit (.bool true)) (.lit (.bool false))) = none := rfl

-- Whole rational Source inference can collapse at parent fuel one even though
-- inference of the fractional child at fuel zero fails; no child slot is invented.
example (C : Contract) (T : Decode.Tables) (R : Registry) (mode : Decode.AnnotatedExpr.Mode) :
    ∃ dt, Typed.inferN 1 Γ
        (.mulDivMod .mul (.mulDivMod .div (Decode.num 1) (Decode.num 2)) (Decode.num 4)) =
          some ⟨.rational (Q.ofInt 2), dt⟩ ∧ dt.toR = .const (Q.ofInt 2) ∧
      Typed.inferN 0 Γ (.mulDivMod .div (Decode.num 1) (Decode.num 2)) = none := by
  have h := orderNamed_binary_const_infer_eval (Γ := Γ) (T := T) (R := R) C
    (funs := []) (op := .mul) (f := Syn.mulDivMod .mul)
    (a := .binop .div (.num 1) (.num 2)) (b := .num 4)
    (sa := .mulDivMod .div (Decode.num 1) (Decode.num 2)) (sb := Decode.num 4) (n := 0)
    rfl rfl rfl (.binary rfl (.existing (.num 1)) (.existing (.num 2))) (.existing (.num 4))
    rfl rfl rfl mode
  exact ⟨_, h.2.2.1, h.2.2.2.1, rfl⟩

private inductive BitCase where | and | or | xor
private def bitRaw : BitCase → BinOp | .and => .band | .or => .bor | .xor => .bxor
private def bitSource : BitCase → Syn .expr → Syn .expr → Syn .expr
  | .and => Syn.bitAnd | .or => Syn.bitOr | .xor => Syn.bitXor
private def bitResult : BitCase → Int | .and => 0 | .or | .xor => 3
private def bitWriteTyped (op : BitCase) : Typed normalizedCompoundΓ
    (bitSource op (.assign .assign (.ident "x") (Decode.num 1))
      (.assign .assign (.ident "x") (Decode.num 2))) (.int IntTy.u8) :=
  .bit (by cases op <;> rfl) writeOne writeTwo writesCommon rfl
private def bitWrites (op : BitCase) := Decode.AnnotatedExpr.Expr.binary
  (bitSource op (.assign .assign (.ident "x") (Decode.num 1))
    (.assign .assign (.ident "x") (Decode.num 2))).binOpName false
  ((⟨writeOne.toR, fun _ => false⟩ : Decode.AnnotatedExpr.Expr _ _ _).convert false (common?_left writesCommon))
  ((⟨writeTwo.toR, fun _ => true⟩ : Decode.AnnotatedExpr.Expr _ _ _).convert false (common?_right writesCommon))

-- All three actual bitwise spellings retain stateful children and real conversions.
example (C : Contract) (T : Decode.Tables) (R : Registry) (op : BitCase) :
    ∃ dt, (.binop (bitRaw op) (.assign (.name "x") (.num 1)) (.assign (.name "x") (.num 2)) : RawExpr).orderNamed [] =
        .ok (.binop (bitRaw op) (.assign (.name "x") (.num 1)) (.assign (.name "x") (.num 2))) ∧
      Typed.inferN 4 normalizedCompoundΓ
        (bitSource op (.assign .assign (.ident "x") (Decode.num 1))
          (.assign .assign (.ident "x") (Decode.num 2))) = some ⟨.int IntTy.u8, dt⟩ ∧
      (bitWrites op).erase = dt.toR ∧
      (∀ path, (bitWrites op).mode (0 :: 0 :: path) = false) ∧
      (∀ path, (bitWrites op).mode (1 :: 0 :: path) = true) := by
  have h := orderNamed_bit_infer_eval (Γ := normalizedCompoundΓ) (T := T) (R := R) C
    (funs := []) (op := bitRaw op) (f := bitSource op)
    (a := .assign (.name "x") (.num 1)) (b := .assign (.name "x") (.num 2))
    (da := writeOne) (db := writeTwo) (n := 3)
    (by cases op <;> rfl) (by cases op <;> rfl) (by cases op <;> rfl)
    (.assign (.existing (.name "x")) (.existing (.num 1)))
    (.assign (.existing (.name "x")) (.existing (.num 2)))
    (by cases op <;> rfl) (by cases op <;> rfl) rfl rfl writesCommon rfl
    (fun _ => false) (fun _ => true) false
  exact ⟨_, h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

-- A bitwise parent does not erase child effects or homogenize evaluation order.
example (op : BitCase) (G : Glob normalizedCompoundΓ.env) (F : Fr)
    (state : Source.St normalizedCompoundΓ.env)
    (before : Source.Val normalizedCompoundΓ.env.layout (.int IntTy.u8)) :
    let last : Int := match G.pipeline with | .legacy => 1 | .viaIR => 2
    ((bitWrites op).eval G F 6).run (.cons before .nil, state) =
      (.ok (.val (intWrap IntTy.u8 (bitResult op))), (.cons (intWrap IntTy.u8 last) .nil, state)) := by
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩
  cases op <;> cases pipeline <;> rfl
example (op : BitCase) (G : Glob normalizedCompoundΓ.env) (F : Fr) :
    (bitWrites op).eval G F 2 = EM.halt .timeout := by
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩
  cases op <;> cases pipeline <;> rfl

private def fixedBitTy : STy := .fixedBytes 1 (by decide)
private def fixedBitTyped : Typed (unaryΓ fixedBitTy)
    (.bitAnd (.ident "x") (.ident "x")) fixedBitTy :=
  .bit rfl (unaryLocal _) (unaryLocal _) rfl rfl
private def fixedBitBuilt : Decode.AnnotatedExpr.Expr (unaryΓ fixedBitTy).env
    (unaryΓ fixedBitTy).tys fixedBitTy := ⟨fixedBitTyped.toR, fun _ => true⟩

-- The actual bits domain also includes fixed bytes, without integer narrowing.
example : Typed.inferN 3 (unaryΓ fixedBitTy) (.bitAnd (.ident "x") (.ident "x")) =
    some ⟨fixedBitTy, fixedBitTyped⟩ := rfl
example (G : Glob (unaryΓ fixedBitTy).env) (F : Fr) (state : Source.St (unaryΓ fixedBitTy).env) :
    (fixedBitBuilt.eval G F 4).run (.cons (.fixedBytes [7] rfl) .nil, state) =
      (.ok (.val (.fixedBytes [7] rfl)), (.cons (.fixedBytes [7] rfl) .nil, state)) := by
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩
  cases pipeline <;> rfl
-- Common numeric fixed-point types and Boolean types still fail the original bits guard.
example : Typed.inferN 3 (unaryΓ (.fixed unaryFixed)) (.bitAnd (.ident "x") (.ident "x")) = none := rfl
example : Typed.inferN 3 (unaryΓ .bool) (.bitOr (.ident "x") (.ident "x")) = none := rfl

private def shiftSource (right : Bool) (a b : Syn .expr) : Syn .expr :=
  .shift (if right then .sar else .shl) a b
private def shiftWrites (right : Bool) := Decode.AnnotatedExpr.Expr.shiftLike
  (shiftSource right (.assign .assign (.ident "x") (Decode.num 1))
    (.assign .assign (.ident "x") (Decode.num 2))).binOpName false
  ((⟨writeOne.toR, fun _ => false⟩ : Decode.AnnotatedExpr.Expr _ _ _).convert false shiftTy_conv)
  (⟨writeTwo.toR, fun _ => true⟩ : Decode.AnnotatedExpr.Expr _ _ _) (by rfl)

-- Raw right shift really spells Source arithmetic shift; the amount is not converted.
example (C : Contract) (T : Decode.Tables) (R : Registry) (right : Bool) :
    ∃ dt, (.binop (if right then .shr else .shl)
        (.assign (.name "x") (.num 1)) (.assign (.name "x") (.num 2)) : RawExpr).orderNamed [] =
        .ok (.binop (if right then .shr else .shl)
          (.assign (.name "x") (.num 1)) (.assign (.name "x") (.num 2))) ∧
      Typed.inferN 4 normalizedCompoundΓ
        (shiftSource right (.assign .assign (.ident "x") (Decode.num 1))
          (.assign .assign (.ident "x") (Decode.num 2))) = some ⟨.int IntTy.u8, dt⟩ ∧
      (shiftWrites right).erase = dt.toR ∧
      (shiftWrites right).at [1] = some ⟨.int IntTy.u8, ⟨writeTwo.toR, fun _ => true⟩⟩ := by
  have h := orderNamed_shift_infer_eval (Γ := normalizedCompoundΓ) (T := T) (R := R) C
    (funs := []) (op := if right then .shr else .shl) (f := shiftSource right)
    (a := .assign (.name "x") (.num 1)) (b := .assign (.name "x") (.num 2))
    (da := writeOne) (db := writeTwo) (n := 3)
    (by cases right <;> rfl) (by cases right <;> rfl) (by cases right <;> rfl)
    (.assign (.existing (.name "x")) (.existing (.num 1)))
    (.assign (.existing (.name "x")) (.existing (.num 2)))
    (by cases right <;> rfl) (by cases right <;> rfl) rfl rfl rfl rfl rfl
    (fun _ => false) (fun _ => true) false
  exact ⟨_, h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1⟩

-- Both pipelines compute the same shift result but preserve their different last writes.
example (G : Glob normalizedCompoundΓ.env) (F : Fr) (state : Source.St normalizedCompoundΓ.env)
    (before : Source.Val normalizedCompoundΓ.env.layout (.int IntTy.u8)) (right : Bool) :
    let last : Int := match G.pipeline with | .legacy => 1 | .viaIR => 2
    ((shiftWrites right).eval G F 6).run (.cons before .nil, state) =
      (.ok (.val (intWrap IntTy.u8 (if right then 0 else 4))), (.cons (intWrap IntTy.u8 last) .nil, state)) := by
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩
  cases right <;> cases pipeline <;> rfl
example (G : Glob normalizedCompoundΓ.env) (F : Fr) (right : Bool) :
    (shiftWrites right).eval G F 2 = EM.halt .timeout := by
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩
  cases right <;> cases pipeline <;> rfl

private def ordinaryPower (checked : Bool) := Decode.AnnotatedExpr.Expr.shiftLike .exp checked
  ((⟨d2.toR, fun _ => true⟩ : Decode.AnnotatedExpr.Expr Γ.env Γ.tys _).convert checked shiftTy_conv)
  ⟨d8.toR, fun _ => false⟩ (by rfl)

-- Ordinary power derives the actual parent, with a real base conversion and rational amount slot.
example (C : Contract) (T : Decode.Tables) (checked : Bool) :
    ∃ dt, Typed.inferN 5 Γ (.exp (byteSyntax 2) (Decode.num 8)) = some ⟨.int IntTy.u8, dt⟩ ∧
      (ordinaryPower checked).erase = dt.toR ∧
      (ordinaryPower checked).at [1] = some ⟨.rational (Q.ofInt 8), ⟨d8.toR, fun _ => false⟩⟩ := by
  have h := orderNamed_pow_infer_eval (Γ := Γ) (T := T) (R := [byteEntry]) C
    (funs := []) (a := .call "byte" [.num 2]) (b := .num 8) (da := d2) (db := d8) (n := 4)
    rfl rfl (.existing (.claimed rfl rfl)) (.existing (.num 8))
    rfl rfl rfl rfl rfl rfl (fun _ => true) (fun _ => false) checked
  exact ⟨_, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1⟩
example (G : Glob Γ.env) (F : Fr) : (ordinaryPower true).eval G F 6 = EM.lift (panic .arithmetic) := by
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩
  cases pipeline <;> rfl
example (G : Glob Γ.env) (F : Fr) : (ordinaryPower false).eval G F 6 = pure (.val (intWrap IntTy.u8 0)) := by
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩
  cases pipeline <;> rfl

private def signedShiftTyped : Typed (unaryΓ (.int unaryI8))
    (.shift .sar (.ident "x") (Decode.num 1)) (.int unaryI8) :=
  .shift rfl (unaryLocal _) (.const rfl rfl rfl) rfl rfl rfl
private def signedShiftBuilt : Decode.AnnotatedExpr.Expr (unaryΓ (.int unaryI8)).env
    (unaryΓ (.int unaryI8)).tys (.int unaryI8) := ⟨signedShiftTyped.toR, fun _ => true⟩

-- Signed arithmetic right shift preserves the sign rather than using logical SHR.
example : Typed.inferN 3 (unaryΓ (.int unaryI8)) (.shift .sar (.ident "x") (Decode.num 1)) =
    some ⟨.int unaryI8, signedShiftTyped⟩ := rfl
example (G : Glob (unaryΓ (.int unaryI8)).env) (F : Fr) (state : Source.St (unaryΓ (.int unaryI8)).env) :
    (signedShiftBuilt.eval G F 4).run (.cons (intWrap unaryI8 (-4)) .nil, state) =
      (.ok (.val (intWrap unaryI8 (-2))), (.cons (intWrap unaryI8 (-4)) .nil, state)) := by
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩
  cases pipeline <;> rfl
-- A signed amount type is refused even when its possible runtime value could be positive.
example : Typed.inferN 3 (unaryΓ (.int unaryI8)) (.shift .sar (.ident "x") (.ident "x")) = none := rfl
-- Fixed bytes support shifts; the distinct power integer-base guard still refuses them.
example : (Typed.inferN 3 (unaryΓ fixedBitTy) (.shift .shl (.ident "x") (Decode.num 1))).isSome = true := rfl
example : Typed.inferN 3 (unaryΓ fixedBitTy) (.exp (.ident "x") (Decode.num 1)) = none := rfl

end Solidity.Examples.Lowering.Total.SuccessfulExpr.Normalize
