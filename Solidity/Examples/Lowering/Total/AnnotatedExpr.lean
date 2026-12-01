import Solidity.Correctness.Lowering.Total.Decode.RegisteredAnnotation
namespace Solidity.Examples.Lowering.Total.AnnotatedExpr
open Solidity.Correctness.Lowering.Total
open Decode.RegisteredAnnotation CallSpellExt
/-- A registry may consume its arguments as data; it need not type or evaluate them. -/
private def dataEntry : CallSpelling := ⟨"#data", fun _ => some (.lit (.bool true))⟩
/-- Wrapping and named order survive even beneath an opaque registered spelling. -/
private def rawArgs : List RawExpr := [.binop .addW (.num 255) (.num 1), .named "S" ["b", "a"] [.bool true, .num 0]]
/-- The first argument has a distinct mode from both its sibling and the root. -/
private def registered (T : Decode.Tables) (Γ : Source.Ctx) :
    Registered T [dataEntry] Γ "#data" rawArgs .bool where
  entry := dataEntry
  selected := rfl
  source := .lit (.bool true)
  spelled := rfl
  typed := .bool true
  provenance := Tree.decorate (fun path => path != [0]) [] (.call "#data" rawArgs)
/-- No recursive decoding of the wrapping child is required by the actual registry. -/
example (T : Decode.Tables) (Γ : Source.Ctx) : Decode.Calls.expr T [dataEntry] (.call "#data" rawArgs) =
      some (Source.Syn.lit (.bool true)) := (registered T Γ).decode
/-- The raw tree retains the unchecked child even though the Source root is a literal. -/
example (T : Decode.Tables) (Γ : Source.Ctx) : ((registered T Γ).child ⟨0, by decide⟩).checked = false := by simpa only [registered, Registered.child, Tree.child_decorate] using Tree.checked_decorate (fun path => path != [0]) [0] rawArgs[0]
/-- Its sibling independently retains checked mode. -/
example (T : Decode.Tables) (Γ : Source.Ctx) : ((registered T Γ).child ⟨1, by decide⟩).checked = true := by simpa only [registered, Registered.child, Tree.child_decorate] using Tree.checked_decorate (fun path => path != [0]) [1] rawArgs[1]
/-- Original named argument order is not replaced by Source declaration order. -/
example : children (.named "S" ["b", "a"] [.bool true, .num 0]) =
    [.bool true, .num 0] := rfl
private def byte {E : Source.Env} {Γ : Source.RCtx} (b : Bool) : Source.RExpr E Γ (.int Source.IntTy.u8) :=
  if b then .conv (.const (Source.Q.ofInt 255)) (.inl (by rfl))
  else .conv (.const (Source.Q.ofInt 1)) (.inl (by rfl))
/-- The outer add wraps, while its nested subtraction and both conversions are checked. -/
example {E : Source.Env} {Γ : Source.RCtx} (G : Source.Glob E) (F : Source.Fr) : (Decode.AnnotatedExpr.Expr.mk
      (.binary .add (byte true) (.binary .sub (byte true) (byte false)) : Source.RExpr E Γ (.int Source.IntTy.u8))
      (fun path => !path.isEmpty)).eval G F 8 =
      pure (.val (Source.intWrap Source.IntTy.u8 253)) := by
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩; cases pipeline <;> rfl
/-- A wrapping parent must not suppress a checked child's arithmetic panic. -/
example {E : Source.Env} {Γ : Source.RCtx} (G : Source.Glob E) (F : Source.Fr) : (Decode.AnnotatedExpr.Expr.mk
      (.binary .add (byte true) (.binary .sub (byte false) (byte true)) : Source.RExpr E Γ (.int Source.IntTy.u8))
      (fun path => !path.isEmpty)).eval G F 8 =
      Source.EM.lift (Source.panic .arithmetic) := by
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩; cases pipeline <;> rfl
example {E Γ τ} (G : Source.Glob E) (F : Source.Fr) (n : Nat) (e : Source.RExpr E Γ τ) (p : Source.FailureExecution.RuntimePlan) (known : Bool) : Decode.AnnotatedExpr.evalE G F n (fun _ => F.checked) e p known = Source.evalE G F n e p known := Decode.AnnotatedExpr.Expr.eval_inherit G F n e p known
/-- The selected registered spelling evaluates at its actual context/environment indices. -/
example (T : Decode.Tables) (Γ : Source.Ctx) (G : Source.Glob Γ.env) (F : Source.Fr) : ((registered T Γ).annotate (fun _ => false)).eval G F 1 = pure (.val (.bool true)) := by rw [Decode.AnnotatedExpr.Expr.eval, Registered.erase_annotate]; rfl
/-- Actual inference collapses arithmetic to a constant; no binary child slots are invented. -/
example (Γ : Source.Ctx) (m : Decode.AnnotatedExpr.Mode) : Decode.AnnotatedExpr.inferN 1 Γ (.addSub .add (Decode.num 1) (Decode.num 2)) m =
      some ⟨.rational (Source.Q.ofInt 3), ⟨.const (Source.Q.ofInt 3), m⟩⟩ := rfl
example (T : Decode.Tables) (Γ : Source.Ctx) : (Registered.infer T [dataEntry] Γ "#data" rawArgs 1 (fun _ => false)).isSome = true := by rw [Registered.infer_isSome]; rfl
example (Γ : Source.Ctx) (s : Source.Syn .expr) (m : Decode.AnnotatedExpr.Mode) : (Decode.AnnotatedExpr.inferN 0 Γ s m).isSome = false := by rw [Decode.AnnotatedExpr.inferN_isSome]; rfl
private def fractional : RawExpr := .binop .mul (.binop .div (.num 1) (.num 2)) (.num 4)
/-- Fold the whole rational expression without requiring its fractional child to fold. -/
example (m : List Nat → Bool) : ((Tree.decorate m [] fractional).produce RawExpr.foldConst m).map Sigma.fst = .ok (.num 2) := by rw [Tree.produce_result]; rfl
/-- Actual declaration lookup can select one original argument twice; provenance imposes no bijection. -/
example (m : List Nat → Bool) : ((Tree.decorate m [] (.named "f" ["a", "a"] [.num 7])).produce (RawExpr.orderNamed [("f", { params := [("a", .prim .uint), ("a", .prim .uint)], body := [] })]) m).map Sigma.fst = .ok (.call "f" [.num 7, .num 7]) := by rw [Tree.produce_result]; rfl
example (T : Decode.Tables) (Γ : Source.Ctx) : ExprX T [dataEntry] (.call "#data" rawArgs) (.lit (.bool true)) := (registered T Γ).spelling
/-- This entry spells a wrapping raw child and generates a checked outer addition. -/
private def u8 (n : Nat) : Source.Syn .expr := .call (.elemType (.int false 8 (by decide)) (by decide)) (.positional (.cons (Decode.num n) .nil))
private def wrapEntry : CallSpelling := ⟨"#wrap", fun
  | [.binop .addW (.call "uint8" [.num a]) (.call "uint8" [.num b])] => some (.addSub .add (u8 1) (.addSub .add (u8 a) (u8 b)))
  | _ => none⟩
private def wrapArgs : List RawExpr := [.binop .addW (.call "uint8" [.num 255]) (.call "uint8" [.num 1])]
private def active (T : Decode.Tables) (Γ : Source.Ctx) := (Registered.infer T [wrapEntry] Γ "#wrap" wrapArgs 4 (fun path => path != [0])).get (by
  have h := Registered.infer_arith (T := T) (R := [wrapEntry]) (Γ := Γ) (f := "#wrap") (args := wrapArgs) (c := wrapEntry) (s := .addSub .add (u8 1) (.addSub .add (u8 255) (u8 1))) (n := 3) (τ := .int Source.IntTy.u8)
    (da := ((Source.Typed.inferN 3 Γ (u8 1)).get (by rfl)).2) (db := ((Source.Typed.inferN 3 Γ (.addSub .add (u8 255) (u8 1))).get (by rfl)).2)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun path => path != [0]) (fun _ => true)
  simpa only [Option.isSome_map, Option.isSome_some] using congrArg Option.isSome h)
private def castByte {E : Source.Env} {Γ : Source.RCtx} (b : Bool) : Source.RExpr E Γ (.int Source.IntTy.u8) := if b then .convExplicit (.const (Source.Q.ofInt 255)) (by rfl) else .convExplicit (.const (Source.Q.ofInt 1)) (by rfl)
private def castArg {E : Source.Env} {Γ : Source.RCtx} (b : Bool) : Source.RExpr E Γ (.int Source.IntTy.u8) := .conv (castByte b) (.inr rfl)
private def runtime {E : Source.Env} {Γ : Source.RCtx} : Source.RExpr E Γ (.int Source.IntTy.u8) := .binary .add (castArg false) (.conv (.binary .add (castArg true) (castArg false)) (.inr rfl))
private theorem active_term (T : Decode.Tables) (Γ : Source.Ctx) : (active T Γ).2.val.typed.toR = runtime := rfl
private def activeMode : Decode.AnnotatedExpr.Mode := Decode.AnnotatedExpr.Mode.node true (fun i => if i = 1 then Decode.AnnotatedExpr.Mode.node true (fun _ => Decode.AnnotatedExpr.Mode.node false (fun _ => fun _ => true)) else fun _ => true)
example : activeMode [] = true ∧ ((activeMode.child 1).child 0) [] = false := by constructor <;> simp only [activeMode, Decode.AnnotatedExpr.Mode.node_root, Decode.AnnotatedExpr.Mode.child_node, ↓reduceIte]
private theorem runtime_legacy {E Δ} (G : Source.Glob E) (F : Source.Fr) (h : G.pipeline = .legacy) : (Decode.AnnotatedExpr.Expr.mk (runtime : Source.RExpr E Δ (.int Source.IntTy.u8)) activeMode).eval G F 8 = pure (.val (Source.intWrap Source.IntTy.u8 1)) := by cases G; cases h; rfl
private theorem runtime_ir {E Δ} (G : Source.Glob E) (F : Source.Fr) (h : G.pipeline = .viaIR) : (Decode.AnnotatedExpr.Expr.mk (runtime : Source.RExpr E Δ (.int Source.IntTy.u8)) activeMode).eval G F 8 = pure (.val (Source.intWrap Source.IntTy.u8 1)) := by cases G; cases h; rfl
/-- Common-type conversion inserts slot [1]; the wrapped arithmetic is at [1,0]. -/
example (T : Decode.Tables) (Γ : Source.Ctx) (G : Source.Glob Γ.env) (F : Source.Fr) : ((active T Γ).2.val.annotate activeMode).eval G F 8 = pure (.val (Source.intWrap Source.IntTy.u8 1)) := by
  rw [Decode.AnnotatedExpr.Expr.eval, Registered.erase_annotate, active_term]; cases h : G.pipeline with
  | legacy => exact runtime_legacy G F h
  | viaIR => exact runtime_ir G F h
example (T : Decode.Tables) (Γ : Source.Ctx) (G : Source.Glob Γ.env) (F : Source.Fr) : ((active T Γ).2.val.annotate (fun _ => true)).eval G F 8 = Source.EM.lift (Source.panic .arithmetic) := by
  rw [Decode.AnnotatedExpr.Expr.eval, Registered.erase_annotate, active_term]; rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩; cases pipeline <;> rfl
example {E Γ τ} (G : Source.Glob E) (F : Source.Fr) (b : Bool) (n : Nat) (e : Source.RExpr E Γ τ) (p : Source.FailureExecution.RuntimePlan) (known : Bool) : Decode.AnnotatedExpr.evalE G F n (fun _ => b) e p known = Source.evalE G {F with checked := b} n e p known := (Decode.AnnotatedExpr.evalE_checked G F b n _ e p known).symm.trans (Decode.AnnotatedExpr.Expr.eval_inherit G {F with checked := b} n e p known)
private def constEntry : CallSpelling := ⟨"#constant", fun _ => some (.addSub .add (Decode.num 1) (Decode.num 2))⟩
example (T : Decode.Tables) (Γ : Source.Ctx) (m : Decode.AnnotatedExpr.Mode) :
    (Registered.infer T [constEntry] Γ "#constant" rawArgs 1 m).map (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate m⟩) = some (⟨.rational (Source.Q.ofInt 3), ⟨.const (Source.Q.ofInt 3), m⟩⟩ : Σ τ, Decode.AnnotatedExpr.Expr Γ.env Γ.tys τ) := Registered.infer_const rfl rfl rfl rfl rfl m m
private def powerEntry : CallSpelling := ⟨"#power", fun | [.binop .powW (.call "uint8" [.num a]) (.num b)] => some (.exp (u8 a) (Decode.num b)) | _ => none⟩
example (T : Decode.Tables) (Γ : Source.Ctx) (m : Decode.AnnotatedExpr.Mode) : (Registered.infer T [powerEntry] Γ "#power" [.binop .powW (.call "uint8" [.num 2]) (.num 8)] 3 m).isSome = true := by
  have h := Registered.infer_exp (T := T) (R := [powerEntry]) (Γ := Γ) (f := "#power") (args := [.binop .powW (.call "uint8" [.num 2]) (.num 8)]) (c := powerEntry) (s := .exp (u8 2) (Decode.num 8)) (n := 2)
    (da := ((Source.Typed.inferN 2 Γ (u8 2)).get (by rfl)).2) (db := ((Source.Typed.inferN 2 Γ (Decode.num 8)).get (by rfl)).2) rfl rfl rfl rfl rfl rfl rfl rfl rfl m m
  simpa only [Option.isSome_map, Option.isSome_some] using congrArg Option.isSome h
end Solidity.Examples.Lowering.Total.AnnotatedExpr
