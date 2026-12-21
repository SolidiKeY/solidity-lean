import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr
import Solidity.Correctness.Lowering.Total.ArithmeticInference.Steps
import Solidity.Correctness.Lowering.Total.CalleeInference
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
  have h := Registered.infer_exp_assembled (T := T) (R := [powerEntry]) (Γ := Γ) (f := "#power") (args := [.binop .powW (.call "uint8" [.num 2]) (.num 8)]) (c := powerEntry) (s := .exp (u8 2) (Decode.num 8)) (n := 2)
    (da := ((Source.Typed.inferN 2 Γ (u8 2)).get (by rfl)).2) (db := ((Source.Typed.inferN 2 Γ (Decode.num 8)).get (by rfl)).2) rfl rfl rfl rfl rfl rfl rfl rfl rfl m m m true false
  simpa only [Option.isSome_map, Option.isSome_some] using congrArg Option.isSome h
open Decode.AnnotatedExpr
/-- Link the original wrapping child to its actual converted runtime occurrence. -/
example (T : Decode.Tables) (Γ : Source.Ctx) : Placement (active T Γ).2.val.provenance
    ((active T Γ).2.val.annotate activeMode)
    (Expr.mk (.binary .add (castArg true) (castArg false)) (activeMode.at [1, 0])) where
  path := [1, 0]
  occurrence := by change (Expr.mk _ activeMode).at [1, 0] = _; rw [active_term]; rfl
  rawPath := [0]
  original := wrapArgs[0]
  tree := (active T Γ).2.val.provenance.child ⟨0, by decide⟩
  origin := rfl
  checked := by
    change activeMode [1, 0] = ((Tree.decorate (fun path => path != [0]) [] (.call "#wrap" wrapArgs)).child ⟨0, by decide⟩).checked
    rw [Tree.child_decorate, Tree.checked_decorate]; rfl
/-- A collapsed registered spelling has no runtime child despite retained raw children. -/
example (T : Decode.Tables) (Γ : Source.Ctx) (m : Mode) : ((registered T Γ).annotate m).at [0] = none := rfl
/-- Argument containers route structural paths without inventing conversion expression nodes. -/
example {E Δ} : (Term.convArgs (Source.RConvArgs.cons (τ := .int Source.IntTy.u8) (byte false : Source.RExpr E Δ (.int Source.IntTy.u8)) (by rfl) .nil)).at [0] = some (.expr (byte false)) := rfl
example {E Δ} (t : Term E Δ) (p q : List Nat) : t.at (p ++ q) = t.at p >>= fun child => child.at q := Term.at_append t p q
/-- Pair helper equations retain complete computations and both evaluation orders. -/
example {E Δ} (G : Source.Glob E) (F : Source.Fr) :
    evalPair G F 3 (fun _ => true) (byte false : Source.RExpr E Δ (.int Source.IntTy.u8)) (byte false) =
      pure (.val (Source.intWrap Source.IntTy.u8 1), .val (Source.intWrap Source.IntTy.u8 1)) := by
  rw [evalPair_children G F 2 (fun _ => true) (byte false) (byte false) none true
    (pure (.val (Source.intWrap Source.IntTy.u8 1))) (pure (.val (Source.intWrap Source.IntTy.u8 1))) rfl rfl]
  cases G.pipeline <;> rfl
/-- Whole rational folding constructs an actual inferred literal and its EM equation. -/
example (T : Decode.Tables) (R : Registry) (Γ : Source.Ctx) : Nonempty (Literal T R Γ (.num 2)) := by
  rcases fold_literal (T := T) (R := R) (Γ := Γ) (e := fractional) (by rfl) with h | h
  · cases h
  · exact h
example {T R Γ out} (l : Literal T R Γ out) (m : Mode) (G : Source.Glob Γ.env) (F : Source.Fr)
    (n : Nat) (p : Source.FailureExecution.RuntimePlan) (known : Bool) :
    Source.Typed.inferN (n + 1) Γ l.source = some ⟨.rational l.value, l.typed⟩ ∧ ExprX T R out l.source ∧
      (Expr.mk l.typed.toR m).eval G F (n + 1) p known = pure (.const l.value) := ⟨l.inference n, l.spelling, l.eval m G F n p known⟩
/-- Missing values are padded, reordered values retain their original index. -/
example : namedSelections ["a", "b"] [.num 7] ["b", "a"] = [(none, .num 0), (some 0, .num 7)] := rfl
example : namedSelections ["a", "a"] [.num 7, .num 9] ["a", "a"] = [(some 0, .num 7), (some 0, .num 7)] := rfl
/-- The selected provenance projects to the unchanged producer's actual normalized arguments. -/
example : (.named "f" ["a", "b"] [.num 7] : RawExpr).orderNamed
    [("f", { params := [("b", .prim .uint), ("a", .prim .uint)], body := [] })] =
    .ok (.call "f" ((namedSelections ["a", "b"] [.num 7] ["b", "a"]).map Prod.snd)) := by
  apply orderNamed_selected _ "f" "f" _ _ _ { params := [("b", .prim .uint), ("a", .prim .uint)], body := [] } rfl rfl
  · simp [RawExpr.hasIncDec, RawExpr.any]
  · rfl
example {key ns args i} (h : namedOrigin key ns args = some i) :
    ∃ e, args[i]? = some e ∧ Semantics.lookupBy key (ns.zip args) = some e := namedOrigin_some h
example : (Semantics.lookupBy "b" (["a", "b"].zip [RawExpr.num 7])).getD (.num 0) = .num 0 := namedOrigin_none rfl
example (m : Mode) (b : Bool) (i : Nat) (path : List Nat) : namedMode m b (some i) path = m (i :: path) := namedMode_some m b i path
example (m : Mode) : namedMode m true none [0, 1] = true := rfl
/-- A declared modular name remains an ordinary call before argument recursion. -/
example : (.call "addmod" [.num 1, .num 2, .num 3] : RawExpr).orderNamed
    [("addmod", { params := [], body := [] })] = .ok (.call "addmod" [.num 1, .num 2, .num 3]) := rfl
/-- The fractional child is refused alone; division by zero remains unchanged. -/
example : (RawExpr.binop .div (.num 1) (.num 2)).foldConst = .error "a non-integral rational constant" := rfl
example : (RawExpr.binop .div (.num 1) (.num 0)).foldConst = .ok (.binop .div (.num 1) (.num 0)) := rfl
/-- Parent assembly preserves whole annotated children, including below real conversions. -/
example {E Δ σ τ} (a : Expr E Δ σ) (h : Source.Conv E.isBase E.mapFree σ τ) :
    (a.convert true h).at [0] = some ⟨σ, a⟩ := a.convert_child true h
example {E Δ τ} (a b : Expr E Δ τ) : (Expr.binary .add false a b).at [0] = some ⟨τ, a⟩ := Expr.binary_left .add false a b
example {E Δ τ} (a b : Expr E Δ τ) : (Expr.binary .add false a b).at [1] = some ⟨τ, b⟩ := Expr.binary_right .add false a b
example {E Δ σ τ} (a : Expr E Δ σ) (h : Source.Conv E.isBase E.mapFree σ τ)
    (G : Source.Glob E) (F : Source.Fr) (n : Nat) (p : Source.FailureExecution.RuntimePlan) (known : Bool) :
    (a.convert true h).eval G F (n + 1) p known = Source.withLibraryCalldata known τ
      (do Source.convRV {F with checked := true} n τ (← a.eval G F n p known)) := a.eval_convert G F n true h p known
example {E Δ τ} (a b : Expr E Δ τ) (G : Source.Glob E) (F : Source.Fr) (n : Nat)
    (p : Source.FailureExecution.RuntimePlan) (known : Bool) :
    (Expr.binary .add false a b).eval G F (n + 2) p known = Source.withLibraryCalldata known τ (do
      let (x, y) ← match G.pipeline with
        | .legacy => do let y ← b.eval G F n p known; let x ← a.eval G F n p known; pure (x, y)
        | .viaIR => do let x ← a.eval G F n p known; let y ← b.eval G F n p known; pure (x, y)
      return .val (← Source.EM.lift (Source.binVal false .add (← Source.getV x) (← Source.getV y)))) :=
  Expr.eval_binary G F n .add rfl false a b p known
/-- Named-struct refusal precedes the callback and preserves its complete failure. -/
example (C : Contract) [FreshNames] (rc : ElabRec C) (f : String) (ns : List String) (args : List RawExpr)
    (missing : C.structFields f = []) : hoistWith C rc (.named f ns args) =
      throw s!"{f}(\{…}): {f} is not a struct or a function declared before this one" := by
  rw [named_struct_eq, missing]; rfl
/-- Syntax-derived provenance sees wrapping even in unevaluated registered data. -/
example : ((Tree.fromRaw true (.call "#data" rawArgs)).child ⟨0, by decide⟩).checked = false := by
  rw [Tree.child_fromRaw, Tree.checked_fromRaw]; rfl
/-- A wrapping parent leaves an ordinary child checked. -/
example : ((Tree.fromRaw true (.binop .addW (.binop .add (.num 255) (.num 1)) (.num 0))).child ⟨0, by decide⟩).checked = true := by
  rw [Tree.child_fromRaw, Tree.checked_fromRaw]; rfl
/-- A nested wrapping child retains its own mode independently of its parent. -/
example : ((Tree.fromRaw true (.binop .add (.binop .mulW (.num 255) (.num 2)) (.num 0))).child ⟨0, by decide⟩).checked = false := by
  rw [Tree.child_fromRaw, Tree.checked_fromRaw]; rfl
example {E Δ τ σ} (a : Expr E Δ τ) (b : Expr E Δ σ) (h : σ.isAmount = true) :
    (Expr.shiftLike .exp false a b h).at [0] = some ⟨τ, a⟩ := Expr.shiftLike_left .exp false a b h
example {E Δ τ σ} (a : Expr E Δ τ) (b : Expr E Δ σ) (h : σ.isAmount = true) :
    (Expr.shiftLike .exp false a b h).at [1] = some ⟨σ, b⟩ := Expr.shiftLike_right .exp false a b h
/-- Power preserves pipeline order, then extracts the amount before the base value. -/
example {E Δ τ σ} (a : Expr E Δ τ) (b : Expr E Δ σ) (h : σ.isAmount = true)
    (G : Source.Glob E) (F : Source.Fr) (n : Nat) (p : Source.FailureExecution.RuntimePlan) (known : Bool) :
    (Expr.shiftLike .exp false a b h).eval G F (n + 2) p known = Source.withLibraryCalldata known τ (do
      let (x, y) ← match G.pipeline with
        | .legacy => do let y ← b.eval G F n p known; let x ← a.eval G F n p known; pure (x, y)
        | .viaIR => do let x ← a.eval G F n p known; let y ← b.eval G F n p known; pure (x, y)
      return .val (← Source.EM.lift (Source.shiftVal false .exp (← Source.EM.lift y.amount) (← Source.getV x)))) :=
  Expr.eval_shiftLike G F n .exp false a b h p known
/-- Actual registered power inference is evaluated, not replaced with a convenient typed tree. -/
private def power (T : Decode.Tables) (Γ : Source.Ctx) :=
  (Registered.infer T [powerEntry] Γ "#power" [.binop .powW (.call "uint8" [.num 2]) (.num 8)] 3 (fun path => path != [0])).get (by rfl)
example (T : Decode.Tables) (Γ : Source.Ctx) (G : Source.Glob Γ.env) (F : Source.Fr) :
    ((power T Γ).2.val.annotate (Mode.node false (fun _ => fun _ => true))).eval G F 6 =
      pure (.val (Source.intWrap Source.IntTy.u8 0)) := by
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩; cases pipeline <;> rfl
example (T : Decode.Tables) (Γ : Source.Ctx) (G : Source.Glob Γ.env) (F : Source.Fr) :
    ((power T Γ).2.val.annotate (fun _ => true)).eval G F 6 = Source.EM.lift (Source.panic .arithmetic) := by
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩; cases pipeline <;> rfl
example {E Δ τ} (c : Expr E Δ .bool) (a b : Expr E Δ τ) :
    (Expr.conditional true c a b).at [0] = some ⟨.bool, c⟩ ∧
    (Expr.conditional true c a b).at [1] = some ⟨τ, a⟩ ∧
    (Expr.conditional true c a b).at [2] = some ⟨τ, b⟩ :=
  ⟨Expr.conditional_test true c a b, Expr.conditional_yes true c a b, Expr.conditional_no true c a b⟩
/-- An unselected branch can panic without being executed. -/
example {E Δ} (G : Source.Glob E) (F : Source.Fr) (bad : Expr E Δ (.int Source.IntTy.u8)) :
    (Expr.conditional true ⟨.bool true, fun _ => true⟩ ⟨byte false, fun _ => true⟩ bad).eval G F 3 =
      pure (.val (Source.intWrap Source.IntTy.u8 1)) := by
  rw [Expr.eval_conditional]; rfl
/-- The right logical operand need not even have enough fuel when the left short-circuits. -/
example {E Δ} (G : Source.Glob E) (F : Source.Fr) (right : Expr E Δ .bool) :
    (Expr.binary .and true ⟨.bool false, fun _ => true⟩ right).eval G F 2 = pure (.val (.bool false)) := by
  rw [Expr.eval_logical G F 1 .and rfl]; rfl
/-- The same registered runtime power has its wrapping raw origin at argument zero. -/
example (T : Decode.Tables) (Γ : Source.Ctx) : Placement (power T Γ).2.val.provenance
    ((power T Γ).2.val.annotate (Mode.node false (fun _ => fun _ => true)))
    ((power T Γ).2.val.annotate (Mode.node false (fun _ => fun _ => true))) where
  path := []; occurrence := rfl
  rawPath := [0]; original := .binop .powW (.call "uint8" [.num 2]) (.num 8)
  tree := (power T Γ).2.val.provenance.child ⟨0, by decide⟩
  origin := rfl
  checked := by
    change false = ((Tree.decorate (fun path => path != [0]) [] (.call "#power" [.binop .powW (.call "uint8" [.num 2]) (.num 8)])).child ⟨0, by decide⟩).checked
    rw [Tree.child_decorate, Tree.checked_decorate]; rfl
private def conditionalEntry : CallSpelling := ⟨"#conditional", fun _ => some (.cond (.lit (.bool true)) (u8 1) (u8 2))⟩
/-- The selected inference really inserts mobile then common conversions in both branches. -/
example (T : Decode.Tables) (Γ : Source.Ctx) (m : Mode) :
    (Registered.infer T [conditionalEntry] Γ "#conditional" rawArgs 3 m).isSome = true := by
  have h := Registered.infer_conditional (T := T) (R := [conditionalEntry]) (Γ := Γ) (f := "#conditional") (args := rawArgs) (entry := conditionalEntry) (n := 2)
    (dc := Source.Typed.bool (Γ := Γ) true) (da := ((Source.Typed.inferN 2 Γ (u8 1)).get (by rfl)).2) (db := ((Source.Typed.inferN 2 Γ (u8 2)).get (by rfl)).2)
    rfl rfl rfl rfl rfl rfl m m m m true
  simpa only [Option.isSome_map, Option.isSome_some] using congrArg Option.isSome h
/-- Actual rational reduction retains value while reducing a noncanonical denominator. -/
example : (⟨1, 2, by decide⟩ : Source.Q).Eqv ⟨2, 4, by decide⟩ ∧ Nat.gcd (1 : Int).natAbs 2 = 1 := bounded_normalform (by rfl)
/-- The integral whole after a fractional intermediate has exactly the Source integer constant. -/
example : ((Source.Q.mul ⟨1, 2, by decide⟩ (Source.Q.ofInt 4)).bounded.get (by rfl)) = Source.Q.ofInt 2 := bounded_integer (a := Source.Q.mul ⟨1, 2, by decide⟩ (Source.Q.ofInt 4)) (by rfl) (by rfl)
private def syntaxData (T : Decode.Tables) (Γ : Source.Ctx) := (Registered.inferSyntax T [dataEntry] Γ "#data" rawArgs 1 true).get (by rw [Registered.inferSyntax_isSome]; rfl)
/-- Actual successful inference retains an opaque argument's syntax-derived wrapping flag. -/
example (T : Decode.Tables) (Γ : Source.Ctx) : ((syntaxData T Γ).2.val.child ⟨0, by decide⟩).checked = false := by
  change ((syntaxData T Γ).2.val.provenance.child ⟨0, by decide⟩).checked = false
  rw [(syntaxData T Γ).2.property.2, Tree.child_fromRaw, Tree.checked_fromRaw]; rfl
/-- Syntax-derived provenance projects to the very same actual registered power derivation. -/
example (T : Decode.Tables) (Γ : Source.Ctx) (m : Mode) :
    (Registered.inferSyntax T [powerEntry] Γ "#power"
      [.binop .powW (.call "uint8" [.num 2]) (.num 8)] 3 true).map
        (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate m⟩) =
      some (⟨(power T Γ).1, (power T Γ).2.val.annotate m⟩ : Σ τ, Expr Γ.env Γ.tys τ) := by
  rw [Registered.inferSyntax_annotate]; rfl
private def syntaxPower (T : Decode.Tables) (Γ : Source.Ctx) :=
  (Registered.inferSyntax T [powerEntry] Γ "#power"
    [.binop .powW (.call "uint8" [.num 2]) (.num 8)] 3 true).get (by rfl)
/-- The syntax-provenance constructor still wraps the actual power under both pipelines. -/
example (T : Decode.Tables) (Γ : Source.Ctx) (G : Source.Glob Γ.env) (F : Source.Fr) :
    ((syntaxPower T Γ).2.val.annotate (Mode.node false (fun _ => fun _ => true))).eval G F 6 =
      pure (.val (Source.intWrap Source.IntTy.u8 0)) := by
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩; cases pipeline <;> rfl
/-- A mode at a nonexistent argument slot cannot affect even reverse-order evaluation. -/
example {E Δ} (G : Source.Glob E) (F : Source.Fr) (n : Nat)
    (p : Source.FailureExecution.RuntimePlan) (known : Bool) :
    (Term.args (Source.RArgs.cons (.bool true) .nil) : Term E Δ).eval G F n (fun _ => true) p known true =
      (Term.args (Source.RArgs.cons (.bool true) .nil) : Term E Δ).eval G F n (fun path => path != [7]) p known true := by
  apply Term.eval_congr_modes
  intro path τ e occurrence
  cases path with
  | nil => simp [Term.at] at occurrence
  | cons i path =>
    cases i with
    | zero =>
      cases path with
      | nil => rfl
      | cons j path => simp [Term.at, Term.parts] at occurrence
    | succ i =>
      cases i with
      | zero => cases path <;> simp [Term.at, Term.parts] at occurrence
      | succ i => simp [Term.at, Term.parts] at occurrence
private def callCtx : Source.Ctx := { env := (Source.Syn.unit .nil).env, scope := none, locals := [] }
private def builtinEntry : CallSpelling := ⟨"#mod", fun
  | [.binop .addW (.call "uint8" [.num a]) (.call "uint8" [.num b]), .num y, .num k] =>
    some (.call (.ident "addmod") (.positional (.cons (.addSub .add (u8 a) (u8 b)) (.cons (Decode.num y) (.cons (Decode.num k) .nil)))))
  | _ => none⟩
private def builtinRaw := wrapArgs ++ [.num 1, .num 3]
private def builtinSyntax : Source.Syn (.list .expr) :=
  .cons (.addSub .add (u8 255) (u8 1)) (.cons (Decode.num 1) (.cons (Decode.num 3) .nil))
private def builtinArgs : Decode.AnnotatedExpr.Args callCtx.env callCtx.tys [.int Source.IntTy.u8, .rational (Source.Q.ofInt 1), .rational (Source.Q.ofInt 3)] :=
  Decode.AnnotatedExpr.Args.cons (Expr.binary .add false ⟨castArg true, fun _ => true⟩ ⟨castArg false, fun _ => true⟩)
    (Decode.AnnotatedExpr.Args.cons ⟨.const (Source.Q.ofInt 1), fun _ => true⟩ (Decode.AnnotatedExpr.Args.cons ⟨.const (Source.Q.ofInt 3), fun _ => true⟩ Decode.AnnotatedExpr.Args.nil))
private theorem builtin_inferred (T : Decode.Tables) :
    (Registered.infer T [builtinEntry] callCtx "#mod" builtinRaw 5 (fun _ => true)).map
      (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate (Expr.builtin true .addmod builtinArgs (by rfl)).mode⟩) =
      some (⟨.int Source.IntTy.u256, Expr.builtin true .addmod builtinArgs (by rfl)⟩ : Σ τ, Expr callCtx.env callCtx.tys τ) :=
  Registered.infer_builtin (da := ((Source.TypedArgs.inferN 4 callCtx builtinSyntax).get (by rfl)).2)
    rfl rfl rfl rfl rfl rfl (fun _ => true) builtinArgs.mode true
private def builtinActual (T : Decode.Tables) :=
  (Registered.inferSyntax T [builtinEntry] callCtx "#mod" builtinRaw 5 true).get (by
    have h := Registered.inferSyntax_annotate T [builtinEntry] callCtx "#mod" builtinRaw 5 true
      (Expr.builtin true .addmod builtinArgs (by rfl)).mode
    rw [builtin_inferred T] at h
    simpa only [Option.isSome_map, Option.isSome_some] using congrArg Option.isSome h)
/-- The used raw wrapping argument is the actual first expression below the builtin container. -/
example (T : Decode.Tables) : Placement (builtinActual T).2.val.provenance
    ((builtinActual T).2.val.annotate (Expr.builtin true .addmod builtinArgs (by rfl)).mode)
    (Expr.binary .add false ⟨castArg true, fun _ => true⟩ ⟨castArg false, fun _ => true⟩) where
  path := [0,0]
  occurrence := rfl
  rawPath := [0]
  original := builtinRaw[0]
  tree := (builtinActual T).2.val.child ⟨0, by decide⟩
  origin := rfl
  checked := by
    change false = ((Tree.fromRaw true (.call "#mod" builtinRaw)).child ⟨0, by decide⟩).checked
    rw [Tree.child_fromRaw, Tree.checked_fromRaw]; rfl
/-- Actual registered builtin arguments preserve wrapping below the real helper spine. -/
example (T : Decode.Tables) (G : Source.Glob callCtx.env) (F : Source.Fr) :
    ((builtinActual T).2.val.annotate (Expr.builtin true .addmod builtinArgs (by rfl)).mode).eval G F 8 =
      pure (.val (Source.intWrap Source.IntTy.u256 1)) := by
  change (Expr.builtin true .addmod builtinArgs (by rfl)).eval G F 8 = _
  rw [Expr.eval_builtin]; rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩; cases pipeline <;> rfl
/-- Changing only the registered parent cannot suppress a checked argument's overflow. -/
example (T : Decode.Tables) (G : Source.Glob callCtx.env) (F : Source.Fr) :
    ((builtinActual T).2.val.annotate (Mode.node false (fun _ => fun _ => true))).eval G F 8 =
      Source.EM.lift (Source.panic .arithmetic) := by
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩; cases pipeline <;> rfl
example : builtinArgs.at [0] = some ⟨_, Expr.binary .add false ⟨castArg true, fun _ => true⟩ ⟨castArg false, fun _ => true⟩⟩ :=
  Decode.AnnotatedExpr.Args.cons_head _ _
example : (Expr.builtin true .addmod builtinArgs (by rfl)).at [0,0] =
    some ⟨_, Expr.binary .add false ⟨castArg true, fun _ => true⟩ ⟨castArg false, fun _ => true⟩⟩ := Expr.builtin_head _ _ _ _ _
/-- RConvArgs adds real conversion evidence but no expression node around the argument. -/
example : (Term.convArgs (builtinArgs.term.convert (List.replicate 3 (.int Source.IntTy.u256)) (by rfl))).at [0] =
    some (.expr (Expr.binary .add false ⟨castArg true, fun _ => true⟩ ⟨castArg false, fun _ => true⟩).term) :=
  (Term.convert_occurrence builtinArgs.term (by rfl) [0] _).mpr rfl
/-- Forward and reverse helpers retain the same list shape and each child's actual fuel. -/
example (G : Source.Glob callCtx.env) (F : Source.Fr) (reverse : Bool) :
    builtinArgs.eval G F 6 none true reverse = pure (.cons (.val (Source.intWrap Source.IntTy.u8 0))
      (.cons (.const (Source.Q.ofInt 1)) (.cons (.const (Source.Q.ofInt 3)) .nil))) := by
  unfold builtinArgs; rw [Decode.AnnotatedExpr.Args.eval_cons]
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩; cases pipeline <;> cases reverse <;> rfl
/-- The inherited empty helper still times out at zero; annotation adds no fuel. -/
example {E Δ} (G : Source.Glob E) (F : Source.Fr) (p : Source.FailureExecution.RuntimePlan) (known reverse : Bool) :
    (Decode.AnnotatedExpr.Args.inherit F.checked (Source.RArgs.nil : Source.RArgs E Δ [])).eval G F 0 p known reverse =
      Source.EM.halt .timeout := by rw [Decode.AnnotatedExpr.Args.eval_inherit]; cases reverse <;> rfl
private def boolCallEntry (name target : String) : CallSpelling := ⟨name, fun
  | [.bool b] => some (.call (.ident target) (.positional (.cons (.lit (.bool b)) .nil)))
  | _ => none⟩
private def structCtx : Source.Ctx := { callCtx with env := (Source.Syn.unit (.cons
  (.topPart (.struct "S" (.structMember (.elem .bool) "a") .nil)) .nil)).env }
/-- A registered struct uses actual field-fit inference, including its conversion helper. -/
example (T : Decode.Tables) : (Registered.infer T [boolCallEntry "#S" "S"] structCtx "#S" [.bool true] 3 (fun _ => true)).isSome = true := by
  have h := Registered.infer_structNew (T := T) (R := [boolCallEntry "#S" "S"]) (Γ := structCtx) (f := "#S")
    (raw := [.bool true]) (entry := boolCallEntry "#S" "S") (g := "S") (n := 2) (fs := [("a", .bool)])
    (da := .cons (.bool true) .nil) rfl rfl rfl rfl rfl rfl rfl (fun _ => true) (fun _ => true)
  simpa only [Option.isSome_map, Option.isSome_some] using congrArg Option.isSome h
private def internalCtx : Source.Ctx := { callCtx with scope := some "C", env := (Source.Syn.unit (.cons
  (.contract false "C" .none .nil (.cons (.function (.ident "f")
    (.cons (.param (.elem .bool) none (some "a")) .nil) (some .internal) none .nil false none .nil
    (.some (.block .nil))) .nil)) .nil)).env }
/-- Registry and Source names differ; actual overload and signature guards choose the callee. -/
example (T : Decode.Tables) : (Registered.infer T [boolCallEntry "#f" "f"] internalCtx "#f" [.bool true] 3 (fun _ => true)).isSome = true := by
  have h := Registered.infer_internal (T := T) (R := [boolCallEntry "#f" "f"]) (Γ := internalCtx) (f := "#f")
    (raw := [.bool true]) (entry := boolCallEntry "#f" "f") (g := "f") (n := 2) (ps := [.bool]) (rs := [])
    (d := (internalCtx.functions "f")[0]'(by decide)) (da := .cons (.bool true) .nil)
    rfl rfl rfl rfl rfl (fun _ => true) (fun _ => true)
  simpa only [Option.isSome_map, Option.isSome_some] using congrArg Option.isSome h
private def directWrap : CallSpelling := ⟨"#direct", fun
  | [.binop .addW (.call "uint8" [.num a]) (.call "uint8" [.num b])] => some (.addSub .add (u8 a) (u8 b))
  | _ => none⟩
/-- The arithmetic constructor derives actual availability through both common conversions. -/
example (T : Decode.Tables) (Γ : Source.Ctx) :
    (Registered.inferSyntax T [directWrap] Γ "#direct" wrapArgs 3 true).isSome = true := by
  have h := Registered.infer_wrapping_arith (T := T) (R := [directWrap]) (Γ := Γ) (f := "#direct")
    (args := wrapArgs) (entry := directWrap) (a := .call "uint8" [.num 255]) (b := .call "uint8" [.num 1])
    (sa := u8 255) (sb := u8 1) (n := 2) (τ := .int Source.IntTy.u8)
    (da := ((Source.Typed.inferN 2 Γ (u8 255)).get (by rfl)).2)
    (db := ((Source.Typed.inferN 2 Γ (u8 1)).get (by rfl)).2)
    .add rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => true) (fun _ => true) true [0]
    (by simp [Tree.at, children, RawExpr.parts, Tree.child_fromRaw, wrapArgs, Decode.SuccessfulExpr.WrapOp.raw]) rfl rfl
  simpa only [Option.isSome_map, Option.isSome_some] using congrArg Option.isSome h.1
/-- The actual registered power result now constructs both used-child placements:
raw [0,0]/[0,1] become [0,0]/[1], and the same result wraps under both pipelines. -/
example (T : Decode.Tables) (Γ : Source.Ctx) (G : Source.Glob Γ.env) (F : Source.Fr) :
    let raw := [.binop .powW (.call "uint8" [.num 2]) (.num 8)]
    let da := ((Source.Typed.inferN 2 Γ (u8 2)).get (by rfl)).2
    let db := ((Source.Typed.inferN 2 Γ (Decode.num 8)).get (by rfl)).2
    ∃ built : Expr Γ.env Γ.tys (.int Source.IntTy.u8),
      (Registered.inferSyntax T [powerEntry] Γ "#power" raw 3 true).map
        (fun ⟨τ, r⟩ => ⟨τ, r.val.annotate built.mode⟩) = some (⟨_, built⟩ : Σ τ, Expr Γ.env Γ.tys τ) ∧
      (∃ p : Placement (Tree.fromRaw true (.call "#power" raw)) built ⟨da.toR, fun _ => true⟩,
        p.path = [0,0] ∧ p.rawPath = [0,0]) ∧
      (∃ p : Placement (Tree.fromRaw true (.call "#power" raw)) built ⟨db.toR, fun _ => true⟩,
        p.path = [1] ∧ p.rawPath = [0,1]) ∧
      built.eval G F 6 = pure (.val (Source.intWrap Source.IntTy.u8 0)) := by
  have h := Registered.infer_wrapping_pow (T := T) (R := [powerEntry]) (Γ := Γ) (f := "#power")
    (args := [.binop .powW (.call "uint8" [.num 2]) (.num 8)]) (entry := powerEntry)
    (a := .call "uint8" [.num 2]) (b := .num 8) (sa := u8 2) (sb := Decode.num 8) (n := 2)
    (da := ((Source.Typed.inferN 2 Γ (u8 2)).get (by rfl)).2)
    (db := ((Source.Typed.inferN 2 Γ (Decode.num 8)).get (by rfl)).2)
    rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => true) (fun _ => true) true [0]
    (by simp [Tree.at, children, RawExpr.parts, Tree.child_fromRaw]) rfl rfl
  refine ⟨_, h.1, h.2.1, h.2.2, ?_⟩
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩; cases pipeline <;> rfl
private def selectedWrap : RawExpr := .binop .addW (.num 1) (.binop .mul (.num 2) (.num 3))
private def selectedDecl : FunDecl := { params := [("b", .prim .uint), ("a", .prim .uint), ("b", .prim .uint)], body := [] }
/-- Declared addmod shadows modular dispatch; duplicate parameter names select the same raw wrapper. -/
example : namedStep [("addmod", selectedDecl)] (.named "addmod" ["a", "b", "b"] [.num 7, selectedWrap]) =
    .ok (.call "addmod" [selectedWrap, .num 7, selectedWrap]) :=
  named_step_selected _ _ _ _ _ selectedDecl rfl rfl (by simp [selectedDecl, selectedWrap, RawExpr.hasIncDec, RawExpr.any])
/-- Reordered duplicate selections preserve every descendant, not only the wrapper's root flag. -/
example (suffix : List Nat) :
    (Tree.fromRaw true (.call "addmod" [selectedWrap, .num 7, selectedWrap])).at (2 :: suffix) =
      (Tree.fromRaw true (.named "addmod" ["a", "b", "b"] [.num 7, selectedWrap])).at (1 :: suffix) :=
  named_selected_subtrees true "addmod" ["a", "b", "b"] [.num 7, selectedWrap] ["b", "a", "b"] 2 "b" rfl suffix
/-- A missing zipped value is the producer's synthetic zero, even when the name guard succeeds. -/
example : namedStep [("f", { params := [("b", .prim .uint)], body := [] })] (.named "f" ["b"] []) =
    .ok (.call "f" [.num 0]) :=
  named_step_selected [("f", { params := [("b", .prim .uint)], body := [] })]
    "f" "f" ["b"] [] { params := [("b", .prim .uint)], body := [] } rfl rfl rfl
example (suffix : List Nat) :
    (Tree.fromRaw true (.call "f" [.num 0])).at (0 :: suffix) = (Tree.fromRaw true (.num 0)).at suffix :=
  named_selected_subtrees true "f" ["b"] [] ["b"] 0 "b" rfl suffix
/-- A helper prefix is not an expression even when a longer path reaches one. -/
example {E Δ σ σs τ} (checked : Bool) (b : Source.Builtin)
    (a : Expr E Δ σ) (rest : Decode.AnnotatedExpr.Args E Δ σs)
    (fit : b.callTy E.isBase E.mapFree (σ :: σs) = some τ) :
    (Expr.builtin checked b (.cons a rest) fit).at [0] = none ∧
      (Expr.builtin checked b (.cons a rest) fit).at [0,0] = some ⟨σ, a⟩ := ⟨rfl, rfl⟩
/-- Compose through an actual inferred registered wrapper and its inserted conversion.
The checked cast retains its entire mode below the unchecked arithmetic child. -/
example (T : Decode.Tables) (Γ : Source.Ctx) :
    ∃ p : Placement (active T Γ).2.val.provenance ((active T Γ).2.val.annotate activeMode)
        (⟨castByte true, fun _ => true⟩ : Expr Γ.env Γ.tys (.int Source.IntTy.u8)),
      p.path = [1,0,0,0] ∧ p.rawPath = [0,0] := by
  let child : Expr Γ.env Γ.tys (.int Source.IntTy.u8) :=
    ⟨.binary .add (castArg true) (castArg false), activeMode.at [1,0]⟩
  let outer : Placement (active T Γ).2.val.provenance ((active T Γ).2.val.annotate activeMode) child :=
    { path := [1,0], occurrence := by change (Expr.mk _ activeMode).at [1,0] = _; rw [active_term]; rfl
      rawPath := [0], original := wrapArgs[0], tree := (active T Γ).2.val.provenance.child ⟨0, by decide⟩
      origin := rfl, checked := by
        change activeMode [1,0] = ((Tree.decorate (fun path => path != [0]) [] (.call "#wrap" wrapArgs)).child ⟨0, by decide⟩).checked
        rw [Tree.child_decorate, Tree.checked_decorate]; rfl }
  let inner : Placement outer.tree child (⟨castByte true, fun _ => true⟩ : Expr Γ.env Γ.tys (.int Source.IntTy.u8)) :=
    { path := [0,0], occurrence := rfl
      rawPath := [0], original := .call "uint8" [.num 255], tree := outer.tree.child ⟨0, by change 0 < 2; decide⟩
      origin := rfl, checked := by
        change true = (((Tree.decorate (fun path => path != [0]) [] (.call "#wrap" wrapArgs)).child ⟨0, by decide⟩).child ⟨0, by change 0 < 2; decide⟩).checked
        rw [Tree.child_decorate, Tree.child_decorate, Tree.checked_decorate]; rfl }
  exact ⟨outer.compose inner, outer.compose_paths inner⟩
/-- A lvalue annotation retains the exact Source helper at every horizon and calldata mode. -/
example {E Δ τ} (G : Source.Glob E) (F : Source.Fr) (n : Nat) (lhs : Source.RLVal E Δ τ)
    (p : Source.FailureExecution.RuntimePlan) (known : Bool) :
    (LValue.mk lhs (fun _ => F.checked)).eval G F n p known = Source.evalLoc G F n lhs p known :=
  LValue.eval_inherit G F n lhs p known
/-- Actual assignment inference inserts a conversion before the RHS, not before the lvalue. -/
example {E Δ σ τ} (checked ambient : Bool) (lhs : LValue E Δ τ) (rhs : Expr E Δ σ)
    (fit : Source.Conv E.isBase E.mapFree σ τ) :
    (Expr.assign checked lhs (rhs.convert ambient fit)).at [1,0] = some ⟨σ, rhs⟩ ∧
      (Term.expr (Expr.assign checked lhs (rhs.convert ambient fit)).term).at [0] = some (.lval lhs.term) ∧
      (Expr.assign checked lhs (rhs.convert ambient fit)).mode.child 0 = lhs.mode :=
  ⟨(Expr.at_after (Expr.assign_rhs checked lhs (rhs.convert ambient fit)) [0]).trans
    (Expr.convert_child ambient rhs fit), Expr.assign_lvalue checked lhs (rhs.convert ambient fit)⟩
private def assignmentCtx : Source.Ctx := callCtx.push "x" (.int Source.IntTy.u8)
private def assignmentEntry : CallSpelling := ⟨"#assignment", fun
  | [.binop .addW (.call "uint8" [.num a]) (.call "uint8" [.num b])] =>
    some (.assign .assign (.ident "x") (.addSub .add (u8 a) (u8 b)))
  | _ => none⟩
private def assignment (T : Decode.Tables) :=
    (Registered.inferSyntax T [assignmentEntry] assignmentCtx "#assignment" wrapArgs 4 true).get (by
  have h := Registered.infer_assign (T := T) (R := [assignmentEntry]) (Γ := assignmentCtx)
    (f := "#assignment") (raw := wrapArgs) (entry := assignmentEntry) (n := 3)
    (lhs := ((Source.LVal.inferN 3 assignmentCtx (.ident "x")).get (by rfl)).2)
    (rhs := ((Source.Typed.inferN 3 assignmentCtx (.addSub .add (u8 255) (u8 1))).get (by rfl)).2)
    rfl rfl rfl rfl rfl rfl (fun _ => true) (Mode.node false (fun _ => fun _ => true)) true true
  simpa only [Option.isSome_map, Option.isSome_some] using congrArg Option.isSome h)
private theorem assignment_term (T : Decode.Tables) : (assignment T).2.val.typed.toR =
    (.assign (.local .here) (.conv (.binary .add (castArg true) (castArg false)) (.inl rfl)) :
      Source.RExpr assignmentCtx.env assignmentCtx.tys (.int Source.IntTy.u8)) := rfl
private def assignmentMode : Mode := Mode.node true (fun i => if i = 0 then fun _ => true
  else Mode.node true (fun _ => Mode.node false (fun _ => fun _ => true)))
private def assignmentRhs : Expr assignmentCtx.env assignmentCtx.tys (.int Source.IntTy.u8) :=
  (Expr.binary .add false ⟨castArg true, fun _ => true⟩ ⟨castArg false, fun _ => true⟩).convert true (.inl rfl)
private theorem assignment_rhs_eval (G : Source.Glob assignmentCtx.env) (F : Source.Fr) :
    assignmentRhs.eval G F 7 none true = pure (.val (Source.intWrap Source.IntTy.u8 0)) := by
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩; cases pipeline <;> rfl
private theorem assignment_built (T : Decode.Tables) :
    (assignment T).2.val.annotate assignmentMode = Expr.assign true ⟨.local .here, fun _ => true⟩ assignmentRhs := by
  change Expr.mk (assignment T).2.val.typed.toR assignmentMode = _
  rw [assignment_term]
  simp [Expr.assign, assignmentRhs, Expr.convert, Expr.binary, assignmentMode, Mode.node]
/-- The actual registered result wraps its RHS, then writes and returns zero under both pipelines. -/
example (T : Decode.Tables) (G : Source.Glob assignmentCtx.env) (F : Source.Fr) :
    ((assignment T).2.val.annotate assignmentMode).eval G F 8 = (do
      Source.writeLoc F 7 (.local .here) (Source.intWrap Source.IntTy.u8 0)
      pure (.val (Source.intWrap Source.IntTy.u8 0))) := by
  rw [assignment_built, Expr.eval_assign, assignment_rhs_eval]
  rfl
/-- Parent assignment mode alone cannot turn a checked overflowing RHS into a write. -/
example (T : Decode.Tables) (G : Source.Glob assignmentCtx.env) (F : Source.Fr) :
    ((assignment T).2.val.annotate (Mode.node false (fun _ => fun _ => true))).eval G F 8 =
      Source.EM.lift (Source.panic .arithmetic) := by
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩; cases pipeline <;> rfl
/-- RHS failure precedes every location computation, even for an arbitrary annotated lvalue. -/
example {E Δ} (G : Source.Glob E) (F : Source.Fr) (lhs : LValue E Δ (.int Source.IntTy.u8)) :
    (Expr.assign false lhs (Expr.binary .add true ⟨byte true, fun _ => true⟩
      ⟨byte false, fun _ => true⟩)).eval G F 6 = Source.EM.lift (Source.panic .arithmetic) := by
  rw [Expr.eval_assign]
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩; cases pipeline <;> rfl
private def copyCtx : Source.Ctx := {callCtx with locals :=
  [("xs", .array .storage (.array .storage (.int Source.IntTy.u256) none) none),
   ("ys", .array .memory (.int Source.IntTy.u256) none)]}
private def copyTarget : Source.Syn .expr := .index (.ident "xs") (.some (Decode.num 1))
private def copyEntry : CallSpelling := ⟨"#copy", fun _ => some (.assign .assign copyTarget (.ident "ys"))⟩
/-- Actual registered copy inference uses different source/target locations and no RHS conversion. -/
private def copyAssignment (T : Decode.Tables) :=
    (Registered.inferSyntax T [copyEntry] copyCtx "#copy" rawArgs 4 true).get (by
  have h := Registered.infer_assignCopy (T := T) (R := [copyEntry]) (Γ := copyCtx)
    (f := "#copy") (raw := rawArgs) (entry := copyEntry) (n := 3)
    (lhs := ((Source.LVal.inferN 3 copyCtx copyTarget).get (by rfl)).2)
    (rhs := ((Source.Typed.inferN 3 copyCtx (.ident "ys")).get (by rfl)).2)
    rfl rfl rfl rfl rfl rfl rfl (fun _ => true) (fun _ => true) true true
  simpa only [Option.isSome_map, Option.isSome_some] using congrArg Option.isSome h)
example (T : Decode.Tables) (m : Mode) :
    ((copyAssignment T).2.val.annotate m).at [1] = some
      ⟨.array .memory (.int Source.IntTy.u256) none, ⟨.local (.there .here), m.child 1⟩⟩ := rfl
/-- The inferred copy's inherited mode recovers the complete Source computation at every horizon. -/
example (T : Decode.Tables) (G : Source.Glob copyCtx.env) (F : Source.Fr) (n : Nat)
    (p : Source.FailureExecution.RuntimePlan) (known : Bool) :
    ((copyAssignment T).2.val.annotate (fun _ => F.checked)).eval G F n p known =
      Source.evalE G F n (copyAssignment T).2.val.typed.toR p known :=
  Expr.eval_inherit G F n _ p known
example {E Γ τ σ} (checked : Bool) (lhs : LValue E Γ τ) (rhs : Expr E Γ σ)
    (copies : σ.copiesTo τ = true) :
    (Expr.assignCopy checked lhs rhs copies).at [1] = some ⟨σ, rhs⟩ :=
  (Expr.assignCopy_children checked lhs rhs copies).2.2
example {E Γ τ σ} (G : Source.Glob E) (F : Source.Fr) (checked : Bool)
    (lhs : LValue E Γ τ) (rhs : Expr E Γ σ) (copies : σ.copiesTo τ = true) :
    (Expr.assignCopy checked lhs rhs copies).eval G F 1 none true = Source.EM.halt .timeout := by
  rw [Expr.eval_assignCopy]
  rfl
private def compoundEntry : CallSpelling := ⟨"#compound", fun _ =>
  some (.assign .div (.ident "x") (Decode.num 0))⟩
/-- Division by zero remains admitted by actual compound inference; runtime success is not asserted. -/
private def compoundAssignment (T : Decode.Tables) :=
    (Registered.inferSyntax T [compoundEntry] assignmentCtx "#compound" rawArgs 3 true).get (by
  have h := Registered.infer_compound (T := T) (R := [compoundEntry]) (Γ := assignmentCtx)
    (f := "#compound") (raw := rawArgs) (entry := compoundEntry) (n := 2)
    (lhs := ((Source.LVal.inferN 2 assignmentCtx (.ident "x")).get (by rfl)).2)
    (rhs := ((Source.Typed.inferN 2 assignmentCtx (Decode.num 0)).get (by rfl)).2)
    .div (by decide) rfl rfl rfl rfl rfl (fun _ => true) (fun _ => true) true true
  simpa only [Option.isSome_map, Option.isSome_some] using congrArg Option.isSome h)
example (T : Decode.Tables) (m : Mode) :
    ((compoundAssignment T).2.val.annotate m).at [1] = some
      ⟨.rational (Source.Q.ofInt 0), ⟨.const _, m.child 1⟩⟩ := rfl
example {E Γ τ σ} (op : Source.AssignOp) (checked : Bool) (lhs : LValue E Γ τ)
    (rhs : Expr E Γ σ) (fits : op.fits E.isBase E.mapFree σ τ = true) :
    (Expr.compound op checked lhs rhs fits).at [1] = some ⟨σ, rhs⟩ :=
  (Expr.compound_children op checked lhs rhs fits).2.2
/-- Even an unchecked compound cannot suppress a checked RHS failure before reading its lvalue. -/
example {E Δ} (G : Source.Glob E) (F : Source.Fr) (lhs : LValue E Δ (.int Source.IntTy.u8)) :
    (Expr.compound .add false lhs (Expr.binary .add true ⟨byte true, fun _ => true⟩
      ⟨byte false, fun _ => true⟩) rfl).eval G F 6 = Source.EM.lift (Source.panic .arithmetic) := by
  rw [Expr.eval_compound]
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩; cases pipeline <;> rfl
private def prefixEntry (inc : Bool) : CallSpelling := ⟨"#prefix", fun _ =>
  some (.unaryPrefix (if inc then .inc else .dec) (.ident "x"))⟩
private def suffixEntry (op : Source.SuffixOp) : CallSpelling := ⟨"#suffix", fun _ =>
  some (.unarySuffix op (.ident "x"))⟩
private def prefixUpdate (T : Decode.Tables) (inc : Bool) :=
    (Registered.inferSyntax T [prefixEntry inc] assignmentCtx "#prefix" rawArgs 3 true).get (by
  have h := Registered.infer_prefixUpdate (T := T) (R := [prefixEntry inc]) (Γ := assignmentCtx)
    (f := "#prefix") (raw := rawArgs) (entry := prefixEntry inc) (n := 2)
    (lhs := ((Source.LVal.inferN 2 assignmentCtx (.ident "x")).get (by rfl)).2)
    inc rfl rfl rfl rfl (fun _ => true) true true
  simpa only [Option.isSome_map, Option.isSome_some] using congrArg Option.isSome h)
private def suffixUpdate (T : Decode.Tables) (op : Source.SuffixOp) :=
    (Registered.inferSyntax T [suffixEntry op] assignmentCtx "#suffix" rawArgs 3 true).get (by
  have h := Registered.infer_suffixUpdate (T := T) (R := [suffixEntry op]) (Γ := assignmentCtx)
    (f := "#suffix") (raw := rawArgs) (entry := suffixEntry op) (n := 2)
    (lhs := ((Source.LVal.inferN 2 assignmentCtx (.ident "x")).get (by rfl)).2)
    op rfl rfl rfl rfl (fun _ => true) true true
  simpa only [Option.isSome_map, Option.isSome_some] using congrArg Option.isSome h)
/-- Actual registered prefix increment writes and returns eight from seven, preserving all other state. -/
example (T : Decode.Tables) (G : Source.Glob assignmentCtx.env) (F : Source.Fr) (s : Source.St assignmentCtx.env) :
    (((prefixUpdate T true).2.val.annotate (fun _ => true)).eval G F 2).run
      (.cons (Source.intWrap Source.IntTy.u8 7) .nil, s) =
      (.ok (.val (Source.intWrap Source.IntTy.u8 8)), (.cons (Source.intWrap Source.IntTy.u8 8) .nil, s)) := rfl
/-- Actual postfix increment writes eight but returns seven. -/
example (T : Decode.Tables) (G : Source.Glob assignmentCtx.env) (F : Source.Fr) (s : Source.St assignmentCtx.env) :
    (((suffixUpdate T .inc).2.val.annotate (fun _ => true)).eval G F 2).run
      (.cons (Source.intWrap Source.IntTy.u8 7) .nil, s) =
      (.ok (.val (Source.intWrap Source.IntTy.u8 7)), (.cons (Source.intWrap Source.IntTy.u8 8) .nil, s)) := rfl
example {E Γ τ} (inc pre checked : Bool) (lhs : LValue E Γ τ) :
    (Expr.incDec inc pre checked lhs).mode.child 0 = lhs.mode :=
  (Expr.incDec_lvalue inc pre checked lhs).2
/-- The full kernel at insufficient helper fuel times out before reading or writing. -/
example {E Γ τ} (G : Source.Glob E) (F : Source.Fr) (inc pre checked : Bool) (lhs : LValue E Γ τ) :
    (Expr.incDec inc pre checked lhs).eval G F 1 none true = Source.EM.halt .timeout := by
  rw [Expr.eval_incDec]
  rfl
/-- Actual prefix decrement writes and returns six from seven. -/
example (T : Decode.Tables) (G : Source.Glob assignmentCtx.env) (F : Source.Fr) (s : Source.St assignmentCtx.env) :
    (((prefixUpdate T false).2.val.annotate (fun _ => true)).eval G F 2).run
      (.cons (Source.intWrap Source.IntTy.u8 7) .nil, s) =
      (.ok (.val (Source.intWrap Source.IntTy.u8 6)), (.cons (Source.intWrap Source.IntTy.u8 6) .nil, s)) := rfl
/-- Checked overflow fails before the local write, preserving locals and the complete machine state. -/
example (T : Decode.Tables) (G : Source.Glob assignmentCtx.env) (F : Source.Fr) (s : Source.St assignmentCtx.env) :
    (((suffixUpdate T .inc).2.val.annotate (fun _ => true)).eval G F 2).run
      (.cons (Source.intWrap Source.IntTy.u8 255) .nil, s) =
      (.error (.revert (Source.panicData .arithmetic)), (.cons (Source.intWrap Source.IntTy.u8 255) .nil, s)) := rfl
private def deleteEntry : CallSpelling := ⟨"#delete", fun _ => some (.unaryPrefix .delete (.ident "x"))⟩
private def deletion (T : Decode.Tables) :=
    (Registered.inferSyntax T [deleteEntry] assignmentCtx "#delete" rawArgs 3 true).get (by
  have h := Registered.infer_delete (T := T) (R := [deleteEntry]) (Γ := assignmentCtx)
    (f := "#delete") (raw := rawArgs) (entry := deleteEntry) (n := 2)
    (lhs := ((Source.LVal.inferN 2 assignmentCtx (.ident "x")).get (by rfl)).2)
    rfl rfl rfl rfl rfl (fun _ => true) true true
  simpa only [Option.isSome_map, Option.isSome_some] using congrArg Option.isSome h)
/-- The actual registered deletion zeroes its local and returns unit, preserving all other state. -/
example (T : Decode.Tables) (G : Source.Glob assignmentCtx.env) (F : Source.Fr) (s : Source.St assignmentCtx.env) :
    (((deletion T).2.val.annotate (fun _ => true)).eval G F 2).run
      (.cons (Source.intWrap Source.IntTy.u8 7) .nil, s) =
      (.ok Source.RVal.unit, (.cons (Source.intWrap Source.IntTy.u8 0) .nil, s)) := rfl
/-- Actual mapping refusal is retained even though lvalue lookup succeeds. -/
example (T : Decode.Tables) :
    (Registered.inferSyntax T [deleteEntry]
      (callCtx.push "x" (.mapping (.int Source.IntTy.u256) (.int Source.IntTy.u8)))
      "#delete" rawArgs 3 true).isNone = true := rfl
/-- Nonmapping storage-reference locals retain the separate local-reference refusal. -/
example (T : Decode.Tables) :
    (Registered.inferSyntax T [deleteEntry]
      (callCtx.push "x" (.array .storage (.int Source.IntTy.u8) none))
      "#delete" rawArgs 3 true).isNone = true := rfl
example {E Γ τ} (checked : Bool) (lhs : LValue E Γ τ) :
    (Expr.delete checked lhs).mode.child 0 = lhs.mode := (Expr.delete_lvalue checked lhs).2
/-- Insufficient location fuel prevents deletion effects. -/
example {E Γ τ} (G : Source.Glob E) (F : Source.Fr) (checked : Bool) (lhs : LValue E Γ τ) :
    (Expr.delete checked lhs).eval G F 1 none true = Source.EM.halt .timeout := by
  rw [Expr.eval_delete]
  rfl
/-- Source normalizes the sign; raw division may retain a negative denominator. -/
example : (Source.Q.mk (-1) 2 (by decide)).num * (1 * (-2)) =
    (1 * 1) * ((Source.Q.mk (-1) 2 (by decide)).den : Int) :=
  div_cross (a := .ofInt 1) (b := .ofInt (-2)) rfl rfl rfl
/-- The unreduced raw pair4/2 relates to actual bounded Source2/1 without identifying their fields. -/
example : (Source.Q.ofInt 2).num * 2 = 4 * ((Source.Q.ofInt 2).den : Int) ∧
    Nat.gcd (Source.Q.ofInt 2).num.natAbs (Source.Q.ofInt 2).den = 1 :=
  bounded_cross (a := ⟨4, 2, by decide⟩) rfl rfl
/-- A registration may generate ABI type syntax while retaining opaque original arguments. -/
-- solc 0.8.38 requires a tuple of types (error 6444), so `(bool)` is a one-element tuple.
private def abiDecodeTypes : Source.Syn .expr := .tuple (.some (.elemType .bool (by decide))) .nil
private def abiDecodeEntry (bs : List UInt8) : CallSpelling := ⟨"#decode", fun _ =>
  some (.call (.member (.ident "abi") "decode")
    (.positional (.cons (.lit (.hexStr bs)) (.cons abiDecodeTypes .nil))))⟩
private def abiRegistered (T : Decode.Tables) (bs : List UInt8) :=
  (Registered.inferSyntax T [abiDecodeEntry bs] callCtx "#decode" rawArgs 2 true).get
    (by rw [Registered.inferSyntax_isSome]; rfl)
private def abiChosen (T : Decode.Tables) (bs : List UInt8) (m : Mode) :
    Expr callCtx.env callCtx.tys .bool :=
  (abiRegistered T bs).2.val.annotate (Mode.node false (fun _ => m))
/-- The selected derivation is exactly the data-only resolved constructor. -/
private theorem abiChosen_eq (T : Decode.Tables) (bs : List UInt8) (m : Mode) :
    abiChosen T bs m = Expr.abiDecode false
      (⟨.str bs, m⟩ : Expr callCtx.env callCtx.tys (.stringLit bs))
      (τs := [.bool]) rfl rfl := rfl
/-- Static type syntax refuses value inference despite successful registered parent inference. -/
example : Source.Typed.inferN 8 callCtx abiDecodeTypes = none := rfl
example (bs : List UInt8) : Source.TypedArgs.inferN 8 callCtx
    (.cons (.lit (.hexStr bs)) (.cons abiDecodeTypes .nil)) = none := rfl
/-- The actual registered data child retains every suffix mode; metadata has no slot. -/
example (T : Decode.Tables) (bs : List UInt8) (m : Mode) (suffix : List Nat) :
    (abiChosen T bs m).at [0] = some ⟨.stringLit bs, ⟨.str bs, m⟩⟩ ∧
    (abiChosen T bs m).at (1 :: suffix) = none := by
  rw [abiChosen_eq]
  exact ⟨Expr.abiDecode_data false _ rfl rfl,
    Expr.abiDecode_no_type_child false _ rfl rfl suffix⟩
private theorem abiChosen_eval (T : Decode.Tables) (bs : List UInt8) (m : Mode)
    (G : Source.Glob callCtx.env) (F : Source.Fr) (n : Nat)
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool) :
    (abiChosen T bs m).eval G F (n + 2) plan known = Source.abiDecodeData bs [.bool] := by
  rw [abiChosen_eq, Expr.eval_abiDecode]
  cases known <;> rfl
/-- The chosen registered derivation preserves the complete malformed-data revert. -/
example (T : Decode.Tables) (m : Mode) (G : Source.Glob callCtx.env) (F : Source.Fr)
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool) :
    (abiChosen T [] m).eval G F 2 plan known = Source.EM.halt (.revert []) := by
  cases known <;> rfl
/-- The same actual registered result decodes a complete Boolean word successfully. -/
example (T : Decode.Tables) (m : Mode) (G : Source.Glob callCtx.env) (F : Source.Fr)
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool) :
    (abiChosen T (List.replicate 31 0 ++ [1]) m).eval G F 3 plan known =
      pure (.val (.bool true)) := by
  have word : Source.wordAt (List.replicate 31 0 ++ [1]) 0 = 1 := by decide
  have size : ¬ (List.replicate 31 (0 : UInt8) ++ [1]).length < 32 * ([.bool] : List Source.STy).length := by decide
  rw [abiChosen_eval T _ m G F 1, Source.abiDecodeData, if_neg size]
  simp only [Source.decodeArgs, Source.decodeArg, word, Source.decodeWord, Source.decodeElemWord]
  rfl
/-- Helper fuel remains observable before decoding; no additional type child is run. -/
example (T : Decode.Tables) (m : Mode) (G : Source.Glob callCtx.env) (F : Source.Fr) :
    (abiChosen T [] m).eval G F 1 = Source.EM.halt .timeout := rfl
/-- The public kernel applies at arbitrary predecessor fuel and preserves child modes. -/
example {E Γ σ} {τs : List Source.STy} (G : Source.Glob E) (F : Source.Fr) (n : Nat) (checked : Bool)
    (data : Expr E Γ σ) (source : σ.decodeSrc = true)
    (allowed : τs.all (Source.STy.decodable E) = true) :
    (Expr.abiDecode checked data source allowed).eval G F (n + 1) =
      Source.withLibraryCalldata true (Source.STy.ret τs) (do
        let v ← data.eval G F n
        Source.abiDecodeData (← Source.bytesOfRV {F with checked := checked} n v) τs) :=
  Expr.eval_abiDecode G F n checked data source allowed none true
/-- Registered encoding can generate value arguments from opaque raw provenance. -/
private def abiEncodeEntry : CallSpelling := ⟨"#encode", fun _ =>
  some (.call (.member (.ident "abi") "encodePacked")
    (.positional (.cons (.lit (.bool true)) .nil)))⟩
private def abiEncoded (T : Decode.Tables) (m : Mode) :
    Expr callCtx.env callCtx.tys (.bytes .memory) :=
  ((Registered.inferSyntax T [abiEncodeEntry] callCtx "#encode" rawArgs 3 true).get
    (by rw [Registered.inferSyntax_isSome]; rfl)).2.val.annotate
      (Mode.node false (fun _ => m))
private theorem abiEncoded_eq (T : Decode.Tables) (m : Mode) :
    abiEncoded T m = Expr.abiEncode false .encodePacked
      (⟨.cons (.bool true) .nil, m⟩ : Decode.AnnotatedExpr.Args callCtx.env callCtx.tys [.bool]) := rfl
/-- A namespace has no standalone value inference although the registered call succeeds. -/
example : Source.Typed.inferN 8 callCtx (.ident "abi") = none := rfl
/-- The real argument has its full suffix mode; the container is not an expression. -/
example (T : Decode.Tables) (m : Mode) :
    (abiEncoded T m).at [0,0] = some ⟨.bool, ⟨.bool true, m.child 0⟩⟩ ∧
      (abiEncoded T m).at [0] = none := by
  rw [abiEncoded_eq]
  constructor <;> rw [Expr.abiEncode_at] <;> rfl
/-- The registered helper query retains both the actual list and its complete mode. -/
example (T : Decode.Tables) (m : Mode) :
    (Term.expr (abiEncoded T m).term).at [0] = some (.args (.cons (.bool true) .nil)) ∧
      (abiEncoded T m).mode.child 0 = m := by
  rw [abiEncoded_eq]
  exact Expr.abiEncode_args false .encodePacked _
/-- The chosen registered derivation performs the actual memory allocation. -/
example (T : Decode.Tables) (m : Mode) (G : Source.Glob callCtx.env) (F : Source.Fr)
    (plan : Source.FailureExecution.RuntimePlan) (known : Bool) :
    (abiEncoded T m).eval G F 3 plan known =
      (do pure (.val (← Source.allocRef (Source.Data.bytes (l := .memory) [1])))) := by
  rw [abiEncoded_eq, Expr.eval_abiEncode]
  cases known <;> rfl
/-- Encoding retains the list helper tick, including the empty tail's fuel check. -/
example (T : Decode.Tables) (m : Mode) (G : Source.Glob callCtx.env) (F : Source.Fr) :
    (abiEncoded T m).eval G F 2 = Source.EM.halt .timeout := by
  rw [abiEncoded_eq, Expr.eval_abiEncode]
  rfl
/-- Registered payment syntax retains opaque raw data and the real amount conversion. -/
private def paymentCtx : Source.Ctx := callCtx.push "recipient" (.address true)
private def paymentEntry (send : Bool) : CallSpelling := ⟨"#pay", fun _ =>
  some (.call (.member (.ident "recipient") (if send then "send" else "transfer"))
    (.positional (.cons (Decode.num 1) .nil)))⟩
private def paymentChosen (T : Decode.Tables) (send : Bool) (ma mv : Mode) :
    Expr paymentCtx.env paymentCtx.tys (if send then .bool else .tuple []) :=
  match send with
  | false => ((Registered.inferSyntax T [paymentEntry false] paymentCtx "#pay" rawArgs 3 true).get
      (by rw [Registered.inferSyntax_isSome]; rfl)).2.val.annotate
      (Mode.node false (fun i => if i = 0 then ma else Mode.node true (fun _ => mv)))
  | true => ((Registered.inferSyntax T [paymentEntry true] paymentCtx "#pay" rawArgs 3 true).get
      (by rw [Registered.inferSyntax_isSome]; rfl)).2.val.annotate
      (Mode.node false (fun i => if i = 0 then ma else Mode.node true (fun _ => mv)))
private def paymentRecipient (ma : Mode) : Expr paymentCtx.env paymentCtx.tys (.address true) :=
  ⟨.local .here, ma⟩
private def paymentAmount (mv : Mode) : Expr paymentCtx.env paymentCtx.tys (.int Source.IntTy.u256) :=
  (⟨.const (Source.Q.ofInt 1), mv⟩ : Expr _ _ _).convert true (.inl rfl)
private theorem paymentChosen_eq (T : Decode.Tables) (send : Bool) (ma mv : Mode) :
    paymentChosen T send ma mv = Expr.payment send false (paymentRecipient ma) (paymentAmount mv) := by
  cases send <;> rfl
/-- The selected result contains the actual receiver and converted amount, with independent modes. -/
example (T : Decode.Tables) (send : Bool) (ma mv : Mode) :
    (paymentChosen T send ma mv).at [0] = some ⟨.address true, paymentRecipient ma⟩ ∧
      (paymentChosen T send ma mv).at [1] = some ⟨.int Source.IntTy.u256, paymentAmount mv⟩ := by
  rw [paymentChosen_eq]
  exact Expr.payment_children send false _ _
/-- Both pipelines reach the depth refusal; send returns false while transfer reverts. -/
example (T : Decode.Tables) (send : Bool) (ma mv : Mode) (G : Source.Glob paymentCtx.env)
    (F : Source.Fr) (state : Source.St paymentCtx.env) (address : Solidity.Roadmap.Address) :
    ((paymentChosen T send ma mv).eval G {F with depth := 1024, static := false} 5).run
      (.cons (.address address) .nil, state) =
      (Decode.SuccessfulExpr.Normalize.paymentResult (E := paymentCtx.env) (Δ := paymentCtx.tys)
        send (.revert [])).run (.cons (.address address) .nil, state) := by
  rw [paymentChosen_eq, Expr.eval_payment]
  cases send <;> rfl
/-- A failing recipient computation prevents amount evaluation and the call action. -/
example {E Γ} (G : Source.Glob E) (F : Source.Fr) (n : Nat) (m : Mode)
    (a : Source.RExpr E Γ (.address true)) (v : Source.RExpr E Γ (.int Source.IntTy.u256))
    (p : Source.FailureExecution.RuntimePlan) (known : Bool) (failure : Source.Halt)
    (ha : evalE G F n (m.child 0) a p known = Source.EM.halt failure) :
    pay G F (n + 1) m a v p known = Source.EM.halt failure := by
  rw [pay_children G F n m a v p known _ _ ha rfl]
  rfl
/-- Helper conversion preserves every full annotated expression query, even inside a wrapped child. -/
example (path : List Nat) :
    (builtinArgs.convert (List.replicate 3 (.int Source.IntTy.u256)) (by rfl)).at path = builtinArgs.at path :=
  Decode.AnnotatedExpr.Args.convert_at _ _ _ _
/-- The rational expression remains rational at its occurrence; conversion happens only in the helper. -/
example {E Γ} (m : Mode) :
    (Decode.AnnotatedExpr.ConvArgs.cons (τ := .int Source.IntTy.u256)
      (⟨.const (Source.Q.ofInt 1), m⟩ : Expr E Γ (.rational (Source.Q.ofInt 1)))
      (by rfl) .nil).at [0] = some ⟨_, ⟨.const (Source.Q.ofInt 1), m⟩⟩ :=
  Decode.AnnotatedExpr.ConvArgs.cons_head _ _ _
/-- The actual helper returns converted values, including the independently wrapping child. -/
example (G : Source.Glob callCtx.env) (F : Source.Fr) :
    (builtinArgs.convert (List.replicate 3 (.int Source.IntTy.u256)) (by rfl)).eval G F 6 none true =
      pure (.cons (Source.intWrap Source.IntTy.u256 0) (.cons (Source.intWrap Source.IntTy.u256 1)
        (.cons (Source.intWrap Source.IntTy.u256 3) .nil))) := by
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩; cases pipeline <;> rfl
/-- Converting one rational child keeps the actual conversion and getV before the tail. -/
example {E Γ} (G : Source.Glob E) (F : Source.Fr) (m : Mode) :
    (Decode.AnnotatedExpr.ConvArgs.cons (τ := .int Source.IntTy.u256)
      (⟨.const (Source.Q.ofInt 1), m⟩ : Expr E Γ (.rational (Source.Q.ofInt 1))) (by rfl) .nil).eval
      G F 2 none true = pure (.cons (Source.intWrap Source.IntTy.u256 1) .nil) := by
  rw [Decode.AnnotatedExpr.ConvArgs.eval_cons]
  rfl
/-- Empty converted helpers still time out at zero; inherited agreement adds no fuel. -/
example {E Γ} (G : Source.Glob E) (F : Source.Fr) (p : Source.FailureExecution.RuntimePlan) (known : Bool) :
    (Decode.AnnotatedExpr.ConvArgs.mk (Source.RConvArgs.nil : Source.RConvArgs E Γ [])
      (fun _ => F.checked)).eval G F 0 p known = Source.EM.halt .timeout := by
  rw [Decode.AnnotatedExpr.ConvArgs.eval_inherit]
  rfl
private def inlineEntry : CallSpelling := ⟨"#array", fun _ => some (.inlineArray (.lit (.bool true)) .nil)⟩
private def inlineChosen (T : Decode.Tables) (m : Mode) :
    Expr callCtx.env callCtx.tys (.array .memory .bool (some 1)) :=
  ((Registered.inferSyntax T [inlineEntry] callCtx "#array" rawArgs 2 true).get
    (by rfl)).2.val.annotate m
private def inlineArgs (m : Mode) : Decode.AnnotatedExpr.ConvArgs callCtx.env callCtx.tys [.bool] :=
  ⟨.cons (.bool true) (by rfl) .nil, m⟩
private theorem inlineChosen_eq (T : Decode.Tables) (m : Mode) :
    inlineChosen T (Mode.node false (fun _ => m)) = Expr.inlineArray false (inlineArgs m) (by rfl) := rfl
/-- Actual chosen inference has a converted helper, with complete modes and no raw-argument typing. -/
example (T : Decode.Tables) (m : Mode) :
    (Term.expr (inlineChosen T (Mode.node false (fun _ => m))).term).at [0] =
      some (.convArgs (inlineArgs m).term) ∧
      (inlineChosen T (Mode.node false (fun _ => m))).mode.child 0 = m := by
  rw [inlineChosen_eq]
  exact Expr.inlineArray_args _ _ _
example (T : Decode.Tables) (m : Mode) (path : List Nat) :
    (inlineChosen T (Mode.node false (fun _ => m))).at (0 :: path) = (inlineArgs m).at path := by
  rw [inlineChosen_eq]
  exact Expr.inlineArray_at _ _ _ _
/-- The registered result performs actual one-element memory allocation under either pipeline. -/
example (T : Decode.Tables) (m : Mode) (G : Source.Glob callCtx.env) (F : Source.Fr)
    (p : Source.FailureExecution.RuntimePlan) (known : Bool) :
    (inlineChosen T (Mode.node false (fun _ => m))).eval G F 3 p known =
      (do pure (.val (← Source.allocRef (Source.inlineData (σ := .bool) (m := 1)
        (.cons (.bool true) .nil : Source.Vals callCtx.env.layout [.bool]))))) := by
  rw [inlineChosen_eq, Expr.eval_inlineArray]
  cases known <;> rfl
/-- The converted list's empty tail still needs positive helper fuel before allocation. -/
example (T : Decode.Tables) (m : Mode) (G : Source.Glob callCtx.env) (F : Source.Fr) :
    (inlineChosen T (Mode.node false (fun _ => m))).eval G F 2 = Source.EM.halt .timeout := by
  rw [inlineChosen_eq, Expr.eval_inlineArray]
  rfl
private def structChosen (T : Decode.Tables) (m : Mode) :
    Expr structCtx.env structCtx.tys (.struct .memory ⟨none, "S"⟩) :=
  ((Registered.inferSyntax T [boolCallEntry "#S" "S"] structCtx "#S" [.bool true] 3 true).get
    (by rfl)).2.val.annotate m
private def structArgs (m : Mode) : Decode.AnnotatedExpr.ConvArgs structCtx.env structCtx.tys [.bool] :=
  ⟨.cons (.bool true) (by rfl) .nil, m⟩
private theorem structChosen_eq (T : Decode.Tables) (m : Mode) :
    structChosen T (Mode.node false (fun _ => m)) = Expr.structNew false (by rfl) (structArgs m) := rfl
/-- The selected struct derivation exposes its real converted helper and full annotation. -/
example (T : Decode.Tables) (m : Mode) :
    (Term.expr (structChosen T (Mode.node false (fun _ => m))).term).at [0] =
      some (.convArgs (structArgs m).term) ∧
      (structChosen T (Mode.node false (fun _ => m))).mode.child 0 = m := by
  rw [structChosen_eq]
  exact Expr.structNew_args _ _ _
example (T : Decode.Tables) (m : Mode) (path : List Nat) :
    (structChosen T (Mode.node false (fun _ => m))).at (0 :: path) = (structArgs m).at path := by
  rw [structChosen_eq]
  exact Expr.structNew_at _ _ _ _
/-- Actual field validation produces the Boolean field before allocating the struct. -/
example (T : Decode.Tables) (m : Mode) (G : Source.Glob structCtx.env) (F : Source.Fr)
    (p : Source.FailureExecution.RuntimePlan) (known : Bool) :
    (structChosen T (Mode.node false (fun _ => m))).eval G F 3 p known =
      (do pure (.val (← Source.allocRef (Source.Data.struct (l := .memory) (d := ⟨none, "S"⟩)
        (.cons (.val (.bool true)) .nil))))) := by
  rw [structChosen_eq, Expr.eval_structNew]
  cases known <;> rfl
/-- Too little helper fuel prevents field validation and allocation. -/
example (T : Decode.Tables) (m : Mode) (G : Source.Glob structCtx.env) (F : Source.Fr) :
    (structChosen T (Mode.node false (fun _ => m))).eval G F 2 = Source.EM.halt .timeout := by
  rw [structChosen_eq, Expr.eval_structNew]
  rfl
private def internalDecl : Source.Decl := (internalCtx.functions "f")[0]'(by decide)
private def internalChosen (T : Decode.Tables) (m : Mode) : Expr internalCtx.env internalCtx.tys (.tuple []) :=
  ((Registered.inferSyntax T [boolCallEntry "#f" "f"] internalCtx "#f" [.bool true] 3 true).get
    (by rfl)).2.val.annotate m
private def internalArgs (m : Mode) : Decode.AnnotatedExpr.ConvArgs internalCtx.env internalCtx.tys [.bool] :=
  ⟨.cons (.bool true) (by rfl) .nil, m⟩
private theorem internalChosen_eq (T : Decode.Tables) (m : Mode) :
    internalChosen T (Mode.node false (fun _ => m)) =
      Expr.internalCall (rs := []) false internalDecl (by rfl) (internalArgs m) := rfl
/-- Actual selected overload inference retains the helper and all descendant modes. -/
example (T : Decode.Tables) (m : Mode) :
    (Term.expr (internalChosen T (Mode.node false (fun _ => m))).term).at [0] =
      some (.convArgs (internalArgs m).term) ∧
      (internalChosen T (Mode.node false (fun _ => m))).mode.child 0 = m := by
  rw [internalChosen_eq]
  exact Expr.internalCall_args _ _ _ _
example (T : Decode.Tables) (m : Mode) (path : List Nat) :
    (internalChosen T (Mode.node false (fun _ => m))).at (0 :: path) = (internalArgs m).at path := by
  rw [internalChosen_eq]
  exact Expr.internalCall_at _ _ _ _ _
/-- The inferred call reaches the unchanged callee action with actual converted arguments. -/
example (T : Decode.Tables) (m : Mode) (G : Source.Glob internalCtx.env) (F : Source.Fr)
    (p : Source.FailureExecution.RuntimePlan) (known : Bool) :
    (internalChosen T (Mode.node false (fun _ => m))).eval G F 3 p known = (do
      let (r, _) ← Source.EM.sub (Source.L0 internalCtx.env)
        (Source.callInternal G {F with checked := false} 2 internalDecl (.cons (.bool true) .nil) [] p known)
      pure r) := by
  rw [internalChosen_eq, Expr.eval_internalCall]
  cases known <;> rfl
/-- Insufficient argument-tail fuel prevents dynamic body lookup. -/
example (T : Decode.Tables) (m : Mode) (G : Source.Glob internalCtx.env) (F : Source.Fr) :
    (internalChosen T (Mode.node false (fun _ => m))).eval G F 2 = Source.EM.halt .timeout := by
  rw [internalChosen_eq, Expr.eval_internalCall]
  rfl
private def newArraySize (large : Bool) : Nat := if large then 18446744073709551616 else 3
private def newArrayEntry (large : Bool) : CallSpelling := ⟨"#new", fun _ => some
  (.call (.new (.array (.elem .bool) .none)) (.positional (.cons (Decode.num (newArraySize large)) .nil)))⟩
private def newArrayChosen (T : Decode.Tables) (large : Bool) (m : Mode) :
    Expr callCtx.env callCtx.tys (.array .memory .bool none) := by
  cases large
  · exact ((Registered.inferSyntax T [newArrayEntry false] callCtx "#new" rawArgs 2 true).get (by rfl)).2.val.annotate m
  · exact ((Registered.inferSyntax T [newArrayEntry true] callCtx "#new" rawArgs 2 true).get (by rfl)).2.val.annotate m
private def newArrayLength (large : Bool) (m : Mode) :
    Expr callCtx.env callCtx.tys (.rational (Source.Q.ofInt (newArraySize large))) :=
  ⟨.const (Source.Q.ofInt (newArraySize large)), m⟩
private theorem newArrayChosen_eq (T : Decode.Tables) (large : Bool) (m : Mode) :
    newArrayChosen T large (Mode.node false (fun _ => m)) =
      Expr.newArray false (by rfl) (newArrayLength large m) (by cases large <;> rfl) := by
  cases large <;> rfl
/-- Actual registered allocation has one evaluated length, with its complete independent mode. -/
example (T : Decode.Tables) (large : Bool) (m : Mode) :
    (newArrayChosen T large (Mode.node false (fun _ => m))).at [0] =
      some ⟨_, newArrayLength large m⟩ := by
  rw [newArrayChosen_eq]
  exact Expr.newArray_length _ _ _ _
/-- The inferred small allocation uses actual default initialization and heap allocation. -/
example (T : Decode.Tables) (m : Mode) (G : Source.Glob callCtx.env) (F : Source.Fr)
    (p : Source.FailureExecution.RuntimePlan) (known : Bool) :
    (newArrayChosen T false (Mode.node false (fun _ => m))).eval G F 2 p known =
      (do pure (.val (← Source.allocRef (← Source.EM.lift (Source.newData (.array .memory .bool none) 3))))) := by
  rw [newArrayChosen_eq, Expr.eval_newArray]
  cases known <;> rfl
/-- A successfully inferred length at the exact boundary retains allocation panic. -/
example (T : Decode.Tables) (m : Mode) (G : Source.Glob callCtx.env) (F : Source.Fr) :
    (newArrayChosen T true (Mode.node false (fun _ => m))).eval G F 2 =
      Source.EM.lift (Source.panic .alloc) := by
  rw [newArrayChosen_eq, Expr.eval_newArray]
  rfl
example (T : Decode.Tables) (large : Bool) (m : Mode) (G : Source.Glob callCtx.env) (F : Source.Fr) :
    (newArrayChosen T large (Mode.node false (fun _ => m))).eval G F 1 = Source.EM.halt .timeout := by
  rw [newArrayChosen_eq, Expr.eval_newArray]
  rfl
private def sliceCtx : Source.Ctx := callCtx.push "data" (.bytes .calldata)
private def sliceEntry : CallSpelling := ⟨"#slice", fun _ => some
  (.slice (.ident "data") (.some (Decode.num 1)) (.some (Decode.num 3)))⟩
private def sliceChosen (T : Decode.Tables) (ma ms me : Mode) : Expr sliceCtx.env sliceCtx.tys (.bytes .calldata) :=
  ((Registered.inferSyntax T [sliceEntry] sliceCtx "#slice" rawArgs 2 true).get (by rfl)).2.val.annotate
    (Mode.node false (fun i => if i = 0 then ma else if i = 1 then ms else me))
private theorem sliceChosen_eq (T : Decode.Tables) (ma ms me : Mode) :
    sliceChosen T ma ms me = Expr.slice false false ⟨.local .here, ma⟩ (by rfl)
      ⟨.const (Source.Q.ofInt 1), ms⟩ (by rfl) ⟨.const (Source.Q.ofInt 3), me⟩ (by rfl) := rfl
/-- Actual chosen inference preserves three independently annotated operands. -/
example (T : Decode.Tables) (ma ms me : Mode) :
    (sliceChosen T ma ms me).at [0] = some ⟨.bytes .calldata, ⟨.local .here, ma⟩⟩ ∧
      (sliceChosen T ma ms me).at [1] = some ⟨.rational (Source.Q.ofInt 1), ⟨.const (Source.Q.ofInt 1), ms⟩⟩ ∧
      (sliceChosen T ma ms me).at [2] = some ⟨.rational (Source.Q.ofInt 3), ⟨.const (Source.Q.ofInt 3), me⟩⟩ := by
  rw [sliceChosen_eq]
  exact Expr.slice_children _ _ _ _ _ _ _ _
/-- A real calldata slice adjusts its offset and length without changing the machine state. -/
example (T : Decode.Tables) (ma ms me : Mode) (G : Source.Glob sliceCtx.env) (F : Source.Fr) (state : Source.St sliceCtx.env) :
    ((sliceChosen T ma ms me).eval G F 2).run (.cons (.cdRef rfl 10 4) .nil, state) =
      (.ok (.val (.cdRef rfl 11 2)), (.cons (.cdRef rfl 10 4) .nil, state)) := by
  rw [sliceChosen_eq, Expr.eval_slice]
  rfl
/-- An end beyond the original length retains the actual revert and complete state. -/
example (T : Decode.Tables) (ma ms me : Mode) (G : Source.Glob sliceCtx.env) (F : Source.Fr) (state : Source.St sliceCtx.env) :
    ((sliceChosen T ma ms me).eval G F 2).run (.cons (.cdRef rfl 10 2) .nil, state) =
      (.error (.revert []), (.cons (.cdRef rfl 10 2) .nil, state)) := by
  rw [sliceChosen_eq, Expr.eval_slice]
  rfl
example (T : Decode.Tables) (ma ms me : Mode) (G : Source.Glob sliceCtx.env) (F : Source.Fr) :
    (sliceChosen T ma ms me).eval G F 1 = Source.EM.halt .timeout := by
  rw [sliceChosen_eq, Expr.eval_slice]
  rfl
private def tupleEntry : CallSpelling := ⟨"#tuple", fun _ => some
  (.tuple (.some (.lit (.bool true))) (.cons (.some (.lit (.bool false))) .nil))⟩
private def tupleChosen (T : Decode.Tables) (m : Mode) : Expr callCtx.env callCtx.tys (.tuple [.bool, .bool]) :=
  ((Registered.inferSyntax T [tupleEntry] callCtx "#tuple" rawArgs 3 true).get (by rfl)).2.val.annotate m
private def tupleArgs (m : Mode) : Decode.AnnotatedExpr.Args callCtx.env callCtx.tys [.bool, .bool] :=
  ⟨.cons (.conv (.bool true) Source.mobile_conv) (.cons (.conv (.bool false) Source.mobile_conv) .nil), m⟩
private theorem tupleChosen_eq (T : Decode.Tables) (m : Mode) :
    tupleChosen T (Mode.node false (fun _ => m)) = Expr.tuple false (tupleArgs m) := rfl
/-- Actual tuple inference retains its two real mobile conversions, not flattened raw slots. -/
example (T : Decode.Tables) (m : Mode) :
    (Term.expr (tupleChosen T (Mode.node false (fun _ => m))).term).at [0] = some (.args (tupleArgs m).term) ∧
      (tupleChosen T (Mode.node false (fun _ => m))).mode.child 0 = m := by
  rw [tupleChosen_eq]
  exact Expr.tuple_args _ _
example (T : Decode.Tables) (m : Mode) (path : List Nat) :
    (tupleChosen T (Mode.node false (fun _ => m))).at (0 :: path) = (tupleArgs m).at path := by
  rw [tupleChosen_eq]
  exact Expr.tuple_at _ _ _
/-- The selected term returns both actual converted values under either pipeline. -/
example (T : Decode.Tables) (m : Mode) (G : Source.Glob callCtx.env) (F : Source.Fr)
    (p : Source.FailureExecution.RuntimePlan) (known : Bool) :
    (tupleChosen T (Mode.node false (fun _ => m))).eval G F 5 p known =
      pure (.tuple (.cons (.val (.bool true)) (.cons (.val (.bool false)) .nil))) := by
  rw [tupleChosen_eq, Expr.eval_tuple]
  cases known <;> rfl
/-- The second real conversion needs its own predecessor expression tick. -/
example (T : Decode.Tables) (m : Mode) (G : Source.Glob callCtx.env) (F : Source.Fr) :
    (tupleChosen T (Mode.node false (fun _ => m))).eval G F 4 = Source.EM.halt .timeout := by
  rw [tupleChosen_eq, Expr.eval_tuple]
  rfl
private def notEntry : CallSpelling := ⟨"#not", fun _ => some (.unaryPrefix .not (.lit (.bool true)))⟩
private def notChosen (T : Decode.Tables) (checked : Bool) (m : Mode) : Expr callCtx.env callCtx.tys .bool :=
  ((Registered.inferSyntax T [notEntry] callCtx "#not" rawArgs 2 true).get (by rfl)).2.val.annotate
    (Mode.node checked (fun _ => m))
private theorem notChosen_eq (T : Decode.Tables) (checked : Bool) (m : Mode) :
    notChosen T checked m = Expr.unary .not checked ⟨.bool true, m⟩ := rfl
/-- The actual chosen unary derivation retains the operand's full independent annotation. -/
example (T : Decode.Tables) (checked : Bool) (m : Mode) :
    (notChosen T checked m).at [0] = some ⟨.bool, ⟨.bool true, m⟩⟩ := by
  rw [notChosen_eq]
  exact Expr.unary_child _ _ _
example (T : Decode.Tables) (checked : Bool) (m : Mode) (G : Source.Glob callCtx.env) (F : Source.Fr)
    (p : Source.FailureExecution.RuntimePlan) (known : Bool) :
    (notChosen T checked m).eval G F 2 p known = pure (.val (.bool false)) := by
  rw [notChosen_eq, Expr.eval_unary]
  cases known <;> rfl
example (T : Decode.Tables) (checked : Bool) (m : Mode) (G : Source.Glob callCtx.env) (F : Source.Fr) :
    (notChosen T checked m).eval G F 1 = Source.EM.halt .timeout := by
  rw [notChosen_eq, Expr.eval_unary]
  rfl
/-- Intrinsic arithmetic negation uses parent mode while the real conversion child stays checked. -/
example {E Γ} (G : Source.Glob E) (F : Source.Fr) :
    (Expr.unary .neg false (⟨byte false, fun _ => true⟩ : Expr E Γ (.int Source.IntTy.u8))).eval G F 3 =
      pure (.val (Source.intWrap Source.IntTy.u8 255)) := by
  rw [Expr.eval_unary]
  rfl
example {E Γ} (G : Source.Glob E) (F : Source.Fr) :
    (Expr.unary .neg true (⟨byte false, fun _ => true⟩ : Expr E Γ (.int Source.IntTy.u8))).eval G F 3 =
      Source.EM.lift (Source.panic .arithmetic) := by
  rw [Expr.eval_unary]
  rfl
private def narrowCtx : Source.Ctx := callCtx.push "wide" (.int Source.IntTy.u256)
private def narrowEntry : CallSpelling := ⟨"#narrow", fun _ => some
  (.call (.elemType (.int false 8 (by decide)) (by decide)) (.positional (.cons (.ident "wide") .nil)))⟩
private def narrowChosen (T : Decode.Tables) (checked : Bool) (m : Mode) :
    Expr narrowCtx.env narrowCtx.tys (.int Source.IntTy.u8) :=
  ((Registered.inferSyntax T [narrowEntry] narrowCtx "#narrow" rawArgs 2 true).get (by rfl)).2.val.annotate
    (Mode.node checked (fun _ => m))
private theorem narrowChosen_eq (T : Decode.Tables) (checked : Bool) (m : Mode) :
    narrowChosen T checked m = Expr.convertExplicit checked ⟨.local .here, m⟩ (by rfl) := rfl
/-- Actual selected conversion keeps the original uint256 operand and its complete mode. -/
example (T : Decode.Tables) (checked : Bool) (m : Mode) :
    (narrowChosen T checked m).at [0] = some ⟨.int Source.IntTy.u256, ⟨.local .here, m⟩⟩ := by
  rw [narrowChosen_eq]
  exact Expr.convertExplicit_child _ _ _
/-- Explicit narrowing truncates under either checkedness, preserving all caller state. -/
example (T : Decode.Tables) (checked : Bool) (m : Mode) (G : Source.Glob narrowCtx.env)
    (F : Source.Fr) (state : Source.St narrowCtx.env) :
    ((narrowChosen T checked m).eval G F 2).run (.cons (Source.intWrap Source.IntTy.u256 257) .nil, state) =
      (.ok (.val (Source.intWrap Source.IntTy.u8 1)), (.cons (Source.intWrap Source.IntTy.u256 257) .nil, state)) := by
  rw [narrowChosen_eq, Expr.eval_convertExplicit]
  rfl
/-- Insufficient operand fuel retains timeout before the explicit conversion action. -/
example (T : Decode.Tables) (checked : Bool) (m : Mode) (G : Source.Glob narrowCtx.env) (F : Source.Fr) :
    (narrowChosen T checked m).eval G F 1 = Source.EM.halt .timeout := by
  rw [narrowChosen_eq, Expr.eval_convertExplicit]
  rfl
private def lengthEntry : CallSpelling := ⟨"#length", fun _ => some (.member (.ident "data") "length")⟩
private def lengthChosen (T : Decode.Tables) (checked : Bool) (m : Mode) :
    Expr sliceCtx.env sliceCtx.tys (.int Source.IntTy.u256) :=
  ((Registered.inferSyntax T [lengthEntry] sliceCtx "#length" rawArgs 2 true).get (by rfl)).2.val.annotate
    (Mode.node checked (fun _ => m))
private theorem lengthChosen_eq (T : Decode.Tables) (checked : Bool) (m : Mode) :
    lengthChosen T checked m = Expr.length checked ⟨.local .here, m⟩ (by rfl) := rfl
/-- Actual chosen length inference retains the original calldata receiver and every mode suffix. -/
example (T : Decode.Tables) (checked : Bool) (m : Mode) :
    (lengthChosen T checked m).at [0] = some ⟨.bytes .calldata, ⟨.local .here, m⟩⟩ := by
  rw [lengthChosen_eq]
  exact Expr.length_child _ _ _
/-- The actual calldata length returns uint256 while preserving caller locals and complete state. -/
example (T : Decode.Tables) (checked : Bool) (m : Mode) (G : Source.Glob sliceCtx.env)
    (F : Source.Fr) (state : Source.St sliceCtx.env) (off len : Nat) :
    ((lengthChosen T checked m).eval G F 2).run (.cons (.cdRef rfl off len) .nil, state) =
      (.ok (.val (Source.intWrap Source.IntTy.u256 len)), (.cons (.cdRef rfl off len) .nil, state)) := by
  rw [lengthChosen_eq, Expr.eval_length]
  rfl
/-- Receiver timeout occurs before any length access. -/
example (T : Decode.Tables) (checked : Bool) (m : Mode) (G : Source.Glob sliceCtx.env) (F : Source.Fr) :
    (lengthChosen T checked m).eval G F 1 = Source.EM.halt .timeout := by
  rw [lengthChosen_eq, Expr.eval_length]
  rfl
/-- Deriving a mode from actual provenance preserves all suffixes through a successful raw prefix. -/
example {e child : RawExpr} (t : Tree e) (subtree : Tree child) (path : List Nat) (fallback : Bool)
    (found : t.at path = some ⟨child, subtree⟩) :
    (t.mode fallback).at path = subtree.mode fallback := Tree.mode_at _ _ _ _ found
/-- A wrapping root does not replace the ordinary descendant's original ambient mode. -/
example : (Tree.fromRaw true (.binop .addW (.binop .add (.num 1) (.num 2)) (.num 3))).mode true [] = false ∧
    (Tree.fromRaw true (.binop .addW (.binop .add (.num 1) (.num 2)) (.num 3))).mode true [0] = true := by
  constructor
  · rw [Tree.mode_root, Tree.checked_fromRaw]; rfl
  · simp [Tree.mode, Tree.at, children, RawExpr.parts, Tree.child_fromRaw, Tree.checked_fromRaw, rootMode]
/-- Repeated declaration selections derive the same entire mode subtree from the first zipped origin. -/
example (ambient : Bool) (j : Nat) (position : (["x", "x"] : List String)[j]? = some "x") :
    ((Tree.fromRaw ambient (.call "f" ((namedSelections ["x", "x"]
      [.binop .addW (.num 1) (.num 2), .num 9] ["x", "x"]).map Prod.snd))).mode ambient).child j =
      ((Tree.fromRaw ambient (.named "f" ["x", "x"]
        [.binop .addW (.num 1) (.num 2), .num 9])).mode ambient).child 0 := by
  exact named_selected_modes ambient "f" _ _ _ j "x" position
/-- A valid declared name missing from the zipped values gets a fully constant synthetic mode. -/
example (ambient : Bool) :
    ((Tree.fromRaw ambient (.call "f" ((namedSelections ["x"] [] ["x"]).map Prod.snd))).mode ambient).child 0 =
      (fun _ => ambient) := by
  exact named_selected_modes ambient "f" ["x"] [] ["x"] 0 "x" rfl
/-- Old decoration can recover complete syntax provenance, even for opaque call payloads. -/
example (ambient fallback : Bool) (f : String) (payload : List RawExpr) :
    Tree.decorate ((Tree.fromRaw ambient (.call f payload)).mode fallback) [] (.call f payload) =
      Tree.fromRaw ambient (.call f payload) := Tree.decorate_mode _ _
/-- Reconstruction at an actual prefix preserves the complete selected subtree. -/
example {e child : RawExpr} (t : Tree e) (subtree : Tree child) (path : List Nat) (fallback : Bool)
    (found : t.at path = some ⟨child, subtree⟩) :
    Tree.decorate (t.mode fallback) path child = subtree :=
  Tree.decorate_of_mode subtree _ path fallback (Tree.mode_at fallback t subtree path found)
/-- Missing-path defaults cannot alter any stored annotation during reconstruction. -/
example {e : RawExpr} (t : Tree e) :
    Tree.decorate (t.mode false) [] e = Tree.decorate (t.mode true) [] e := by
  rw [Tree.decorate_mode, Tree.decorate_mode]
/-- The legacy API now constructs the whole syntax-derived record for ignored raw payloads. -/
example (T : Decode.Tables) (Γ : Source.Ctx) (fallback : Bool) :
    (Registered.infer T [dataEntry] Γ "#data" rawArgs 1
      ((Tree.fromRaw true (.call "#data" rawArgs)).mode fallback)).map
      (fun ⟨τ, r⟩ => (⟨τ, r.val⟩ : Σ τ, Registered T [dataEntry] Γ "#data" rawArgs τ)) =
      some ⟨.bool, { registered T Γ with provenance := Tree.fromRaw true (.call "#data" rawArgs) }⟩ := by
  rw [← Registered.inferSyntax_records T [dataEntry] Γ "#data" rawArgs 1 true fallback]
  rfl
/-- The compatibility bridge retains zero-fuel refusal, not only successful records. -/
example (T : Decode.Tables) (Γ : Source.Ctx) (fallback : Bool) :
    (Registered.infer T [dataEntry] Γ "#data" rawArgs 0
      ((Tree.fromRaw true (.call "#data" rawArgs)).mode fallback)).map
      (fun ⟨τ, r⟩ => (⟨τ, r.val⟩ : Σ τ, Registered T [dataEntry] Γ "#data" rawArgs τ)) = none := by
  rw [← Registered.inferSyntax_records T [dataEntry] Γ "#data" rawArgs 0 true fallback]
  rfl
/-- Whole fractional folding retains original provenance and derives the literal output tree. -/
example (t : Tree fractional) (ambient : Bool) :
    (t.produceSyntax RawExpr.foldConst ambient).map
      (fun ⟨out, ts⟩ => (ts.val.1, (⟨out, ts.val.2⟩ : Σ out, Tree out))) =
      .ok (t, ⟨.num 2, Tree.fromRaw ambient (.num 2)⟩) := by
  rw [Tree.produceSyntax_ok t RawExpr.foldConst ambient (out := .num 2) (by rfl)]
  rfl
/-- The nonintegral child still refuses alone; provenance construction does not admit it. -/
example (t : Tree (.binop .div (.num 1) (.num 2))) (ambient : Bool) :
    t.produceSyntax RawExpr.foldConst ambient = .error "a non-integral rational constant" :=
  Tree.produceSyntax_error t _ _ rfl
/-- Division by zero retains the actual unchanged output and the entire original tree. -/
example (t : Tree (.binop .div (.num 1) (.num 0))) (ambient : Bool) :
    (t.produceSyntax RawExpr.foldConst ambient).map
      (fun ⟨out, ts⟩ => (ts.val.1, (⟨out, ts.val.2⟩ : Σ out, Tree out))) =
      .ok (t, ⟨.binop .div (.num 1) (.num 0), Tree.fromRaw ambient (.binop .div (.num 1) (.num 0))⟩) := by
  rw [Tree.produceSyntax_ok t RawExpr.foldConst ambient (out := .binop .div (.num 1) (.num 0)) rfl]
  rfl
/-- The projection also retains actual named ordering with repeated selected origins. -/
example (ambient : Bool) (t : Tree (.named "f" ["a", "a"] [.num 7])) :
    (t.produceSyntax (RawExpr.orderNamed [("f", { params := [("a", .prim .uint), ("a", .prim .uint)], body := [] })]) ambient).map
      Sigma.fst = .ok (.call "f" [.num 7, .num 7]) := by
  rw [Tree.produceSyntax_result]
  rfl
/-- Opaque registered data needs no child typing; exact records agree at every horizon. -/
example (T : Decode.Tables) (Γ : Source.Ctx) (n : Nat) :
    (Registered.inferSyntax T [dataEntry] Γ "#data" rawArgs n false).map
      (fun ⟨τ, r⟩ => (⟨τ, r.val⟩ : Σ τ, Registered T [dataEntry] Γ "#data" rawArgs τ)) =
      (Registered.infer T [dataEntry] Γ "#data" rawArgs n (fun _ => false)).map
        (fun ⟨τ, r⟩ => (⟨τ, r.val⟩ : Σ τ, Registered T [dataEntry] Γ "#data" rawArgs τ)) :=
  Registered.inferSyntax_unchecked_records T [dataEntry] Γ "#data" rawArgs n
/-- The zero horizon still refuses; record compatibility does not create inference success. -/
example (T : Decode.Tables) (Γ : Source.Ctx) :
    (Registered.inferSyntax T [dataEntry] Γ "#data" rawArgs 0 false).isSome = false := by
  rw [Registered.inferSyntax_isSome]
  rfl
/-- Missing declaration wins over invalid names and an effectful raw argument. -/
example {α} (C : Contract) [FreshNames] (rc : ElabRec C) (ambient : Bool)
    (fields : C.structFields "Missing" = [])
    (t : Tree (.named "Missing" ["bad"] [.incDec .preInc (.name "x")]))
    (next : SProg C → (Σ out, Tree (.named "Missing" ["bad"] [.incDec .preInc (.name "x")]) × Tree out) → ElabM α)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (do let (program, out) ← t.hoistSyntax C rc ambient; next program out) sc st memo =
      .error "Missing({…}): Missing is not a struct or a function declared before this one" := by
  exact Tree.hoistSyntax_named_empty_error C rc _ _ _ t ambient next
    (by rw [fields]; rfl) sc st memo
/-- Duplicate names with the correct count fail coverage before the effect-order guard. -/
example {α} (C : Contract) [FreshNames] (rc : ElabRec C) (ambient : Bool)
    (fields : C.structFields "Pair" = [("a", .prim .uint), ("b", .prim .uint)])
    (t : Tree (.named "Pair" ["b", "b"] [.incDec .preInc (.name "x"), .num 2]))
    (next : SProg C → (Σ out, Tree (.named "Pair" ["b", "b"] [.incDec .preInc (.name "x"), .num 2]) × Tree out) → ElabM α)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (do let (program, out) ← t.hoistSyntax C rc ambient; next program out) sc st memo =
      .error s!"Pair(\{…}) names each member of Pair once: {(C.structFields "Pair").map Prod.fst}" := by
  exact Tree.hoistSyntax_named_names_error C rc _ _ _ t ambient next
    (by rw [fields]; rfl) (by rw [fields]; rfl) sc st memo
/-- Equal root flags do not identify provenance of an ignored registered payload:
the actual wrapping descendant still distinguishes the complete trees. -/
example :
    (Tree.fromRaw true (.call "#data" rawArgs)).checked =
        (Tree.decorate (fun _ => true) [] (.call "#data" rawArgs)).checked ∧
      Tree.fromRaw true (.call "#data" rawArgs) ≠
        Tree.decorate (fun _ => true) [] (.call "#data" rawArgs) := by
  refine ⟨by rw [Tree.checked_fromRaw, Tree.checked_decorate]; rfl, ?_⟩
  intro same
  have child := (Tree.eq_iff_checked_at _ _).mp same [0]
  simp [Tree.at, children, RawExpr.parts, Tree.child_fromRaw, Tree.checked_fromRaw,
    Tree.child_decorate, Tree.checked_decorate, rootMode, rawArgs] at child
/-- Optional observations retain the difference between a present unchecked child and absence. -/
example :
    ((Tree.fromRaw true (.call "#data" rawArgs)).at [0]).map (fun child => child.2.checked) = some false ∧
      ((Tree.fromRaw true (.call "#data" rawArgs)).at [2]).map (fun child => child.2.checked) = none :=
  ⟨by simp [Tree.at, children, RawExpr.parts, Tree.child_fromRaw, Tree.checked_fromRaw, rootMode, rawArgs], rfl⟩
/-- Whole-call reconstruction retains two selections of one wrapping origin and a
synthetic zero for a declared name whose value is missing from the original zip. -/
example (ambient : Bool) (f : String) :
    Tree.decorate (namedCallMode ambient f ["x", "y"] [.binop .addW (.num 1) (.num 2)]
      ["x", "x", "y"]) []
      (.call f [.binop .addW (.num 1) (.num 2), .binop .addW (.num 1) (.num 2), .num 0]) =
        Tree.fromRaw ambient
          (.call f [.binop .addW (.num 1) (.num 2), .binop .addW (.num 1) (.num 2), .num 0]) :=
  namedCallMode_decorate ambient f ["x", "y"] [.binop .addW (.num 1) (.num 2)] ["x", "x", "y"]
/-- Repeated wrapping roots remain unchecked, their literal descendants retain ambient
checkedness, and both synthetic and absent selected slots use the explicit ambient flag. -/
example (f : String) :
    let mode := namedCallMode true f ["x", "y"] [.binop .addW (.num 1) (.num 2)] ["x", "x", "y"]
    mode [0] = false ∧ mode [1] = false ∧ mode [0, 0] = true ∧
      mode [2] = true ∧ mode [3] = true := by
  simp [namedCallMode, namedMode, namedOrigin, CalleeAliases.firstIndex, Decode.AnnotatedExpr.Mode.child,
    Tree.mode, Tree.at, children, RawExpr.parts, Tree.child_fromRaw, Tree.checked_fromRaw, rootMode]
/-- The selected opaque registration keeps its exact inferred record with modes built
from repeated wrapping origins and a missing zipped value; raw payloads stay untyped. -/
example (T : Decode.Tables) (Γ : Source.Ctx) (n : Nat) (ambient : Bool) :
    let selected := (namedSelections ["x", "y"] [.binop .addW (.num 1) (.num 2)]
      ["x", "x", "y"]).map Prod.snd
    (Registered.inferSyntax T [dataEntry] Γ "#data" selected n ambient).map
      (fun ⟨τ, r⟩ => (⟨τ, r.val⟩ : Σ τ, Registered T [dataEntry] Γ "#data" selected τ)) =
      (Registered.infer T [dataEntry] Γ "#data" selected n
        (namedCallMode ambient "#data" ["x", "y"] [.binop .addW (.num 1) (.num 2)] ["x", "x", "y"])).map
        (fun ⟨τ, r⟩ => (⟨τ, r.val⟩ : Σ τ, Registered T [dataEntry] Γ "#data" selected τ)) :=
  Registered.inferSyntax_named_records T [dataEntry] Γ "#data" ["x", "y"]
    [.binop .addW (.num 1) (.num 2)] ["x", "x", "y"] n ambient
private def wrapOrigins (path : List Nat) : Option (List Nat) :=
  if path = [1, 0] then some [0] else none
private def routedWrapMode : Mode :=
  (Tree.fromRaw true (.call "#wrap" wrapArgs)).routeMode wrapOrigins (fun _ => true)
private theorem routedWrapMode_eq : routedWrapMode = fun path => path != [1, 0] := by
  funext path
  by_cases same : path = [1, 0]
  · subst path
    change (Tree.fromRaw true (.call "#wrap" wrapArgs)).routeMode wrapOrigins (fun _ => true) [1, 0] = false
    rw [Tree.routeMode_found (Tree.fromRaw true (.call "#wrap" wrapArgs))
      (Tree.fromRaw true wrapArgs[0]) wrapOrigins (fun _ => true) [1, 0] [0] rfl
      (Tree.fromRaw_at_child (raw := .call "#wrap" wrapArgs) true (i := 0) rfl [])]
    exact Tree.checked_fromRaw true wrapArgs[0]
  · simp [routedWrapMode, wrapOrigins, Tree.routeMode, same]
/-- Routing through the conversion prefix preserves the whole suffix function,
including the generated conversion root and every unmapped descendant. -/
example : routedWrapMode.at [1] =
    (Tree.fromRaw true wrapArgs[0]).routeMode
      (fun suffix => if suffix = [0] then some [] else none) (fun _ => true) := by
  apply Tree.routeMode_at _ _ wrapOrigins _ (fun _ => true) [1] [0]
    (Tree.fromRaw_at_child true (i := 0) rfl [])
  intro suffix
  simp [wrapOrigins]
/-- The actual registered wrapping node is routed across the inserted conversion:
raw [0] supplies resolved [1,0], while the generated outer addition uses fallback true. -/
example : routedWrapMode [] = true ∧ routedWrapMode [1, 0] = false ∧
    routedWrapMode [1, 0, 0] = true := by rw [routedWrapMode_eq]; decide
private theorem routed_runtime_legacy {E Δ} (G : Source.Glob E) (F : Source.Fr)
    (pipeline : G.pipeline = .legacy) :
    (Expr.mk (runtime : Source.RExpr E Δ (.int Source.IntTy.u8)) (fun path => path != [1, 0])).eval G F 8 =
      pure (.val (Source.intWrap Source.IntTy.u8 1)) := by cases G; cases pipeline; rfl
private theorem routed_runtime_ir {E Δ} (G : Source.Glob E) (F : Source.Fr)
    (pipeline : G.pipeline = .viaIR) :
    (Expr.mk (runtime : Source.RExpr E Δ (.int Source.IntTy.u8)) (fun path => path != [1, 0])).eval G F 8 =
      pure (.val (Source.intWrap Source.IntTy.u8 1)) := by cases G; cases pipeline; rfl
/-- The inferred registered computation uses the routed raw flag, under both pipelines. -/
example (T : Decode.Tables) (Γ : Source.Ctx) (G : Source.Glob Γ.env) (F : Source.Fr) :
    ((active T Γ).2.val.annotate routedWrapMode).eval G F 8 =
      pure (.val (Source.intWrap Source.IntTy.u8 1)) := by
  rw [Decode.AnnotatedExpr.Expr.eval, Registered.erase_annotate, active_term, routedWrapMode_eq]
  cases pipeline : G.pipeline with
  | legacy => exact routed_runtime_legacy G F pipeline
  | viaIR => exact routed_runtime_ir G F pipeline
/-- A supplied origin can be absent; its path-specific fallback is still retained. -/
example (fallback : Mode) :
    (Tree.fromRaw true (.num 1)).routeMode (fun _ => some [7]) fallback [2] = fallback [2] :=
  Tree.routeMode_fallback _ _ _ _ (by simp [Tree.at, children, RawExpr.parts])

private def routedWrapLink (T : Decode.Tables) (Γ : Source.Ctx) :
    Decode.AnnotatedExpr.ChildLink ((active T Γ).2.val.annotate (fun _ => true))
      (Expr.mk (.binary .add (castArg true) (castArg false)) (fun _ => true)) where
  path := [1, 0]
  occurrence := by
    change (Expr.mk (active T Γ).2.val.typed.toR (fun _ => true)).at [1, 0] = _
    rw [active_term]
    rfl
/-- Actual registered inference, raw lookup and routing construct the wrapped child's
placement with its complete suffix mode; checkedness is derived rather than assumed. -/
example (T : Decode.Tables) (Γ : Source.Ctx) :
    Nonempty (Placement (Tree.fromRaw true (.call "#wrap" wrapArgs))
      ((active T Γ).2.val.annotate routedWrapMode)
      (Expr.mk (.binary .add (castArg true) (castArg false)) (routedWrapMode.at [1, 0]))) := by
  exact ⟨Placement.ofRouted (routedWrapLink T Γ) (Tree.fromRaw true (.call "#wrap" wrapArgs))
    (Tree.fromRaw true wrapArgs[0]) wrapOrigins (fun _ => true) [0] rfl
    (Tree.fromRaw_at_child (raw := .call "#wrap" wrapArgs) true (i := 0) rfl [])⟩

/-- The wrapped child mode is constructed from its local map, not supplied as an
arbitrary suffix equality. Every unmapped descendant keeps the checked fallback. -/
example (T : Decode.Tables) (Γ : Source.Ctx) :
    Nonempty (Placement (Tree.fromRaw true (.call "#wrap" wrapArgs))
      ((active T Γ).2.val.annotate routedWrapMode)
      (Expr.mk (.binary .add (castArg true) (castArg false))
        ((Tree.fromRaw true wrapArgs[0]).routeMode
          (fun suffix => if suffix = [] then some [] else none) (fun _ => true)))) := by
  refine ⟨Placement.ofRoutedSubtree (routedWrapLink T Γ)
    (Tree.fromRaw true (.call "#wrap" wrapArgs)) (Tree.fromRaw true wrapArgs[0])
    wrapOrigins (fun suffix => if suffix = [] then some [] else none) (fun _ => true) [0]
    (Tree.fromRaw_at_child (raw := .call "#wrap" wrapArgs) true (i := 0) rfl []) rfl ?_⟩
  intro suffix
  simp [routedWrapLink, wrapOrigins]

/-- Repeated selections route to the same original; a name missing from the zip
and an absent declaration position have no origin, including their descendants. -/
example : let origins := namedOrigins ["x", "y"] [.binop .addW (.num 1) (.num 2)] ["x", "x", "y"]
    origins [0, 1] = some [0, 1] ∧ origins [1, 1] = some [0, 1] ∧
      origins [2] = none ∧ origins [3, 0] = none := by
  decide
/-- The routed mode equals the full selected-call mode without assuming valid callback guards. -/
example (ambient : Bool) (f : String) :
    (Tree.fromRaw ambient (.named f ["x", "y"] [.binop .addW (.num 1) (.num 2)])).routeMode
      (namedOrigins ["x", "y"] [.binop .addW (.num 1) (.num 2)] ["x", "x", "y"])
      (fun _ => ambient) =
      (Tree.fromRaw ambient (.call f [.binop .addW (.num 1) (.num 2),
        .binop .addW (.num 1) (.num 2), .num 0])).mode ambient :=
  namedOrigins_selected_mode ambient f ["x", "y"] [.binop .addW (.num 1) (.num 2)] ["x", "x", "y"]

/-- The actual constant root is mapped: arbitrary fallback functions, including
opposite root flags, give the same entire computation at every horizon. -/
example {E : Source.Env} {Γ : Source.RCtx} (fallback fallback' : Mode)
    (G : Source.Glob E) (F : Source.Fr) (n : Nat)
    (p : Source.FailureExecution.RuntimePlan) (known reverse : Bool) :
    let tree := Tree.fromRaw true (.num 1)
    let root : Decode.AnnotatedExpr.Term E Γ := .expr (.const (Source.Q.ofInt 1))
    root.eval G F n (tree.routeMode (fun _ => some []) fallback) p known reverse =
      root.eval G F n (tree.routeMode (fun _ => some []) fallback') p known reverse := by
  apply Tree.eval_routeMode_fallback
  intro path τ e found absent
  simp [Tree.at] at absent

/-- Resolved prefixes may skip a helper slot and duplicate a selected argument.
The composed map retains nested wrapping and synthetic-zero fallback modes. -/
example (ambient : Bool) (f : String) :
    let args : List RawExpr := [.binop .addW (.num 1) (.num 2)]
    let selected : List Nat → Option (List Nat) := fun path => match path with
      | 0 :: suffix => some (0 :: suffix)
      | 1 :: 0 :: suffix => some (1 :: suffix)
      | 2 :: suffix => some (2 :: suffix)
      | _ => none
    (Tree.fromRaw ambient (.named f ["x", "y"] args)).routeMode
      (fun path => (selected path).bind (namedOrigins ["x", "y"] args ["x", "x", "y"]))
      (fun _ => ambient) =
    (Tree.fromRaw ambient (.call f [.binop .addW (.num 1) (.num 2),
      .binop .addW (.num 1) (.num 2), .num 0])).routeMode selected (fun _ => ambient) :=
  namedOrigins_route_mode ambient f ["x", "y"] _ ["x", "x", "y"] _

private def namedBuiltinArgs : List RawExpr := [.num 1, wrapArgs[0], .num 3]
private def namedBuiltinOrigins (path : List Nat) : Option (List Nat) :=
  (if path = [0, 0] then some [0] else none).bind
    (namedOrigins ["b", "a", "m"] namedBuiltinArgs ["a", "b", "m"])
private def namedBuiltinFallback (path : List Nat) : Bool :=
  if path = [0, 0] then true else (Expr.builtin true .addmod builtinArgs (by rfl)).mode path
private def namedBuiltinMode : Mode :=
  (Tree.fromRaw true (.named "#mod" ["b", "a", "m"] namedBuiltinArgs)).routeMode
    namedBuiltinOrigins namedBuiltinFallback
/-- The selected list is the actual registered fixture's input, not a new spelling assumption. -/
example : (namedSelections ["b", "a", "m"] namedBuiltinArgs ["a", "b", "m"]).map Prod.snd =
    builtinRaw := rfl
/-- The real builtin helper prefix routes to the original second named argument. -/
example : namedBuiltinOrigins [0, 0] = some [1] := by decide
private theorem namedBuiltinMode_eq :
    namedBuiltinMode = (Expr.builtin true .addmod builtinArgs (by rfl)).mode := by
  funext path
  by_cases same : path = [0, 0]
  · subst path
    change (Tree.fromRaw true (.named "#mod" ["b", "a", "m"] namedBuiltinArgs)).routeMode
      namedBuiltinOrigins namedBuiltinFallback [0, 0] = false
    simpa only [Tree.checked_fromRaw, wrapArgs, List.getElem_cons_zero, rootMode] using
      (Tree.routeMode_found (Tree.fromRaw true (.named "#mod" ["b", "a", "m"] namedBuiltinArgs))
        (Tree.fromRaw true wrapArgs[0]) namedBuiltinOrigins namedBuiltinFallback [0, 0] [1] rfl
        (Tree.fromRaw_at_child (raw := .named "#mod" ["b", "a", "m"] namedBuiltinArgs)
          true (i := 1) rfl []))
  · simp [namedBuiltinMode, namedBuiltinOrigins, Tree.routeMode, namedBuiltinFallback, same]
/-- Placement uses actual chosen registered inference and the original named tree.
The routed child retains its complete suffix; no named callback run is asserted. -/
example (T : Decode.Tables) :
    Nonempty (Placement (Tree.fromRaw true (.named "#mod" ["b", "a", "m"] namedBuiltinArgs))
      ((builtinActual T).2.val.annotate namedBuiltinMode)
      (Expr.mk (.binary .add (castArg true) (castArg false)) (namedBuiltinMode.at [0, 0]))) := by
  let link : Decode.AnnotatedExpr.ChildLink
      ((builtinActual T).2.val.annotate (fun _ => true))
      (Expr.mk (.binary .add (castArg true) (castArg false)) (fun _ => true)) := ⟨[0, 0], rfl⟩
  exact ⟨Placement.ofNamedRouted (ambient := true) (f := "#mod")
    (ns := ["b", "a", "m"]) (args := namedBuiltinArgs) (ps := ["a", "b", "m"])
    link (Tree.fromRaw true wrapArgs[0])
    (fun path => if path = [0, 0] then some [0] else none) namedBuiltinFallback [0] [1]
    rfl rfl (Tree.fromRaw_at_child
      (raw := .call "#mod" ((namedSelections ["b", "a", "m"] namedBuiltinArgs ["a", "b", "m"]).map Prod.snd))
      true (i := 0) rfl [])⟩
/-- The same routed annotation executes the wrapping argument and returns one
under both Source pipelines, after actual selected registered inference. -/
example (T : Decode.Tables) (G : Source.Glob callCtx.env) (F : Source.Fr) :
    ((builtinActual T).2.val.annotate namedBuiltinMode).eval G F 8 =
      pure (.val (Source.intWrap Source.IntTy.u256 1)) := by
  rw [namedBuiltinMode_eq]
  change (Expr.builtin true .addmod builtinArgs (by rfl)).eval G F 8 = _
  rw [Expr.eval_builtin]
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩
  cases pipeline <;> rfl

/-- A real callback advances the counter. Continuations may disagree elsewhere,
including at the input counter, while agreeing at this actual returned state. -/
example {α} (C : Contract) [FreshNames] (rc : ElabRec C) (ambient : Bool)
    (fields : C.structFields "Pair" = [("a", .prim .uint), ("b", .prim .uint)])
    (t : Tree (.named "Pair" ["b", "a"] [.num 2]))
    (next : SProg C → (Σ out, Tree (.named "Pair" ["b", "a"] [.num 2]) × Tree out) → ElabM α)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    let changed : ElabRec C := {rc with
      hoist := fun _ _ state cache => .ok ((([], .num 0), (state.1, state.2 + 1)), cache)}
    (do let (program, out) ← t.hoistSyntax C changed ambient; next program out) sc st memo =
      (do let (program, out) ← t.hoistSyntax C changed ambient
          (fun scope state cache => if state.2 = st.2 + 1 then next program out scope state cache
            else .error "unreached counter")) sc st memo := by
  dsimp only
  refine Tree.hoistSyntax_named_continuation_congr C _ "Pair" ["b", "a"] [.num 2] t ambient next
    (fun program out scope state cache => if state.2 = st.2 + 1 then next program out scope state cache
      else .error "unreached counter") ?_ ?_ ?_ sc st memo ?_
  · simp [fields]
  · simp [fields]
  · simp [fields, RawExpr.hasIncDec, RawExpr.any]
  · intro program out middle middleMemo run
    change Except.ok ((([], .num 0), (st.1, st.2 + 1)), memo) =
      Except.ok (((program, out), middle), middleMemo) at run
    cases run
    simp

/-- The selected call advances the counter under two callbacks that differ on
noncalls; the replacement continuation only agrees at the returned counter. -/
example {α} (C : Contract) [FreshNames] (rc : ElabRec C) (ambient : Bool)
    (fields : C.structFields "Pair" = [("a", .prim .uint), ("b", .prim .uint)])
    (t : Tree (.named "Pair" ["b", "a"] [.num 2]))
    (next : SProg C → (Σ out, Tree (.named "Pair" ["b", "a"] [.num 2]) × Tree out) → ElabM α)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    let changed : ElabRec C := {rc with
      hoist := fun _ _ state cache => .ok ((([], .num 0), (state.1, state.2 + 1)), cache)}
    let restricted : ElabRec C := {changed with hoist := fun raw => match raw with
      | .call _ _ => changed.hoist raw
      | _ => fun _ _ _ => .error "unselected callback"}
    (do let (program, out) ← t.hoistSyntax C changed ambient; next program out) sc st memo =
      (do let (program, out) ← t.hoistSyntax C restricted ambient
          (fun scope state cache => if state.2 = st.2 + 1 then next program out scope state cache
            else .error "unreached counter")) sc st memo := by
  dsimp only
  refine Tree.hoistSyntax_named_bind_congr C _ _ "Pair" ["b", "a"] [.num 2] t ambient next
    (fun program out scope state cache => if state.2 = st.2 + 1 then next program out scope state cache
      else .error "unreached counter") ?_ ?_ ?_ sc st memo rfl ?_
  · simp [fields]
  · simp [fields]
  · simp [fields, RawExpr.hasIncDec, RawExpr.any]
  · intro program out middle middleMemo run
    change Except.ok ((([], .num 0), (st.1, st.2 + 1)), memo) =
      Except.ok (((program, out), middle), middleMemo) at run
    cases run
    simp

end Solidity.Examples.Lowering.Total.AnnotatedExpr
