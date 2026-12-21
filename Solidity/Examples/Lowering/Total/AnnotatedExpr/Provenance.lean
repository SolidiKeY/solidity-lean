import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr
import Solidity.Correctness.Lowering.Total.ArithmeticInference.Steps
import Solidity.Correctness.Lowering.Total.CalleeInference
namespace Solidity.Examples.Lowering.Total.AnnotatedExpr
open Solidity.Correctness.Lowering.Total
open Decode.RegisteredAnnotation CallSpellExt Decode.AnnotatedExpr
namespace ModeControl

private def u8 (n : Nat) : Source.Syn .expr :=
  .call (.elemType (.int false 8 (by decide)) (by decide)) (.positional (.cons (Decode.num n) .nil))
private def rawByte (n : Nat) : RawExpr := .call "uint8" [.num n]
private def rawSubtraction : RawExpr := .binop .sub (rawByte 1) (rawByte 255)
private def raw : RawExpr := .binop .addW (rawByte 1) rawSubtraction
private def entry : CallSpelling := ⟨"#nested", fun
  | [.binop .addW (.call "uint8" [.num outer])
      (.binop .sub (.call "uint8" [.num left]) (.call "uint8" [.num right]))] =>
      some (.addSub .add (u8 outer) (.addSub .sub (u8 left) (u8 right)))
  | _ => none⟩
private def originalCall : RawExpr := .call "#nested" [raw]
private def inferred (T : Decode.Tables) (Γ : Source.Ctx) :=
  (Registered.inferSyntax T [entry] Γ "#nested" [raw] 5 true).get (by rfl)
private def mode (innerChecked : Bool) : Mode
  | [] => false
  | [1, 0] => innerChecked
  | _ => true
private def annotated (T : Decode.Tables) (Γ : Source.Ctx) (innerChecked : Bool) :
    Expr Γ.env Γ.tys (.int Source.IntTy.u8) := (inferred T Γ).2.val.annotate (mode innerChecked)
private def castByte {E : Source.Env} {Δ : Source.RCtx} (b : Bool) :
    Source.RExpr E Δ (.int Source.IntTy.u8) :=
  if b then .convExplicit (.const (Source.Q.ofInt 255)) (by rfl)
  else .convExplicit (.const (Source.Q.ofInt 1)) (by rfl)
private def arg {E : Source.Env} {Δ : Source.RCtx} (b : Bool) :
    Source.RExpr E Δ (.int Source.IntTy.u8) := .conv (castByte b) (.inr rfl)
private def subtraction {E : Source.Env} {Δ : Source.RCtx} :
    Source.RExpr E Δ (.int Source.IntTy.u8) := .binary .sub (arg false) (arg true)
private def body {E : Source.Env} {Δ : Source.RCtx} :
    Source.RExpr E Δ (.int Source.IntTy.u8) :=
  .binary .add (arg false) (.conv subtraction (.inr rfl))
private theorem inferred_body (T : Decode.Tables) (Γ : Source.Ctx) :
    (inferred T Γ).2.val.typed.toR = body := rfl
/-- The selected raw origin and root check accept both descendant mode assignments. -/
def placed (T : Decode.Tables) (Γ : Source.Ctx) (innerChecked : Bool) :
    Placement (inferred T Γ).2.val.provenance (annotated T Γ innerChecked)
      (annotated T Γ innerChecked) where
  path := []
  occurrence := rfl
  rawPath := [0]
  original := raw
  tree := Tree.fromRaw true raw
  origin := by
    rw [(inferred T Γ).2.property.2]
    exact Tree.fromRaw_at_child (raw := originalCall) (child := raw) true (i := 0) rfl []
  checked := by
    change false = (Tree.fromRaw true raw).checked
    exact (Tree.checked_fromRaw true raw).symm
/-- The selected original subtraction is actually present under the registered call. -/
theorem raw_subtraction_origin (T : Decode.Tables) (Γ : Source.Ctx) :
    (inferred T Γ).2.val.provenance.at [0, 1] =
      some ⟨rawSubtraction, Tree.fromRaw true rawSubtraction⟩ := by
  calc
    (inferred T Γ).2.val.provenance.at [0, 1] = (Tree.fromRaw true originalCall).at [0, 1] :=
      congrArg (fun tree => tree.at [0, 1]) (inferred T Γ).2.property.2
    _ = (Tree.fromRaw true raw).at [1] :=
      Tree.fromRaw_at_child true (i := 0) rfl [1]
    _ = some ⟨rawSubtraction, Tree.fromRaw true rawSubtraction⟩ :=
      Tree.fromRaw_at_child true (i := 1) rfl []
/-- The inserted conversion makes the resolved child path longer than its direct typed slot. -/
theorem resolved_subtraction_origin (T : Decode.Tables) (Γ : Source.Ctx) (innerChecked : Bool) :
    (annotated T Γ innerChecked).at [1, 0] =
      some ⟨.int Source.IntTy.u8, ⟨subtraction, (mode innerChecked).at [1, 0]⟩⟩ := by
  change (Expr.mk (inferred T Γ).2.val.typed.toR (mode innerChecked)).at [1, 0] = _
  rw [inferred_body] <;> rfl
/-- The checked annotation agrees at this reached child; the unchecked option does not. -/
theorem actual_descendant_mode (T : Decode.Tables) (Γ : Source.Ctx) :
    (((inferred T Γ).2.val.provenance.at [0, 1]).map fun child => child.2.checked) = some true ∧
      (annotated T Γ true).mode [1, 0] = true ∧ (annotated T Γ false).mode [1, 0] = false := by
  simp only [raw_subtraction_origin, Option.map_some]
  exact ⟨congrArg some (Tree.checked_fromRaw true rawSubtraction), rfl, rfl⟩
/-- Checking the real nested subtraction propagates the arithmetic panic. -/
theorem checked_subtraction (T : Decode.Tables) (Γ : Source.Ctx) (G : Source.Glob Γ.env) (F : Source.Fr) :
    (annotated T Γ true).eval G F 8 = Source.EM.lift (Source.panic .arithmetic) := by
  change (Expr.mk (inferred T Γ).2.val.typed.toR (mode true)).eval G F 8 = _
  rw [inferred_body]
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩
  cases pipeline <;> rfl
/-- With the same placement and an unchecked subtraction, the value is three. -/
theorem unchecked_subtraction (T : Decode.Tables) (Γ : Source.Ctx) (G : Source.Glob Γ.env) (F : Source.Fr) :
    (annotated T Γ false).eval G F 8 = pure (.val (Source.intWrap Source.IntTy.u8 3)) := by
  change (Expr.mk (inferred T Γ).2.val.typed.toR (mode false)).eval G F 8 = _
  rw [inferred_body]
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩
  cases pipeline <;> rfl
/-- Actual checkedness at the reached subtraction constructs its local child placement. -/
def checked_placement (T : Decode.Tables) (Γ : Source.Ctx) :
    Placement (inferred T Γ).2.val.provenance (annotated T Γ true)
      (Expr.mk subtraction ((mode true).at [1, 0])) where
  path := [1, 0]
  occurrence := resolved_subtraction_origin T Γ true
  rawPath := [0, 1]
  original := rawSubtraction
  tree := Tree.fromRaw true rawSubtraction
  origin := raw_subtraction_origin T Γ
  checked := by
    change true = (Tree.fromRaw true rawSubtraction).checked
    exact (Tree.checked_fromRaw true rawSubtraction).symm
/-- The unchecked child cannot be placed at these actual raw and resolved occurrences. -/
theorem unchecked_not_placed (T : Decode.Tables) (Γ : Source.Ctx) :
    ¬ ∃ link : Placement (inferred T Γ).2.val.provenance (annotated T Γ false)
        (Expr.mk subtraction ((mode false).at [1, 0])),
      link.path = [1, 0] ∧ link.rawPath = [0, 1] := by
  rintro ⟨link, typedPath, rawPath⟩
  have mismatch := link.mode_eq true
  rw [typedPath, rawPath] at mismatch
  simp only [Tree.mode, raw_subtraction_origin, Option.map_some, Option.getD_some,
    Tree.checked_fromRaw] at mismatch
  change false = true at mismatch
  contradiction
example (T : Decode.Tables) (Γ : Source.Ctx) :
    (checked_placement T Γ).path = [1, 0] ∧ (checked_placement T Γ).rawPath = [0, 1] := ⟨rfl, rfl⟩
/-- A generated conversion needs a typed link, not an invented raw origin. -/
private def converted_placement (T : Decode.Tables) (Γ : Source.Ctx) :
    Placement (inferred T Γ).2.val.provenance ((annotated T Γ true).convert false (.inr rfl))
      (Expr.mk subtraction ((mode true).at [1, 0])) :=
  Placement.lift ⟨[0], Expr.convert_child false (annotated T Γ true) (.inr rfl)⟩
    (checked_placement T Γ)
/-- The extra typed conversion leaves the raw child origin unchanged. -/
example (T : Decode.Tables) (Γ : Source.Ctx) :
    (converted_placement T Γ).path = [0, 1, 0] ∧
      (converted_placement T Γ).rawPath = [0, 1] :=
  Placement.lift_paths _ (checked_placement T Γ)
/-- Every checked child suffix survives beneath the new unchecked conversion. -/
example (T : Decode.Tables) (Γ : Source.Ctx) :
    ((annotated T Γ true).convert false (.inr rfl)).mode.at [0, 1, 0] =
      (mode true).at [1, 0] :=
  Expr.mode_at_of_at (converted_placement T Γ).occurrence
/-- Installation in the left cast preserves the right subtraction below a shared generated conversion. -/
private def independentlyPlaced (T : Decode.Tables) (Γ : Source.Ctx) (other : Mode) :=
  (converted_placement T Γ).replaceElsewhere [0] [0] [0] 0 1 other rfl (by decide)
example (T : Decode.Tables) (Γ : Source.Ctx) (other : Mode) :
    (independentlyPlaced T Γ other).path = [0, 1, 0] ∧
      (independentlyPlaced T Γ other).rawPath = [0, 1] ∧
      (independentlyPlaced T Γ other).tree = (converted_placement T Γ).tree := ⟨rfl, rfl, rfl⟩
/-- The selected child keeps its entire annotation after the independent installation. -/
example (T : Decode.Tables) (Γ : Source.Ctx) (other : Mode) :
    (Expr.mk ((annotated T Γ true).convert false (.inr rfl)).term
      (((annotated T Γ true).convert false (.inr rfl)).mode.replace [0, 0, 0] other)).at [0, 1, 0] =
      some ⟨.int Source.IntTy.u8, Expr.mk subtraction ((mode true).at [1, 0])⟩ :=
  (independentlyPlaced T Γ other).occurrence
/-- The installation actually reaches the separate left cast, not a fictional sibling slot. -/
example (T : Decode.Tables) (Γ : Source.Ctx) (other : Mode) :
    (Expr.mk ((annotated T Γ true).convert false (.inr rfl)).term
      (((annotated T Γ true).convert false (.inr rfl)).mode.replace [0, 0, 0] other)).at [0, 0, 0] =
      some ⟨.int Source.IntTy.u8, Expr.mk (castByte false) other⟩ := by
  have found : ((annotated T Γ true).convert false (.inr rfl)).at [0, 0, 0] =
      some ⟨.int Source.IntTy.u8, Expr.mk (castByte false)
        (((annotated T Γ true).convert false (.inr rfl)).mode.at [0, 0, 0])⟩ := by
    change (Expr.mk (.conv (inferred T Γ).2.val.typed.toR (.inr rfl)) _).at _ = _
    rw [inferred_body]
    rfl
  rw [Expr.at_reannotate found, Mode.replace_at]
/-- The inferred outer left cast has its own actual raw origin through a common conversion. -/
private def leftCastPlacement (T : Decode.Tables) (Γ : Source.Ctx) :
    Placement (inferred T Γ).2.val.provenance (annotated T Γ true)
      (Expr.mk (castByte false) ((mode true).at [0, 0])) where
  path := [0, 0]
  occurrence := by
    change (Expr.mk (inferred T Γ).2.val.typed.toR (mode true)).at _ = _
    rw [inferred_body]
    rfl
  rawPath := [0, 0]
  original := rawByte 1
  tree := Tree.fromRaw true (rawByte 1)
  origin := by
    rw [(inferred T Γ).2.property.2]
    rw [Tree.fromRaw_at_child true (i := 0) rfl [0]]
    exact Tree.fromRaw_at_child true (i := 0) rfl []
  checked := (Tree.checked_fromRaw true (rawByte 1)).symm
private def pairedPlacements (T : Decode.Tables) (Γ : Source.Ctx) (la rb : Nat → Mode) :=
  (leftCastPlacement T Γ).replacePair (checked_placement T Γ) [] [0] [0] 0 1 rfl rfl (by decide)
    (Mode.node true la) (Mode.node true rb)
    (Tree.checked_fromRaw true (rawByte 1)).symm (Tree.checked_fromRaw true rawSubtraction).symm
/-- Both independent complete child modes coexist under the same actual inferred parent. -/
example (T : Decode.Tables) (Γ : Source.Ctx) (la rb : Nat → Mode) :
    let updated := Expr.mk (annotated T Γ true).term
      (((mode true).replace [0, 0] (Mode.node true la)).replace [1, 0] (Mode.node true rb))
    updated.at [0, 0] = some ⟨.int Source.IntTy.u8, Expr.mk (castByte false) (Mode.node true la)⟩ ∧
      updated.at [1, 0] = some ⟨.int Source.IntTy.u8, Expr.mk subtraction (Mode.node true rb)⟩ :=
  ⟨(pairedPlacements T Γ la rb).1.occurrence, (pairedPlacements T Γ la rb).2.occurrence⟩
/-- Installation retains the two original raw origins without asserting a path bijection. -/
example (T : Decode.Tables) (Γ : Source.Ctx) (la rb : Nat → Mode) :
    (pairedPlacements T Γ la rb).1.rawPath = [0, 0] ∧
      (pairedPlacements T Γ la rb).2.rawPath = [0, 1] ∧
      (pairedPlacements T Γ la rb).1.tree = (leftCastPlacement T Γ).tree ∧
      (pairedPlacements T Γ la rb).2.tree = (checked_placement T Γ).tree := ⟨rfl, rfl, rfl, rfl⟩
private def quietCastMode : Mode := ((mode true).at [0, 0]).replace [0] (fun _ => false)
private def quietSubMode : Mode := ((mode true).at [1, 0]).replace [0, 0, 0] (fun _ => false)
private def castConstant {E : Source.Env} {Δ : Source.RCtx} :
    ChildLink (Expr.mk (castByte (E := E) (Δ := Δ) false) ((mode true).at [0, 0]))
      (Expr.mk (.const (Source.Q.ofInt 1)) (((mode true).at [0, 0]).at [0])) where
  path := [0]
  occurrence := rfl
private def subConstant {E : Source.Env} {Δ : Source.RCtx} :
    ChildLink (Expr.mk (subtraction (E := E) (Δ := Δ)) ((mode true).at [1, 0]))
      (Expr.mk (.const (Source.Q.ofInt 1)) (((mode true).at [1, 0]).at [0, 0, 0])) where
  path := [0, 0, 0]
  occurrence := rfl
private def quietPair (T : Decode.Tables) (Γ : Source.Ctx) :=
  (leftCastPlacement T Γ).replacePair (checked_placement T Γ) [] [0] [0] 0 1 rfl rfl (by decide)
    quietCastMode quietSubMode
    (Tree.checked_fromRaw true (rawByte 1)).symm (Tree.checked_fromRaw true rawSubtraction).symm
/-- Independently derived constant actions preserve the actual inferred parent under both installations. -/
example (T : Decode.Tables) (Γ : Source.Ctx) (G : Source.Glob Γ.env) (F : Source.Fr)
    (n : Nat) (p : Source.FailureExecution.RuntimePlan) (known : Bool) :
    (annotated T Γ true).eval G F n p known =
      (Expr.mk (annotated T Γ true).term
        (((mode true).replace [0, 0] quietCastMode).replace [1, 0] quietSubMode)).eval G F n p known :=
  (leftCastPlacement T Γ).eval_replacePair (checked_placement T Γ) [] [0] [0] 0 1 rfl rfl (by decide)
    quietCastMode quietSubMode G F n p known
    (fun frame k _ => castConstant.eval_replace_const (fun _ => false) G frame k p known)
    (fun frame k _ => subConstant.eval_replace_const (fun _ => false) G frame k p known)
/-- The same updated root also retains both actual raw placements, under their separate root guards. -/
example (T : Decode.Tables) (Γ : Source.Ctx) :
    let updated := Expr.mk (annotated T Γ true).term
      (((mode true).replace [0, 0] quietCastMode).replace [1, 0] quietSubMode)
    updated.at [0, 0] = some ⟨.int Source.IntTy.u8, Expr.mk (castByte false) quietCastMode⟩ ∧
      updated.at [1, 0] = some ⟨.int Source.IntTy.u8, Expr.mk subtraction quietSubMode⟩ ∧
      (quietPair T Γ).1.rawPath = [0, 0] ∧ (quietPair T Γ).2.rawPath = [0, 1] :=
  ⟨(quietPair T Γ).1.occurrence, (quietPair T Γ).2.occurrence, rfl, rfl⟩
/-- Each real constant's flag changes, while both placed child roots remain checked. -/
example : quietCastMode [0] = false ∧ quietSubMode [0, 0, 0] = false ∧
    quietCastMode [] = true ∧ quietSubMode [] = true := ⟨rfl, rfl, rfl, rfl⟩
/-- A tuple's actual argument helper has no operational root flag; all expression flags stay checked. -/
example (T : Decode.Tables) (Γ : Source.Ctx) (G : Source.Glob Γ.env) (F : Source.Fr)
    (n : Nat) (p : Source.FailureExecution.RuntimePlan) (known reverse : Bool) :
    let root : Term Γ.env Γ.tys := .expr (.tuple (.cons (inferred T Γ).2.val.typed.toR .nil))
    root.eval G F n (fun _ => true) p known reverse =
      root.eval G F n (Mode.replace (fun _ => true) [0] (Mode.node false (fun _ _ => true)))
        p known reverse := by
  dsimp only
  apply Term.eval_replace_modes (path := [0]) (found := rfl)
  intro query τ e occurrence
  cases query with
  | nil => cases occurrence
  | cons i suffix => rfl
/-- The installed helper flag really differs, so this is not equality of complete mode functions. -/
example : (Mode.replace (fun _ => true) [0] (Mode.node false (fun _ _ => true))) [0] = false := rfl
/-- A reached subtraction's checked flag cannot be discarded by local occurrence agreement. -/
example {E : Source.Env} {Δ : Source.RCtx} :
    ¬ (Term.expr (subtraction (E := E) (Δ := Δ))).ModesAgree
      ((mode true).at [1, 0]) ((mode false).at [1, 0]) := by
  intro agree
  have rootFlag := agree [] subtraction rfl
  cases rootFlag
/-- A real constant's changed checked bit has equal full actions at every child horizon.
The parent remains the actual chosen registered term, including both conversion edges. -/
example (T : Decode.Tables) (Γ : Source.Ctx) (innerChecked : Bool)
    (G : Source.Glob Γ.env) (F : Source.Fr) (n : Nat)
    (p : Source.FailureExecution.RuntimePlan) (known reverse : Bool) :
    let root : Term Γ.env Γ.tys := .expr (inferred T Γ).2.val.typed.toR
    root.eval G F n (mode innerChecked) p known reverse =
      root.eval G F n ((mode innerChecked).replace [0, 0, 0] (fun _ => false)) p known reverse := by
  dsimp only
  apply Term.eval_replace_action (child := .expr (.const (Source.Q.ofInt 1)))
    (path := [0, 0, 0]) (found := rfl)
  intro frame k fuel direction
  cases k <;> cases known <;> rfl
/-- The selected constant is an actual expression whose flag differs, not a helper-only edit. -/
example {E : Source.Env} {Δ : Source.RCtx} (innerChecked : Bool) :
    ¬ (Term.expr (E := E) (Γ := Δ) (.const (Source.Q.ofInt 1))).ModesAgree
      ((mode innerChecked).at [0, 0, 0]) (fun _ => false) := by
  intro agree
  have rootFlag := agree [] (.const (Source.Q.ofInt 1)) rfl
  cases rootFlag
/-- The same local constant equation composes through forward or reverse argument evaluation. -/
example (T : Decode.Tables) (Γ : Source.Ctx) (G : Source.Glob Γ.env) (F : Source.Fr)
    (n : Nat) (p : Source.FailureExecution.RuntimePlan) (known reverse : Bool) :
    let root : Term Γ.env Γ.tys := .args (.cons (inferred T Γ).2.val.typed.toR .nil)
    root.eval G F n (fun _ => true) p known reverse =
      root.eval G F n (Mode.replace (fun _ => true) [0, 0, 0, 0] (fun _ => false)) p known reverse := by
  dsimp only
  apply Term.eval_replace_action (child := .expr (.const (Source.Q.ofInt 1)))
    (path := [0, 0, 0, 0]) (found := rfl)
  intro frame k fuel direction
  cases k <;> cases known <;> rfl
private def wideningArgs (T : Decode.Tables) (Γ : Source.Ctx) (checked : Bool) :
    Decode.AnnotatedExpr.Args Γ.env Γ.tys [.int Source.IntTy.u8] := Decode.AnnotatedExpr.Args.cons (annotated T Γ checked) Decode.AnnotatedExpr.Args.nil
/-- Widening changes the helper result type, never the actual expression occurrence's type. -/
example (T : Decode.Tables) (Γ : Source.Ctx) (checked : Bool) :
    ((wideningArgs T Γ checked).convert [.int Source.IntTy.u256] (by rfl)).at [0] =
      some ⟨.int Source.IntTy.u8, annotated T Γ checked⟩ := by
  rw [Decode.AnnotatedExpr.Args.convert_at]
  rfl
/-- Original argument occurrence agreement transports through a real uint8-to-uint256 conversion. -/
example (T : Decode.Tables) (Γ : Source.Ctx) (G : Source.Glob Γ.env) (F : Source.Fr)
    (n : Nat) (p : Source.FailureExecution.RuntimePlan) (known checked : Bool) :
    let args := wideningArgs T Γ checked
    (args.convert [.int Source.IntTy.u256] (by rfl)).eval G F n p known =
      ((Decode.AnnotatedExpr.Args.mk args.term (Mode.node true args.mode.child)).convert [.int Source.IntTy.u256] (by rfl)).eval
        G F n p known := by
  dsimp only
  apply Decode.AnnotatedExpr.Args.eval_convert_congr
  intro path τ e found
  cases path with
  | nil => cases found
  | cons i suffix => rfl
/-- The actual original constant path transports its computed local equation through widening. -/
example (T : Decode.Tables) (Γ : Source.Ctx) (G : Source.Glob Γ.env) (F : Source.Fr)
    (n : Nat) (p : Source.FailureExecution.RuntimePlan) (known checked : Bool) :
    let args := wideningArgs T Γ checked
    (args.convert [.int Source.IntTy.u256] (by rfl)).eval G F n p known =
      ((Decode.AnnotatedExpr.Args.mk args.term (args.mode.replace [0, 0, 0, 0] (fun _ => false))).convert
        [.int Source.IntTy.u256] (by rfl)).eval G F n p known := by
  dsimp only
  apply Decode.AnnotatedExpr.Args.eval_convert_replace _ _ (.const (Source.Q.ofInt 1)) [0, 0, 0, 0] rfl
  intro frame k fuel
  cases k <;> cases known <;> rfl
/-- The real helper returns uint256 three under both pipelines, not an ordinary-argument RVal list. -/
example (T : Decode.Tables) (Γ : Source.Ctx) (G : Source.Glob Γ.env) (F : Source.Fr) :
    ((wideningArgs T Γ false).convert [.int Source.IntTy.u256] (by rfl)).eval G F 10 none true =
      pure (.cons (Source.intWrap Source.IntTy.u256 3) .nil) := by
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩
  cases pipeline <;> rfl
/-- A checked child's arithmetic failure remains ahead of helper conversion under both pipelines. -/
example (T : Decode.Tables) (Γ : Source.Ctx) (G : Source.Glob Γ.env) (F : Source.Fr) :
    ((wideningArgs T Γ true).convert [.int Source.IntTy.u256] (by rfl)).eval G F 10 none true =
      Source.EM.lift (Source.panic .arithmetic) := by
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩
  cases pipeline <;> rfl
/-- The converted helper retains timeout at zero rather than erasing its real fuel requirement. -/
example (T : Decode.Tables) (Γ : Source.Ctx) (G : Source.Glob Γ.env) (F : Source.Fr) :
    ((wideningArgs T Γ false).convert [.int Source.IntTy.u256] (by rfl)).eval G F 0 none true =
      Source.EM.halt .timeout := rfl
private def invalidBoolWord : List UInt8 := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2]
private def calldataBools : Source.STy := .array .calldata .bool none
private def memoryBools : Source.STy := .array .memory .bool none
private theorem invalidBoolValue : Source.beValue (Source.fitBytes 32 invalidBoolWord) = 2 := by decide
private theorem invalidBoolDecode {E : Source.Env} (F : Source.Fr) :
    Source.decodeWord E.layout (Source.cdWordAt {F with cd := invalidBoolWord} 0) .bool =
      .error (.revert []) := by
  change Source.decodeWord E.layout (Source.beValue (Source.fitBytes 32 invalidBoolWord)) .bool = _
  rw [invalidBoolValue]
  rfl
private theorem invalidBoolConversion {E : Source.Env} {Δ : Source.RCtx} (F : Source.Fr) :
    (Source.cdToMem {F with cd := invalidBoolWord} memoryBools 0 1 : Source.EM E Δ _) =
      Source.EM.halt (.revert []) := by
  simp only [Source.cdToMem, memoryBools]
  simp only [Source.STy.loc?]
  rw [show List.range 1 = [0] from rfl, List.mapM_cons, List.mapM_nil]
  rw [Nat.mul_zero, Nat.zero_add, invalidBoolDecode (E := E) F]
  rfl
private def calldataArgs {E : Source.Env} (m : Mode) :
    Decode.AnnotatedExpr.Args E [calldataBools] [calldataBools] :=
  Decode.AnnotatedExpr.Args.cons ⟨.local .here, m⟩ Decode.AnnotatedExpr.Args.nil
/-- The stateful read succeeds before conversion, retaining the exact calldata reference and state. -/
example {E : Source.Env} (G : Source.Glob E) (F : Source.Fr) (m : Mode) (state : Source.St E) :
    ((calldataArgs m).eval G {F with cd := invalidBoolWord} 2 none true false).run
      (.cons (.cdRef rfl 0 1) .nil, state) =
        (.ok (.cons (.val (.cdRef rfl 0 1)) .nil), (.cons (.cdRef rfl 0 1) .nil, state)) := rfl
private theorem calldataArgs_run {E : Source.Env} (G : Source.Glob E) (F : Source.Fr)
    (m : Mode) (state : Source.St E) :
    (((calldataArgs m).convert [memoryBools] (by rfl)).eval G F 2 none true).run
      (.cons (.cdRef rfl 0 1) .nil, state) =
    ((do
      let v ← Source.cdToMem F memoryBools 0 1
      let x ← Source.getV v
      pure (.cons x .nil)) : Source.EM E [calldataBools] (Source.Vals E.layout [memoryBools])).run
        (.cons (.cdRef rfl 0 1) .nil, state) := rfl
/-- Actual calldata-to-memory conversion rejects Boolean word two, before allocation or tail effects. -/
example {E : Source.Env} (G : Source.Glob E) (F : Source.Fr) (m : Mode) (state : Source.St E) :
    (((calldataArgs m).convert [memoryBools] (by rfl)).eval
      G {F with cd := invalidBoolWord} 2 none true).run
      (.cons (.cdRef rfl 0 1) .nil, state) =
        (.error (.revert []), (.cons (.cdRef rfl 0 1) .nil, state)) := by
  rw [calldataArgs_run G {F with cd := invalidBoolWord} m state]
  rw [invalidBoolConversion F]
  rfl
/-- Changing only this real local child's mode preserves the complete converted action at every horizon. -/
example {E : Source.Env} (G : Source.Glob E) (F : Source.Fr) (old fresh : Mode) (n : Nat)
    (p : Source.FailureExecution.RuntimePlan) (known : Bool) :
    ((calldataArgs old).convert [memoryBools] (by rfl)).eval G F n p known =
      ((Decode.AnnotatedExpr.Args.mk (calldataArgs (E := E) old).term
        ((calldataArgs (E := E) old).mode.replace [0] fresh)).convert [memoryBools] (by rfl)).eval G F n p known := by
  apply Decode.AnnotatedExpr.Args.eval_convert_replace _ _ (.local .here) [0] rfl
  intro frame k fuel
  cases k <;> cases known <;> rfl
/-- The local-read specialization composes through a real explicit conversion without assuming its result. -/
example {E : Source.Env} {Δ : Source.RCtx} (i : Source.Idx Δ (.int Source.IntTy.u8))
    (G : Source.Glob E) (F : Source.Fr) (n : Nat) (old fresh : Mode)
    (p : Source.FailureExecution.RuntimePlan) (known : Bool) :
    let root := Expr.convertExplicit true (Expr.mk (.local i) old)
      (show (Source.STy.int Source.IntTy.u8).explicit E.isBase E.mapFree (.int Source.IntTy.u256) = true from rfl)
    root.eval G F n p known = (Expr.mk root.term (root.mode.replace [0] fresh)).eval G F n p known := by
  dsimp only
  exact (⟨[0], rfl⟩ : ChildLink _ (Expr.mk (.local i) old)).eval_replace_local fresh G F n p known
private def writeCtx : Source.Ctx :=
  { env := (Source.Syn.unit .nil).env, scope := none,
    locals := [("dst", .int Source.IntTy.u256), ("src", .int Source.IntTy.u8)] }
private def writeEntry : CallSpelling :=
  ⟨"#copyLocal", fun _ => some (.assign .assign (.ident "dst") (.ident "src"))⟩
private def writeInferred (T : Decode.Tables) :=
  (Registered.inferSyntax T [writeEntry] writeCtx "#copyLocal" [] 4 true).get (by rfl)
private def writeRoot (T : Decode.Tables) : Expr writeCtx.env writeCtx.tys (.int Source.IntTy.u256) :=
  (writeInferred T).2.val.annotate (fun _ => true)
private def writeLocal (T : Decode.Tables) :
    ChildLink (writeRoot T) (Expr.mk (.local (.there .here)) (fun _ => true)) where
  path := [1, 0]
  occurrence := rfl
/-- Actual registered inference inserts the widening conversion before the generated local RHS. -/
example (T : Decode.Tables) :
    (writeRoot T).term =
      .assign (.local .here) (.conv (.local (.there .here)) (.inl rfl)) := rfl
/-- The selected registry spelling generated this child; the empty raw argument list has no slot zero. -/
example (T : Decode.Tables) :
    (writeInferred T).2.val.provenance.at [0] = none ∧
      (writeRoot T).at [1, 0] =
        some ⟨.int Source.IntTy.u8, Expr.mk (.local (.there .here)) (fun _ => true)⟩ := by
  constructor
  · rw [(writeInferred T).2.property.2]
    rfl
  · exact (writeLocal T).occurrence
/-- The actual generated child supplies the local-read equation, preserving the full assignment action. -/
example (T : Decode.Tables) (fresh : Mode) (G : Source.Glob writeCtx.env) (F : Source.Fr)
    (n : Nat) (p : Source.FailureExecution.RuntimePlan) (known : Bool) :
    (writeRoot T).eval G F n p known =
      (Expr.mk (writeRoot T).term ((writeRoot T).mode.replace [1, 0] fresh)).eval G F n p known :=
  (writeLocal T).eval_replace_local fresh G F n p known
/-- Reannotating the actual local RHS retains conversion, destination write, source local and all state. -/
example (T : Decode.Tables) (fresh : Mode) (G : Source.Glob writeCtx.env) (F : Source.Fr)
    (state : Source.St writeCtx.env) :
    ((Expr.mk (writeRoot T).term ((writeRoot T).mode.replace [1, 0] fresh)).eval G F 4).run
      (.cons (Source.intWrap Source.IntTy.u256 99) (.cons (Source.intWrap Source.IntTy.u8 7) .nil), state) =
      (.ok (.val (Source.intWrap Source.IntTy.u256 7)),
        (.cons (Source.intWrap Source.IntTy.u256 7) (.cons (Source.intWrap Source.IntTy.u8 7) .nil), state)) := by
  have same := (writeLocal T).eval_replace_local fresh G F 4 none true
  dsimp only [writeLocal] at same
  rw [← same]
  rfl
/-- Zero fuel still times out without changing either local or the machine state. -/
example (T : Decode.Tables) (fresh : Mode) (G : Source.Glob writeCtx.env) (F : Source.Fr)
    (state : Source.St writeCtx.env) :
    ((Expr.mk (writeRoot T).term ((writeRoot T).mode.replace [1, 0] fresh)).eval G F 0).run
      (.cons (Source.intWrap Source.IntTy.u256 99) (.cons (Source.intWrap Source.IntTy.u8 7) .nil), state) =
      (.error .timeout,
        (.cons (Source.intWrap Source.IntTy.u256 99) (.cons (Source.intWrap Source.IntTy.u8 7) .nil), state)) := rfl
private def readEntry : CallSpelling := ⟨"#readLocal", fun _ => some (.ident "src")⟩
private def extendedCtx : Source.Ctx :=
  { writeCtx with locals := ("fresh", .bool) :: writeCtx.locals }
private def readOriginal (T : Decode.Tables) :=
  (Registered.inferSyntax T [readEntry] writeCtx "#readLocal" [] 1 true).get (by rfl)
private def readExtended (T : Decode.Tables) :=
  (Registered.inferSyntax T [readEntry] extendedCtx "#readLocal" [] 1 true).get (by rfl)
/-- Actual name inference shifts the generated local past a new, differently named binding. -/
example (T : Decode.Tables) :
    (readOriginal T).2.val.typed.toR = .local (.there .here) ∧
    (readExtended T).2.val.typed.toR = .local (.there (.there .here)) := ⟨rfl, rfl⟩
/-- The two actual chosen terms transport all results and states at every horizon. -/
example (T : Decode.Tables) (m : Mode) (G : Source.Glob writeCtx.env) (F : Source.Fr)
    (n : Nat) (p : Source.FailureExecution.RuntimePlan) (known : Bool)
    (extra : Source.Val writeCtx.env.layout .bool)
    (locals : Source.Locals writeCtx.env.layout writeCtx.tys) (state : Source.St writeCtx.env) :
    (((readExtended T).2.val.annotate m).eval G F n p known).run (.cons extra locals, state) =
      let result := (((readOriginal T).2.val.annotate m).eval G F n p known).run (locals, state)
      (result.1, (.cons extra result.2.1, result.2.2)) :=
  Expr.eval_local_cons (.there .here) m G F n p known extra locals state
/-- The generic constructor derives both actual registered results, even with ignored raw data. -/
example (T : Decode.Tables) (n : Nat) (m : Mode) :
    (Registered.inferSyntax T [readEntry] writeCtx "#readLocal" [raw] (n + 1) true).map
        (fun ⟨ty, r⟩ => ⟨ty, r.val.annotate m⟩) =
      some (⟨.int Source.IntTy.u8, ⟨.local (.there .here), m⟩⟩ :
        Σ ty, Expr writeCtx.env writeCtx.tys ty) ∧
    (Registered.inferSyntax T [readEntry] (writeCtx.push "fresh" .bool)
        "#readLocal" [raw] (n + 1) true).map (fun ⟨ty, r⟩ => ⟨ty, r.val.annotate m⟩) =
      some (⟨.int Source.IntTy.u8, ⟨.local (.there (.there .here)), m⟩⟩ :
        Σ ty, Expr writeCtx.env (.bool :: writeCtx.tys) ty) :=
  Registered.infer_local_push (x := "src") (i := 1) rfl rfl rfl rfl (by decide) true m
private def shadowRead (T : Decode.Tables) :=
  (Registered.inferSyntax T [readEntry] (writeCtx.push "src" .bool)
    "#readLocal" [raw] 1 true).get (by rfl)
/-- A same-name extension really shadows the old uint8: actual inference selects the new Boolean. -/
example (T : Decode.Tables) :
    (shadowRead T).1 = .bool ∧ (shadowRead T).2.val.typed.toR = .local .here := ⟨rfl, rfl⟩
/-- Shadowing changes the executed local; it is not covered by the nonshadowing transport premise. -/
example (T : Decode.Tables) (G : Source.Glob writeCtx.env) (F : Source.Fr)
    (state : Source.St writeCtx.env) :
    (((shadowRead T).2.val.annotate (fun _ => true)).eval G F 1).run
      (.cons (.bool true) (.cons (Source.intWrap Source.IntTy.u256 99)
        (.cons (Source.intWrap Source.IntTy.u8 7) .nil)), state) =
      (.ok (.val (.bool true)), (.cons (.bool true)
        (.cons (Source.intWrap Source.IntTy.u256 99)
          (.cons (Source.intWrap Source.IntTy.u8 7) .nil)), state)) := rfl
private def twiceCtx : Source.Ctx := (writeCtx.push "fresh" .bool).push "count" (.int Source.IntTy.u256)
private def twiceRead (T : Decode.Tables) :=
  (Registered.inferSyntax T [readEntry] twiceCtx "#readLocal" [raw] 1 true).get (by rfl)
/-- Actual name inference crosses both new bindings in their source-context order. -/
example (T : Decode.Tables) :
    (twiceRead T).2.val.typed.toR = .local (.there (.there (.there .here))) := rfl
/-- The actual registered read transports arbitrary old locals beneath the heterogeneous prefix. -/
example (T : Decode.Tables) (m : Mode) (G : Source.Glob writeCtx.env) (F : Source.Fr)
    (n : Nat) (p : Source.FailureExecution.RuntimePlan) (known : Bool)
    (counter : Source.Val writeCtx.env.layout (.int Source.IntTy.u256))
    (flag : Source.Val writeCtx.env.layout .bool)
    (locals : Source.Locals writeCtx.env.layout writeCtx.tys) (state : Source.St writeCtx.env) :
    (((twiceRead T).2.val.annotate m).eval G F n p known).run (.cons counter (.cons flag locals), state) =
      let result := (((readOriginal T).2.val.annotate m).eval G F n p known).run (locals, state)
      (result.1, (.cons counter (.cons flag result.2.1), result.2.2)) :=
  Expr.eval_local_prefix (.there .here) m G F n p known (.cons counter (.cons flag .nil)) locals state
/-- A one-tick read still selects the old uint8, not either added value, and preserves every slot. -/
example (T : Decode.Tables) (m : Mode) (G : Source.Glob writeCtx.env) (F : Source.Fr)
    (state : Source.St writeCtx.env) :
    (((twiceRead T).2.val.annotate m).eval G F 1).run
      (.cons (Source.intWrap Source.IntTy.u256 13) (.cons (.bool true)
        (.cons (Source.intWrap Source.IntTy.u256 99) (.cons (Source.intWrap Source.IntTy.u8 7) .nil))), state) =
      (.ok (.val (Source.intWrap Source.IntTy.u8 7)),
        (.cons (Source.intWrap Source.IntTy.u256 13) (.cons (.bool true)
          (.cons (Source.intWrap Source.IntTy.u256 99) (.cons (Source.intWrap Source.IntTy.u8 7) .nil))), state)) := rfl
private def repeatedPrefix : List (String × Source.STy) :=
  [("fresh", .int Source.IntTy.u256), ("fresh", .bool)]
private def repeatedCtx : Source.Ctx := {writeCtx with locals := repeatedPrefix ++ writeCtx.locals}
/-- Prefix names may repeat: only shadowing the queried name would prevent this transport. -/
example (T : Decode.Tables) (n : Nat) (m : Mode) :
    ∃ idx : Source.Idx repeatedCtx.tys (.int Source.IntTy.u8),
      (Registered.inferSyntax T [readEntry] repeatedCtx "#readLocal" [raw] (n + 1) true).map
          (fun ⟨ty, r⟩ => ⟨ty, r.val.annotate m⟩) =
        some (⟨.int Source.IntTy.u8, ⟨.local idx, m⟩⟩ : Σ ty, Expr repeatedCtx.env repeatedCtx.tys ty) ∧
      idx = .there (.there (.there .here)) := by
  obtain ⟨idx, inferred, aligned⟩ := Registered.infer_local_prefix
    (T := T) (Γ := writeCtx) (R := [readEntry]) (f := "#readLocal") (raw := [raw])
    (x := "src") (i := 1) (n := n) repeatedPrefix rfl rfl rfl rfl
    (by intro binding member; simp [repeatedPrefix] at member; rcases member with rfl | rfl <;> decide) true m
  exact ⟨idx, inferred, eq_of_heq aligned⟩
/-- The empty prefix constructs the original chosen local without any index shift. -/
example (T : Decode.Tables) (n : Nat) (m : Mode) :
    ∃ idx : Source.Idx writeCtx.tys (.int Source.IntTy.u8),
      (Registered.inferSyntax T [readEntry] writeCtx "#readLocal" [raw] (n + 1) true).map
          (fun ⟨ty, r⟩ => ⟨ty, r.val.annotate m⟩) =
        some (⟨.int Source.IntTy.u8, ⟨.local idx, m⟩⟩ : Σ ty, Expr writeCtx.env writeCtx.tys ty) ∧
      idx = .there .here := by
  obtain ⟨idx, inferred, aligned⟩ := Registered.infer_local_prefix
    (T := T) (Γ := writeCtx) (R := [readEntry]) (f := "#readLocal") (raw := [raw])
    (x := "src") (i := 1) (n := n) [] rfl rfl rfl rfl (by simp) true m
  exact ⟨idx, inferred, eq_of_heq aligned⟩
private def repeatedValues {E : Source.Env} : Source.Locals E.layout (repeatedPrefix.map Prod.snd) :=
  .cons (Source.intWrap Source.IntTy.u256 13) (.cons (.bool true) .nil)
/-- The actual named-context cast preserves the heterogeneous prefix's order and every old local. -/
example (locals : Source.Locals writeCtx.env.layout writeCtx.tys) :
    namedPrefixLocals writeCtx repeatedPrefix repeatedValues locals =
      .cons (Source.intWrap Source.IntTy.u256 13) (.cons (.bool true) locals) := rfl
/-- Consume the joined constructor's chosen inference and runtime relation for repeated prefix names. -/
example (T : Decode.Tables) (m : Mode) (G : Source.Glob writeCtx.env) (F : Source.Fr)
    (state : Source.St writeCtx.env) :
    ∃ after : Expr writeCtx.env repeatedCtx.tys (.int Source.IntTy.u8),
      (Registered.inferSyntax T [readEntry] repeatedCtx "#readLocal" [raw] 1 true).map
          (fun ⟨ty, r⟩ => ⟨ty, r.val.annotate m⟩) =
        some (⟨.int Source.IntTy.u8, after⟩ : Σ ty, Expr writeCtx.env repeatedCtx.tys ty) ∧
      (after.eval G F 1).run (namedPrefixLocals writeCtx repeatedPrefix repeatedValues
          (.cons (Source.intWrap Source.IntTy.u256 99) (.cons (Source.intWrap Source.IntTy.u8 7) .nil)), state) =
        (.ok (.val (Source.intWrap Source.IntTy.u8 7)),
          (namedPrefixLocals writeCtx repeatedPrefix repeatedValues
            (.cons (Source.intWrap Source.IntTy.u256 99) (.cons (Source.intWrap Source.IntTy.u8 7) .nil)), state)) := by
  obtain ⟨before, after, hb, ha, transport⟩ := Registered.infer_local_prefix_eval
    (T := T) (Γ := writeCtx) (R := [readEntry]) (f := "#readLocal") (raw := [raw])
    (x := "src") (i := 1) (n := 0) repeatedPrefix rfl rfl rfl rfl
    (by intro binding member; simp [repeatedPrefix] at member; rcases member with rfl | rfl <;> decide) true m
  refine ⟨after, ha, ?_⟩
  have chosen : (some (⟨.int Source.IntTy.u8, Expr.mk (.local (.there .here)) m⟩ :
      Σ ty, Expr writeCtx.env writeCtx.tys ty)) = some ⟨.int Source.IntTy.u8, before⟩ := hb
  have term : before = Expr.mk (.local (.there .here)) m :=
    (eq_of_heq (Sigma.mk.inj (Option.some.inj chosen)).2).symm
  rw [transport, term]
  rfl
/-- An empty named prefix is the actual identity on stores, including reference-valued locals. -/
example (Γ : Source.Ctx) (locals : Source.Locals Γ.env.layout Γ.tys) :
    namedPrefixLocals Γ [] .nil locals = locals := rfl
private def shadowPrefix : List (String × Source.STy) :=
  [("fresh", .int Source.IntTy.u256), ("src", .bool), ("src", .int Source.IntTy.u256)]
private def shadowPrefixCtx : Source.Ctx := {writeCtx with locals := shadowPrefix ++ writeCtx.locals}
/-- The generic first-match construction skips fresh bindings and ignores later same-name types. -/
example (T : Decode.Tables) (n : Nat) (m : Mode) :
    ∃ idx : Source.Idx shadowPrefixCtx.tys .bool,
      (Registered.inferSyntax T [readEntry] shadowPrefixCtx "#readLocal" [raw] (n + 1) true).map
          (fun ⟨ty, r⟩ => ⟨ty, r.val.annotate m⟩) =
        some (⟨.bool, ⟨.local idx, m⟩⟩ : Σ ty, Expr writeCtx.env shadowPrefixCtx.tys ty) ∧
      idx = .there .here := by
  obtain ⟨idx, inferred, aligned⟩ := Registered.infer_local_shadow_prefix
    (T := T) (Γ := writeCtx) (R := [readEntry]) (f := "#readLocal") (raw := [raw])
    (x := "src") (τ := .bool) (n := n) [("fresh", .int Source.IntTy.u256)]
    [("src", .int Source.IntTy.u256)] rfl rfl
    (by intro binding member; simp only [List.mem_singleton] at member; subst binding; decide) true m
  exact ⟨idx, inferred, eq_of_heq aligned⟩
private def shadowPrefixRead (T : Decode.Tables) :=
  (Registered.inferSyntax T [readEntry] shadowPrefixCtx "#readLocal" [raw] 1 true).get (by rfl)
/-- The actual registered computation reads the first added src and preserves both shadowed values. -/
example (T : Decode.Tables) (m : Mode) (G : Source.Glob writeCtx.env) (F : Source.Fr)
    (locals : Source.Locals writeCtx.env.layout writeCtx.tys) (state : Source.St writeCtx.env) :
    (((shadowPrefixRead T).2.val.annotate m).eval G F 1).run
      (.cons (Source.intWrap Source.IntTy.u256 13) (.cons (.bool true)
        (.cons (Source.intWrap Source.IntTy.u256 42) locals)), state) =
      (.ok (.val (.bool true)), (.cons (Source.intWrap Source.IntTy.u256 13)
        (.cons (.bool true) (.cons (Source.intWrap Source.IntTy.u256 42) locals)), state)) := rfl
private def shadowCalldataCtx : Source.Ctx :=
  {writeCtx with locals := [("fresh", .int Source.IntTy.u256), ("src", calldataBools), ("src", .bool)] ++ writeCtx.locals}
/-- The selected new calldata local retains refusal and timeout, not the old scalar's successful read. -/
example (T : Decode.Tables) (n : Nat) (m : Mode) (G : Source.Glob writeCtx.env) (F : Source.Fr)
    (value : Source.Val writeCtx.env.layout calldataBools)
    (locals : Source.Locals writeCtx.env.layout writeCtx.tys) (state : Source.St writeCtx.env) :
    ∃ after : Expr writeCtx.env shadowCalldataCtx.tys calldataBools,
      (Registered.inferSyntax T [readEntry] shadowCalldataCtx "#readLocal" [raw] (n + 1) true).map
          (fun ⟨ty, r⟩ => ⟨ty, r.val.annotate m⟩) =
        some (⟨calldataBools, after⟩ : Σ ty, Expr writeCtx.env shadowCalldataCtx.tys ty) ∧
      (after.eval G F 1 none false).run
          (.cons (Source.intWrap Source.IntTy.u256 13) (.cons value (.cons (.bool true) locals)), state) =
        (.error (.stuck "unsupported calldata observation"),
          (.cons (Source.intWrap Source.IntTy.u256 13) (.cons value (.cons (.bool true) locals)), state)) ∧
      (after.eval G F 0 none true).run
          (.cons (Source.intWrap Source.IntTy.u256 13) (.cons value (.cons (.bool true) locals)), state) =
        (.error .timeout,
          (.cons (Source.intWrap Source.IntTy.u256 13) (.cons value (.cons (.bool true) locals)), state)) := by
  obtain ⟨after, inferred, transport⟩ := Registered.infer_local_shadow_prefix_eval
    (T := T) (Γ := writeCtx) (R := [readEntry]) (f := "#readLocal") (raw := [raw])
    (x := "src") (τ := calldataBools) (n := n) [("fresh", .int Source.IntTy.u256)] [("src", .bool)]
    rfl rfl (by intro binding member; simp only [List.mem_singleton] at member; subst binding; decide) true m
  refine ⟨after, inferred, ?_, ?_⟩
  · exact transport G F 1 none false (.cons (Source.intWrap Source.IntTy.u256 13) .nil)
      value (.cons (.bool true) locals) state
  · exact transport G F 0 none true (.cons (Source.intWrap Source.IntTy.u256 13) .nil)
      value (.cons (.bool true) locals) state
private def calldataReadCtx : Source.Ctx :=
  { writeCtx with locals := [("src", calldataBools)] }
/-- The joined constructor supplies actual inferred terms even when their runtime observation refuses. -/
example (T : Decode.Tables) (m : Mode) (G : Source.Glob calldataReadCtx.env) (F : Source.Fr)
    (extra : Source.Val calldataReadCtx.env.layout .bool)
    (value : Source.Val calldataReadCtx.env.layout calldataBools) (state : Source.St calldataReadCtx.env) :
    ∃ before : Expr calldataReadCtx.env calldataReadCtx.tys calldataBools,
    ∃ after : Expr calldataReadCtx.env (.bool :: calldataReadCtx.tys) calldataBools,
      (Registered.inferSyntax T [readEntry] calldataReadCtx "#readLocal" [raw] 1 true).map
          (fun ⟨ty, r⟩ => ⟨ty, r.val.annotate m⟩) =
        some (⟨calldataBools, before⟩ : Σ ty, Expr calldataReadCtx.env calldataReadCtx.tys ty) ∧
      (Registered.inferSyntax T [readEntry] (calldataReadCtx.push "fresh" .bool)
          "#readLocal" [raw] 1 true).map (fun ⟨ty, r⟩ => ⟨ty, r.val.annotate m⟩) =
        some (⟨calldataBools, after⟩ : Σ ty, Expr calldataReadCtx.env (.bool :: calldataReadCtx.tys) ty) ∧
      (after.eval G F 1 none false).run (.cons extra (.cons value .nil), state) =
        (.error (.stuck "unsupported calldata observation"), (.cons extra (.cons value .nil), state)) := by
  obtain ⟨before, after, hb, ha, transport⟩ := Registered.infer_local_push_eval
    (T := T) (Γ := calldataReadCtx) (R := [readEntry]) (f := "#readLocal") (raw := [raw])
    (x := "src") (fresh := "fresh") (σ := .bool) (i := 0) (n := 0)
    rfl rfl rfl rfl (by decide) true m
  refine ⟨before, after, hb, ha, ?_⟩
  have chosen : (some (⟨calldataBools, Expr.mk (.local .here) m⟩ :
      Σ ty, Expr calldataReadCtx.env calldataReadCtx.tys ty)) = some ⟨calldataBools, before⟩ := hb
  have term : before = Expr.mk (.local .here) m :=
    (eq_of_heq (Sigma.mk.inj (Option.some.inj chosen)).2).symm
  rw [transport G F 1 none false extra (.cons value .nil) state, term]
  rfl
/-- The constructor's positive inference horizon does not change actual zero-fuel refusal. -/
example (T : Decode.Tables) :
    Registered.inferSyntax T [readEntry] calldataReadCtx "#readLocal" [raw] 0 true = none := rfl
/-- Extension does not suppress the real unknown-calldata guard or alter the added local. -/
example {E : Source.Env} (m : Mode) (G : Source.Glob E) (F : Source.Fr)
    (extra : Source.Val E.layout .bool) (value : Source.Val E.layout calldataBools)
    (state : Source.St E) :
    ((Expr.mk (.local (.there .here)) m).eval G F 1 none false).run
      (.cons extra (.cons value .nil), state) =
      (.error (.stuck "unsupported calldata observation"), (.cons extra (.cons value .nil), state)) := by
  rw [Expr.eval_local_cons]
  rfl
private def convertedOriginal (m : Mode) : Expr writeCtx.env writeCtx.tys (.int Source.IntTy.u256) :=
  ⟨.conv (.local (.there .here)) (.inl rfl), m⟩
private def convertedExtended (m : Mode) : Expr extendedCtx.env extendedCtx.tys (.int Source.IntTy.u256) :=
  ⟨.conv (.local (.there (.there .here))) (.inl rfl), m⟩
private def writeExtended (T : Decode.Tables) :=
  (Registered.inferSyntax T [writeEntry] extendedCtx "#copyLocal" [] 4 true).get (by rfl)
/-- Both actual registered assignments contain the transported widening node at RHS slot one. -/
example (T : Decode.Tables) :
    (writeRoot T).at [1] = some ⟨.int Source.IntTy.u256, convertedOriginal (fun _ => true)⟩ ∧
    ((writeExtended T).2.val.annotate (fun _ => true)).at [1] =
      some ⟨.int Source.IntTy.u256, convertedExtended (fun _ => true)⟩ := ⟨rfl, rfl⟩
/-- The selected conversion operands differ by their actual local-context embedding. -/
example (m : Mode) (G : Source.Glob writeCtx.env) (F : Source.Fr)
    (n : Nat) (p : Source.FailureExecution.RuntimePlan) (known : Bool)
    (extra : Source.Val writeCtx.env.layout .bool)
    (locals : Source.Locals writeCtx.env.layout writeCtx.tys) (state : Source.St writeCtx.env) :
    ((convertedExtended m).eval G F n p known).run (.cons extra locals, state) =
      let result := ((convertedOriginal m).eval G F n p known).run (locals, state)
      (result.1, (.cons extra result.2.1, result.2.2)) :=
  Expr.eval_convert_int_local_cons .u8 .u256 (.there .here) rfl m G F n p known extra locals state
/-- Widening returns an actual uint256 while retaining both old locals and the fresh Boolean. -/
example (m : Mode) (G : Source.Glob writeCtx.env) (F : Source.Fr)
    (extra : Source.Val writeCtx.env.layout .bool) (state : Source.St writeCtx.env) :
    ((convertedExtended m).eval G F 2).run
      (.cons extra (.cons (Source.intWrap Source.IntTy.u256 99)
        (.cons (Source.intWrap Source.IntTy.u8 255) .nil)), state) =
      (.ok (.val (Source.intWrap Source.IntTy.u256 255)),
        (.cons extra (.cons (Source.intWrap Source.IntTy.u256 99)
          (.cons (Source.intWrap Source.IntTy.u8 255) .nil)), state)) := rfl
/-- The inserted conversion really consumes a tick: one fuel still times out its local child. -/
example (m : Mode) (G : Source.Glob writeCtx.env) (F : Source.Fr)
    (extra : Source.Val writeCtx.env.layout .bool)
    (locals : Source.Locals writeCtx.env.layout writeCtx.tys) (state : Source.St writeCtx.env) :
    ((convertedExtended m).eval G F 1).run (.cons extra locals, state) =
      (.error .timeout, (.cons extra locals, state)) := rfl
private def extendedWriteRoot (T : Decode.Tables) (m : Mode) :
    Expr extendedCtx.env extendedCtx.tys (.int Source.IntTy.u256) :=
  (writeExtended T).2.val.annotate m
/-- Actual inference shifts the destination as well as the genuinely converted source. -/
example (T : Decode.Tables) (m : Mode) :
    (extendedWriteRoot T m).term = .assign (.local (.there .here))
      (.conv (.local (.there (.there .here))) (.inl rfl)) := rfl
/-- The two actual registered assignments agree across extension at every horizon.
This concrete chosen program transports its write, not just its converted child value. -/
example (T : Decode.Tables) (m : Mode) (G : Source.Glob writeCtx.env) (F : Source.Fr)
    (n : Nat) (p : Source.FailureExecution.RuntimePlan) (known : Bool)
    (extra : Source.Val writeCtx.env.layout .bool) (state : Source.St writeCtx.env) :
    ((extendedWriteRoot T m).eval G F n p known).run
      (.cons extra (.cons (Source.intWrap Source.IntTy.u256 99)
        (.cons (Source.intWrap Source.IntTy.u8 7) .nil)), state) =
      let result := (((writeInferred T).2.val.annotate m).eval G F n p known).run
        (.cons (Source.intWrap Source.IntTy.u256 99)
          (.cons (Source.intWrap Source.IntTy.u8 7) .nil), state)
      (result.1, (.cons extra result.2.1, result.2.2)) := by
  rcases n with _ | (_ | (_ | n)) <;> cases known <;> rfl
/-- The conversion requires a third tick before this assignment can write and return uint256. -/
example (T : Decode.Tables) (m : Mode) (G : Source.Glob writeCtx.env) (F : Source.Fr)
    (extra : Source.Val writeCtx.env.layout .bool) (state : Source.St writeCtx.env) :
    ((extendedWriteRoot T m).eval G F 3).run
      (.cons extra (.cons (Source.intWrap Source.IntTy.u256 99)
        (.cons (Source.intWrap Source.IntTy.u8 7) .nil)), state) =
      (.ok (.val (Source.intWrap Source.IntTy.u256 7)),
        (.cons extra (.cons (Source.intWrap Source.IntTy.u256 7)
          (.cons (Source.intWrap Source.IntTy.u8 7) .nil)), state)) := rfl
/-- Two ticks still fail in the converted RHS, preserving the old destination and fresh local. -/
example (T : Decode.Tables) (m : Mode) (G : Source.Glob writeCtx.env) (F : Source.Fr)
    (extra : Source.Val writeCtx.env.layout .bool) (state : Source.St writeCtx.env) :
    ((extendedWriteRoot T m).eval G F 2).run
      (.cons extra (.cons (Source.intWrap Source.IntTy.u256 99)
        (.cons (Source.intWrap Source.IntTy.u8 7) .nil)), state) =
      (.error .timeout, (.cons extra (.cons (Source.intWrap Source.IntTy.u256 99)
        (.cons (Source.intWrap Source.IntTy.u8 7) .nil)), state)) := rfl
/-- The shifted assignment updates the old destination, not the newly added local. -/
example {E : Source.Env} (m : Mode) (G : Source.Glob E) (F : Source.Fr)
    (extra : Source.Val E.layout .bool) (state : Source.St E) :
    ((Expr.mk (.assign (.local (.there .here)) (.local (.there (.there .here)))) m).eval G F 2).run
      (.cons extra (.cons (Source.intWrap Source.IntTy.u8 99)
        (.cons (Source.intWrap Source.IntTy.u8 7) .nil)), state) =
      (.ok (.val (Source.intWrap Source.IntTy.u8 7)),
        (.cons extra (.cons (Source.intWrap Source.IntTy.u8 7)
          (.cons (Source.intWrap Source.IntTy.u8 7) .nil)), state)) := by
  rw [Expr.eval_assign_locals_cons]
  rfl
/-- Insufficient child fuel preserves the entire store before either read or write. -/
example {E : Source.Env} {Γ σ τ} (dst src : Source.Idx Γ τ) (m : Mode)
    (G : Source.Glob E) (F : Source.Fr) (extra : Source.Val E.layout σ)
    (locals : Source.Locals E.layout Γ) (state : Source.St E) :
    ((Expr.mk (.assign (.local (.there dst)) (.local (.there src))) m).eval G F 1).run
      (.cons extra locals, state) = (.error .timeout, (.cons extra locals, state)) := by
  rw [Expr.eval_assign_locals_cons]
  rfl
/-- Reference-valued locals retain the outer calldata refusal before a destination update. -/
example {E : Source.Env} (m : Mode) (G : Source.Glob E) (F : Source.Fr)
    (extra : Source.Val E.layout .bool) (a b : Source.Val E.layout calldataBools)
    (state : Source.St E) :
    ((Expr.mk (.assign (.local (.there .here)) (.local (.there (.there .here)))) m).eval
      G F 2 none false).run (.cons extra (.cons a (.cons b .nil)), state) =
      (.error (.stuck "unsupported calldata observation"),
        (.cons extra (.cons a (.cons b .nil)), state)) := by
  rw [Expr.eval_assign_locals_cons]
  rfl
/-- The selected wrapping subtree already supports its checked subtraction placement. -/
private def relative_placement (T : Decode.Tables) (Γ : Source.Ctx) :
    Placement (Tree.fromRaw true raw) (annotated T Γ true)
      (Expr.mk subtraction ((mode true).at [1, 0])) where
  path := [1, 0]
  occurrence := resolved_subtraction_origin T Γ true
  rawPath := [1]
  original := rawSubtraction
  tree := Tree.fromRaw true rawSubtraction
  origin := Tree.fromRaw_at_child true (i := 1) rfl []
  checked := (Tree.checked_fromRaw true rawSubtraction).symm
/-- The actual registered raw prefix adds no corresponding resolved node. -/
private def rebased_placement (T : Decode.Tables) (Γ : Source.Ctx) :=
  (relative_placement T Γ).rebaseRaw [0] (placed T Γ true).origin
example (T : Decode.Tables) (Γ : Source.Ctx) :
    (rebased_placement T Γ).path = [1, 0] ∧
      (rebased_placement T Γ).rawPath = [0, 1] :=
  Placement.rebaseRaw_paths _ [0] (placed T Γ true).origin
/-- Rebasing recovers the complete original placement, not merely its root checked bit. -/
example (T : Decode.Tables) (Γ : Source.Ctx) :
    rebased_placement T Γ = checked_placement T Γ := rfl
/-- The selected call is the actual registered input already inferred above. -/
private def selected_placement (T : Decode.Tables) (Γ : Source.Ctx) :
    Placement (Tree.fromRaw true (.call "#nested" ((namedSelections ["x"] [raw] ["x"]).map Prod.snd)))
      (annotated T Γ true) (Expr.mk subtraction ((mode true).at [1, 0])) where
  path := [1, 0]
  occurrence := resolved_subtraction_origin T Γ true
  rawPath := [0, 1]
  original := rawSubtraction
  tree := Tree.fromRaw true rawSubtraction
  origin := by
    change (Tree.fromRaw true (.call "#nested" [raw])).at [0, 1] = _
    rw [← (inferred T Γ).2.property.2]
    exact raw_subtraction_origin T Γ
  checked := (Tree.checked_fromRaw true rawSubtraction).symm
/-- The actual first named origin transports the whole checked child placement. -/
private def named_original_placement (T : Decode.Tables) (Γ : Source.Ctx) :=
  (selected_placement T Γ).namedOriginal (j := 0) (i := 0) (key := "x") (suffix := [1]) rfl rfl rfl
example (T : Decode.Tables) (Γ : Source.Ctx) :
    (named_original_placement T Γ).path = [1, 0] ∧
      (named_original_placement T Γ).rawPath = [0, 1] := ⟨rfl, rfl⟩
/-- The unchanged callback's actual name/effect guards admit this pre-recursion selection. -/
example : namedStep [("#nested", { params := [("x", .prim .uint)], body := [] })]
    (.named "#nested" ["x"] [raw]) = .ok (.call "#nested" [raw]) := rfl
example (T : Decode.Tables) (Γ : Source.Ctx) :
    match (selected_placement T Γ).namedSource (j := 0) (key := "x") (suffix := [1]) rfl rfl with
    | .inl link => link.rawPath = [0, 1]
    | .inr _ => False := rfl
/-- Repeated supplied names share the first zipped value; missing later values add no origin. -/
private def duplicatedOriginal (T : Decode.Tables) (Γ : Source.Ctx) :
    Placement (Tree.fromRaw true (.named "#nested" ["x", "x"] [raw]))
      (annotated T Γ true) (Expr.mk subtraction ((mode true).at [1, 0])) where
  toChildLink := (named_original_placement T Γ).toChildLink
  rawPath := [0, 1]
  original := rawSubtraction
  tree := Tree.fromRaw true rawSubtraction
  origin := by
    rw [Tree.fromRaw_at_child true (i := 0) rfl [1]]
    exact Tree.fromRaw_at_child true (i := 1) rfl []
  checked := (Tree.checked_fromRaw true rawSubtraction).symm
/-- One established original child can inhabit two distinct declaration selections. -/
private def duplicatedPlacement (T : Decode.Tables) (Γ : Source.Ctx) (j : Fin 2) :=
  (duplicatedOriginal T Γ).namedSelected (ps := ["x", "x"]) (j := j.val)
    (i := 0) (key := "x") (suffix := [1]) (by cases j using Fin.cases <;> simp_all) rfl rfl
example (T : Decode.Tables) (Γ : Source.Ctx) :
    (duplicatedPlacement T Γ 0).rawPath = [0, 1] ∧
      (duplicatedPlacement T Γ 1).rawPath = [1, 1] ∧
      (duplicatedPlacement T Γ 0).path = (duplicatedPlacement T Γ 1).path ∧
      (duplicatedPlacement T Γ 0).tree = (duplicatedPlacement T Γ 1).tree :=
  ⟨rfl, rfl, rfl, rfl⟩
/-- The selected duplicate retains the actual converted typed child and its entire mode. -/
example (T : Decode.Tables) (Γ : Source.Ctx) (j : Fin 2) :
    (annotated T Γ true).at (duplicatedPlacement T Γ j).path =
      some ⟨.int Source.IntTy.u8, Expr.mk subtraction ((mode true).at [1, 0])⟩ :=
  (duplicatedPlacement T Γ j).occurrence
/-- The real callback admits repeated declaration selections without fabricating a new origin. -/
example : namedStep [("#nested", { params := [("x", .prim .uint), ("x", .prim .uint)], body := [] })]
    (.named "#nested" ["x", "x"] [raw]) = .ok (.call "#nested" [raw, raw]) := rfl
/-- The selected synthetic zero has its own literal tree, with no original named occurrence. -/
private def defaultExpr {E : Source.Env} {Δ : Source.RCtx} (ambient : Bool) :
    Expr E Δ (.rational (Source.Q.ofInt 0)) := ⟨.const (Source.Q.ofInt 0), fun _ => ambient⟩
private def synthetic_placement {E : Source.Env} {Δ : Source.RCtx} (ambient : Bool) :
    Placement (Tree.fromRaw ambient (.num 0))
      (defaultExpr (E := E) (Δ := Δ) ambient) (defaultExpr ambient) where
  path := []
  occurrence := rfl
  rawPath := []
  original := .num 0
  tree := Tree.fromRaw ambient (.num 0)
  origin := rfl
  checked := (Tree.checked_fromRaw ambient (.num 0)).symm
private def default_placement {E : Source.Env} {Δ : Source.RCtx} (ambient : Bool) :
    Placement (Tree.fromRaw ambient (.call "f" ((namedSelections ["x"] [] ["x"]).map Prod.snd)))
      (defaultExpr (E := E) (Δ := Δ) ambient) (defaultExpr ambient) :=
  (synthetic_placement ambient).namedDefault (j := 0) (key := "x") rfl rfl
/-- The selected default retains its whole synthetic tree and actual typed root. -/
example {E : Source.Env} {Δ : Source.RCtx} (ambient : Bool) :
    (default_placement (E := E) (Δ := Δ) ambient).rawPath = [0] ∧
      (default_placement (E := E) (Δ := Δ) ambient).path = [] ∧
      (default_placement (E := E) (Δ := Δ) ambient).tree = Tree.fromRaw ambient (.num 0) :=
  ⟨rfl, rfl, rfl⟩
/-- The actual callback admits a named default when no original value is zipped. -/
example : namedStep [("f", { params := [("x", .prim .uint)], body := [] })]
    (.named "f" ["x"] []) = .ok (.call "f" [.num 0]) := rfl
/-- The default is not an occurrence in the empty original argument list. -/
example : (Tree.fromRaw true (.named "f" ["x"] [])).at [0] = none := rfl
example {E : Source.Env} {Δ : Source.RCtx} (ambient : Bool) :
    match (default_placement (E := E) (Δ := Δ) ambient).namedSource
      (j := 0) (key := "x") (suffix := []) rfl rfl with
    | .inl _ => False
    | .inr link => link.rawPath = [] ∧ link.original = .num 0 := ⟨rfl, rfl⟩
/-- Unchecking only the actual inferred parent keeps the nested checked subtraction. -/
private def rootUnchecked (T : Decode.Tables) (Γ : Source.Ctx) :=
  ((inferred T Γ).2.val.annotate (fun _ => true)).withRootMode false
example (T : Decode.Tables) (Γ : Source.Ctx) :
    (rootUnchecked T Γ).mode.child 1 = (fun _ => true) :=
  Expr.withRootMode_child _ false 1
example (T : Decode.Tables) (Γ : Source.Ctx) :
    (rootUnchecked T Γ).at [1, 0] =
      some ⟨.int Source.IntTy.u8, ⟨subtraction, fun _ => true⟩⟩ := by
  unfold rootUnchecked
  rw [Expr.withRootMode_at]
  change (Expr.mk (inferred T Γ).2.val.typed.toR (fun _ => true)).at [1, 0] = _
  rw [inferred_body]
  rfl
example (T : Decode.Tables) (Γ : Source.Ctx) (G : Source.Glob Γ.env) (F : Source.Fr) :
    (rootUnchecked T Γ).eval G F 8 = Source.EM.lift (Source.panic .arithmetic) := by
  change (Expr.mk (inferred T Γ).2.val.typed.toR
    (Mode.node false (fun _ _ => true))).eval G F 8 = _
  rw [inferred_body]
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩
  cases pipeline <;> rfl
/-- Parent-only mode replacement preserves this actual descendant's exact provenance. -/
private def recheckedPlacement (T : Decode.Tables) (Γ : Source.Ctx) (checked : Bool) :=
  (checked_placement T Γ).withRootMode checked (by change [1, 0] ≠ []; decide)
example (T : Decode.Tables) (Γ : Source.Ctx) (checked : Bool) :
    (recheckedPlacement T Γ checked).path = [1, 0] ∧
      (recheckedPlacement T Γ checked).rawPath = [0, 1] ∧
      (recheckedPlacement T Γ checked).tree = (checked_placement T Γ).tree := ⟨rfl, rfl, rfl⟩
example (T : Decode.Tables) (Γ : Source.Ctx) (checked : Bool) :
    ((annotated T Γ true).withRootMode checked).at [1, 0] =
      some ⟨.int Source.IntTy.u8, Expr.mk subtraction ((mode true).at [1, 0])⟩ :=
  (recheckedPlacement T Γ checked).occurrence
/-- Root links cannot meet the non-root precondition, even with valid root provenance. -/
example (T : Decode.Tables) (Γ : Source.Ctx) : ¬ (placed T Γ true).path ≠ [] := by
  simp only [placed, ne_eq, not_true_eq_false, not_false_eq_true]
/-- Arbitrary modes outside the reached subtree do not invalidate its local placement. -/
private def retainedSubtractionMode (outside : Mode) : Mode :=
  outside.replace [1, 0] ((mode true).at [1, 0])
private def retainedSubtractionPlacement (T : Decode.Tables) (Γ : Source.Ctx) (outside : Mode) :=
  (checked_placement T Γ).reannotate (retainedSubtractionMode outside)
    (Mode.replace_at outside [1, 0] ((mode true).at [1, 0]))
example (T : Decode.Tables) (Γ : Source.Ctx) (outside : Mode) :
    (retainedSubtractionPlacement T Γ outside).path = [1, 0] ∧
      (retainedSubtractionPlacement T Γ outside).rawPath = [0, 1] ∧
      (retainedSubtractionPlacement T Γ outside).tree = (checked_placement T Γ).tree := ⟨rfl, rfl, rfl⟩
example (T : Decode.Tables) (Γ : Source.Ctx) (outside : Mode) :
    (Expr.mk (annotated T Γ true).term (retainedSubtractionMode outside)).at [1, 0] =
      some ⟨.int Source.IntTy.u8, Expr.mk subtraction ((mode true).at [1, 0])⟩ :=
  (retainedSubtractionPlacement T Γ outside).occurrence
example (outside : Mode) : retainedSubtractionMode outside [0, 0] = outside [0, 0] :=
  congrFun (Mode.replace_child_ne outside 1 0 [0] ((mode true).at [1, 0]) (by decide)) [0]
/-- Installation through the generated conversion path leaves the parent flag unchanged. -/
example (outside : Mode) : retainedSubtractionMode outside [] = outside [] :=
  Mode.replace_root outside 1 [0] ((mode true).at [1, 0])
/-- Even absent suffix flags belong to the supplied complete child mode. -/
example (outside : Mode) (suffix : List Nat) :
    retainedSubtractionMode outside ([1, 0] ++ suffix) = (mode true).at [1, 0] suffix :=
  congrFun (Mode.replace_at outside [1, 0] ((mode true).at [1, 0])) suffix
private theorem installedChecked : retainedSubtractionMode (mode false) = mode true := by
  funext path
  match path with
  | [] => rfl
  | 0 :: rest => rfl
  | [1] => rfl
  | 1 :: 0 :: rest => rfl
  | 1 :: (j + 1) :: rest => rfl
  | (i + 2) :: rest => rfl
/-- Installing the checked child changes the actual unchecked result into its arithmetic panic. -/
example (T : Decode.Tables) (Γ : Source.Ctx) (G : Source.Glob Γ.env) (F : Source.Fr) :
    (Expr.mk (annotated T Γ false).term (retainedSubtractionMode (mode false))).eval G F 8 =
      Source.EM.lift (Source.panic .arithmetic) := by
  rw [installedChecked]
  exact checked_subtraction T Γ G F
/-- Two actual cast children below the subtraction's conversion prefix receive independent modes. -/
private def installedCastModes (outside left right : Mode) : Mode :=
  (outside.replace [1, 0, 0, 0] left).replace [1, 0, 1, 0] right
private theorem installedCastModes_left (outside left right : Mode) :
    (installedCastModes outside left right).at [1, 0, 0, 0] = left := by
  change ((outside.replace [1, 0, 0, 0] left).replace ([1, 0] ++ 1 :: [0]) right).at
    ([1, 0] ++ 0 :: [0]) = left
  rw [Mode.replace_at_diverge _ [1, 0] [0] [0] 1 0 right (by decide)]
  exact Mode.replace_at outside [1, 0, 0, 0] left
example (T : Decode.Tables) (Γ : Source.Ctx) (outside left right : Mode) :
    (Expr.mk (annotated T Γ true).term (installedCastModes outside left right)).at [1, 0, 0, 0] =
      some ⟨.int Source.IntTy.u8, Expr.mk (castByte false) left⟩ := by
  change (Expr.mk (inferred T Γ).2.val.typed.toR (installedCastModes outside left right)).at _ = _
  rw [inferred_body]
  change (some ⟨_, Expr.mk (castByte false) ((installedCastModes outside left right).at [1, 0, 0, 0])⟩ :
    Option (Σ σ, Expr Γ.env Γ.tys σ)) = _
  rw [installedCastModes_left]
example (T : Decode.Tables) (Γ : Source.Ctx) (outside left right : Mode) :
    (Expr.mk (annotated T Γ true).term (installedCastModes outside left right)).at [1, 0, 1, 0] =
      some ⟨.int Source.IntTy.u8, Expr.mk (castByte true) right⟩ := by
  change (Expr.mk (inferred T Γ).2.val.typed.toR (installedCastModes outside left right)).at _ = _
  rw [inferred_body]
  change (some ⟨_, Expr.mk (castByte true)
    (((outside.replace [1, 0, 0, 0] left).replace [1, 0, 1, 0] right).at [1, 0, 1, 0])⟩ :
    Option (Σ σ, Expr Γ.env Γ.tys σ)) = _
  rw [Mode.replace_at]
/-- The shared conversion prefix exposes the exact local replacement, including unused suffixes. -/
example (outside child : Mode) (path : List Nat) :
    (outside.replace ([1, 0] ++ path) child).at [1, 0] =
      (outside.at [1, 0]).replace path child :=
  Mode.replace_at_prefix outside [1, 0] path child
/-- A new complete annotation is installed at the real subtraction under its conversion. -/
private def replacedPlacement (T : Decode.Tables) (Γ : Source.Ctx) (descendants : Nat → Mode) :=
  (checked_placement T Γ).replaceMode (Mode.node true descendants)
    (by exact (Tree.checked_fromRaw true rawSubtraction).symm)
example (T : Decode.Tables) (Γ : Source.Ctx) (descendants : Nat → Mode) :
    (Expr.mk (annotated T Γ true).term ((mode true).replace [1, 0] (Mode.node true descendants))).at [1, 0] =
      some ⟨.int Source.IntTy.u8, Expr.mk subtraction (Mode.node true descendants)⟩ :=
  (replacedPlacement T Γ descendants).occurrence
example (T : Decode.Tables) (Γ : Source.Ctx) (descendants : Nat → Mode) :
    (replacedPlacement T Γ descendants).rawPath = [0, 1] ∧
      (replacedPlacement T Γ descendants).tree = (checked_placement T Γ).tree := ⟨rfl, rfl⟩
/-- The actual raw root guard rejects unchecked replacement for this ordinary subtraction. -/
example (T : Decode.Tables) (Γ : Source.Ctx) (descendants : Nat → Mode) :
    ¬ (Mode.node false descendants) [] = (checked_placement T Γ).tree.checked := by
  change ¬ false = (Tree.fromRaw true rawSubtraction).checked
  rw [Tree.checked_fromRaw]
  decide
/-- Local modes at a real assignment helper transport at its supplied frame and fuel. -/
example {E Δ τ} (lhs : Source.RLVal E Δ τ) (rhs : Source.RExpr E Δ τ) (m m' : Mode)
    (agree : (Term.expr (.assign lhs rhs)).ModesAgree m m')
    (G : Source.Glob E) (F : Source.Fr) (n : Nat)
    (p : Source.FailureExecution.RuntimePlan) (known : Bool) :
    (LValue.mk lhs (m.at [0])).eval G F n p known =
      (LValue.mk lhs (m'.at [0])).eval G F n p known :=
  Term.eval_at_congr_modes agree [0] rfl G F n p known false
/-- The selected tail is an argument helper; reverse evaluation and zero fuel remain covered. -/
example {E Δ σ σs} (head : Source.RExpr E Δ σ) (tail : Source.RArgs E Δ σs) (m m' : Mode)
    (agree : (Term.args (.cons head tail)).ModesAgree m m')
    (G : Source.Glob E) (F : Source.Fr) (n : Nat)
    (p : Source.FailureExecution.RuntimePlan) (known reverse : Bool) :
    (Term.args tail).eval G F n (m.at [1]) p known reverse =
      (Term.args tail).eval G F n (m'.at [1]) p known reverse :=
  Term.eval_at_congr_modes agree [1] rfl G F n p known reverse
/-- Two actual whole-fold passes preserve the original tree and canonical final provenance. -/
example (ambient : Bool)
    (t : Tree (.binop .mul (.binop .div (.num 1) (.num 2)) (.num 4))) :
    (do
      let ⟨mid, before⟩ ← t.produceSyntax RawExpr.foldConst ambient
      let ⟨out, after⟩ ← before.val.2.produceSyntax RawExpr.foldConst ambient
      pure (⟨out, (before.val.1, after.val.2)⟩ : Σ out, Tree _ × Tree out)) =
        .ok ⟨.num 2, (t, Tree.fromRaw ambient (.num 2))⟩ := by
  rw [← Tree.produceSyntax_bind]
  rw [Tree.produceSyntax_ok (out := .num 2) (success := by rfl)]
  rfl
/-- A first-stage fold refusal wins over any second-stage producer, without a new premise. -/
example (ambient : Bool) (t : Tree (.binop .div (.num 1) (.num 2)))
    (second : RawExpr → Except String RawExpr) :
    (do
      let ⟨mid, before⟩ ← t.produceSyntax RawExpr.foldConst ambient
      let ⟨out, after⟩ ← before.val.2.produceSyntax second ambient
      pure (⟨out, (before.val.1, after.val.2)⟩ : Σ out, Tree _ × Tree out)) =
        .error "a non-integral rational constant" := by
  rw [← Tree.produceSyntax_bind]
  rw [Tree.produceSyntax_error (failure := by rfl)]
  rfl
/-- Actual syntax inference retains uniform raw provenance under unchecked ambient mode. -/
example (T : Decode.Tables) (Γ : Source.Ctx) :
    ((Registered.inferSyntax T [entry] Γ "#nested" [raw] 5 false).get (by rfl)).2.val.provenance =
      Tree.decorate (fun _ => false) [] originalCall := by
  exact (((Registered.inferSyntax T [entry] Γ "#nested" [raw] 5 false).get (by rfl)).2.property.2).trans
    (Tree.fromRaw_false originalCall [])
/-- Checked ambient mode is not uniform: the actual raw wrapping child remains unchecked. -/
example : Tree.fromRaw true originalCall ≠ Tree.decorate (fun _ => true) [] originalCall := by
  intro same
  have flags := congrArg (fun t => (t.child ⟨0, by decide⟩).checked) same
  dsimp only at flags
  rw [Tree.child_fromRaw, Tree.checked_fromRaw, Tree.child_decorate, Tree.checked_decorate] at flags
  contradiction
/-- Actual whole-fold output constructs root placement despite retained negative syntax. -/
example (T : Decode.Tables) (R : Registry) (Γ : Source.Ctx) (ambient : Bool) :
    ∃ l : Literal T R Γ (.unop .neg (.num 2)),
      Nonempty (Placement (Tree.fromRaw ambient (.unop .neg (.num 2)))
        (l.annotate ambient) (l.annotate ambient)) ∧ (l.annotate ambient).at [0] = none ∧
      ∀ G F n p known, (l.annotate ambient).eval G F (n + 1) p known = pure (.const l.value) := by
  have run : (RawExpr.binop .sub (.num 1) (.num 3)).foldConst = .ok (.unop .neg (.num 2)) := rfl
  rcases fold_literal (T := T) (R := R) (Γ := Γ) run with same | literal
  · cases same
  · obtain ⟨l⟩ := literal
    exact ⟨l, ⟨l.placement ambient⟩, l.annotate_no_child ambient 0 [], fun G F n p known => l.eval _ G F n p known⟩
/-- Its raw numeric child exists only in provenance, not as a fabricated resolved child. -/
example (ambient : Bool) :
    (Tree.fromRaw ambient (.unop .neg (.num 2))).at [0] =
      some ⟨.num 2, Tree.fromRaw ambient (.num 2)⟩ :=
  Tree.fromRaw_at_child ambient (i := 0) rfl []
/-- A whole fractional fold has an actual chosen constant derivation before normalization. -/
private def foldRaw : RawExpr := .binop .mul (.binop .div (.num 1) (.num 2)) (.num 4)
private def foldSource : Source.Syn .expr :=
  .mulDivMod .mul (.mulDivMod .div (Decode.num 1) (Decode.num 2)) (Decode.num 4)
private def foldTyped (Γ : Source.Ctx) : Source.Typed Γ foldSource (.rational (Source.Q.ofInt 2)) :=
  .const rfl rfl rfl
private def foldInput (C : Contract) (T : Decode.Tables) (R : Registry) :
    Decode.SuccessfulExpr.Input T R C foldRaw foldSource :=
  .binary rfl (.binary rfl (.existing (.num 1)) (.existing (.num 2))) (.existing (.num 4))
private def foldRoot (Γ : Source.Ctx) (ambient : Bool) :
    Expr Γ.env Γ.tys (.rational (Source.Q.ofInt 2)) :=
  ⟨(foldTyped Γ).toR, (Tree.fromRaw ambient foldRaw).mode ambient⟩
private def foldPlacement (Γ : Source.Ctx) (ambient : Bool) :
    Placement (Tree.fromRaw ambient foldRaw) (foldRoot Γ ambient) (foldRoot Γ ambient) where
  path := []
  occurrence := rfl
  rawPath := []
  original := foldRaw
  tree := Tree.fromRaw ambient foldRaw
  origin := rfl
  checked := rfl
/-- The inferred output retains the original placement, not a fictional output raw subtree. -/
example (C : Contract) (T : Decode.Tables) (R : Registry) (Γ : Source.Ctx) (ambient : Bool) :
    ∃ t, ∃ folded : Source.Typed Γ t (.rational (Source.Q.ofInt 2)),
      Nonempty (Decode.SuccessfulExpr.Input T R C (.num 2) t) ∧
      Source.Typed.inferN 1 Γ t = some ⟨.rational (Source.Q.ofInt 2), folded⟩ ∧
      ∃ moved : Placement (Tree.fromRaw ambient foldRaw)
          (Expr.mk folded.toR ((Tree.fromRaw ambient foldRaw).mode ambient)) (foldRoot Γ ambient),
        moved.path = [] ∧ moved.rawPath = [] ∧
        (⟨moved.original, moved.tree⟩ : Σ r, Tree r) = ⟨foldRaw, Tree.fromRaw ambient foldRaw⟩ :=
  Placement.foldInput C 0 (foldInput C T R) rfl rfl _ _ (foldPlacement Γ ambient)
/-- The same producer receipt separately constructs the genuinely different output provenance. -/
example (ambient : Bool) :
    (Tree.fromRaw ambient foldRaw).produceSyntax RawExpr.foldConst ambient =
      .ok ⟨.num 2, ⟨(Tree.fromRaw ambient foldRaw, Tree.fromRaw ambient (.num 2)), rfl, rfl⟩⟩ :=
  Tree.produceSyntax_ok (Tree.fromRaw ambient foldRaw) RawExpr.foldConst ambient rfl
/-- The original fractional child remains raw provenance only; no runtime child is fabricated. -/
example (Γ : Source.Ctx) (ambient : Bool) :
    (foldRoot Γ ambient).at [0] = none := rfl
/-- Whole fractional folding decorates the actual stateful result without any callback replay. -/
example (C : Contract) [FreshNames] (rc : ElabRec C) (ambient : Bool) (t : Tree foldRaw)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    t.hoistSyntax C rc ambient sc st memo =
      .ok ((([], ⟨.num 2, (t, Tree.fromRaw ambient (.num 2))⟩), st), memo) := by
  rw [Tree.hoistSyntax_run, Decode.SuccessfulExpr.Normalize.foldConst_hoist_num C rc (k := 2) rfl]
  rfl
/-- A fold refusal is retained before recursive callbacks and creates no output provenance. -/
example (C : Contract) [FreshNames] (rc : ElabRec C) (ambient : Bool)
    (t : Tree (.binop .div (.num 1) (.num 2)))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    t.hoistSyntax C rc ambient sc st memo = .error "a non-integral rational constant" := by
  rw [Tree.hoistSyntax_run, Decode.SuccessfulExpr.Normalize.foldConst_hoist_error C rc rfl]
  rfl
/-- A negative fold still runs its real child callback; decoration retains that refusal. -/
example (C : Contract) [FreshNames] (rc : ElabRec C) (ambient : Bool)
    (t : Tree (.binop .sub (.num 1) (.num 3))) (msg : String)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (callback : rc.hoist (.num 2) sc st memo = .error msg) :
    t.hoistSyntax C rc ambient sc st memo = .error msg := by
  rw [Tree.hoistSyntax_run, Decode.SuccessfulExpr.Normalize.foldConst_hoist_neg C rc (k := 2) rfl]
  simp [bind, ReaderT.bind, StateT.bind, callback, Except.bind, Except.map]
/-- Erasing the decoration recovers the actual callback-free folded action at all states. -/
example (C : Contract) [FreshNames] (rc : ElabRec C) (ambient : Bool) (t : Tree foldRaw) :
    (do let (program, out) ← t.hoistSyntax C rc ambient; pure (program, out.1)) =
      (pure ([], .num 2) : ElabM (SProg C × RawExpr)) := by
  rw [Tree.hoistSyntax_result, Decode.SuccessfulExpr.Normalize.foldConst_hoist_num C rc (k := 2) rfl]
/-- A real folded result reaches a state-changing continuation with the actual raw output and scope. -/
example (C : Contract) [FreshNames] (rc : ElabRec C) (ambient : Bool) (t : Tree foldRaw)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (do
      let (_, out) ← t.hoistSyntax C rc ambient
      (fun scope state cache => .ok (((out.1, out.2.2.checked, scope), (state.1, state.2 + 1)), cache) :
        ElabM (RawExpr × Bool × ElabScope))) sc st memo =
      .ok (((.num 2, ambient, sc), (st.1, st.2 + 1)), memo) := by
  simpa only [Tree.checked_fromRaw, rootMode] using Tree.hoistSyntax_bind_ok (out := .num 2) t C rc ambient
    (fun _ out scope state cache => .ok (((out.1, out.2.2.checked, scope), (state.1, state.2 + 1)), cache))
    sc st st memo memo [] (by
      rw [Decode.SuccessfulExpr.Normalize.foldConst_hoist_num C rc (k := 2) rfl]
      rfl)
/-- Actual fractional-fold refusal prevents an arbitrary post-hoist continuation. -/
example (C : Contract) [FreshNames] (rc : ElabRec C) (ambient : Bool)
    (t : Tree (.binop .div (.num 1) (.num 2)))
    (next : SProg C → (Σ out, Tree (.binop .div (.num 1) (.num 2)) × Tree out) → ElabM Nat)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (do let (program, out) ← t.hoistSyntax C rc ambient; next program out) sc st memo =
      .error "a non-integral rational constant" := by
  apply Tree.hoistSyntax_bind_error
  rw [Decode.SuccessfulExpr.Normalize.foldConst_hoist_error C rc rfl]
  rfl
private def advancingRec (C : Contract) (rc : ElabRec C) (context : ECtx) : ElabRec C :=
  {rc with
    hoist := fun raw _ st memo =>
      .ok ((([], raw), (context, st.2 + 3)), {memo with starts := ("child", st.2) :: memo.starts})}
/-- The actual negative-fold callback changes context, counter and memo before continuation. -/
example (C : Contract) [FreshNames] (rc : ElabRec C) (ambient : Bool) (context : ECtx)
    (t : Tree (.binop .sub (.num 1) (.num 3))) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (do
      let (_, out) ← t.hoistSyntax C (advancingRec C rc context) ambient
      (fun scope state cache => .ok (((out.1, scope, state.2), (state.1, state.2 + 1)), cache) :
        ElabM (RawExpr × ElabScope × Nat))) sc st memo =
      .ok (((.unop .neg (.num 2), sc, st.2 + 3), (context, (st.2 + 3) + 1)),
        {memo with starts := ("child", st.2) :: memo.starts}) := by
  exact Tree.hoistSyntax_neg_bind_ok (k := 2) (a := .num 2) (out := .unop .neg (.num 2))
    t C (advancingRec C rc context) ambient
    (fun _ out scope state cache => .ok (((out.1, scope, state.2), (state.1, state.2 + 1)), cache))
    sc st (context, st.2 + 3) (context, st.2 + 3) memo
    {memo with starts := ("child", st.2) :: memo.starts}
    {memo with starts := ("child", st.2) :: memo.starts} [] [] rfl rfl rfl
/-- Actual child failure stops before narrowing and every possible continuation. -/
example (C : Contract) [FreshNames] (rc : ElabRec C) (ambient : Bool) (msg : String)
    (t : Tree (.binop .sub (.num 1) (.num 3)))
    (next : SProg C → (Σ out, Tree (.binop .sub (.num 1) (.num 3)) × Tree out) → ElabM Nat)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (do let (program, out) ← t.hoistSyntax C {rc with hoist := fun _ => throw msg} ambient
        next program out) sc st memo = .error msg := by
  rw [Tree.hoistSyntax_neg_bind_run (k := 2) (folded := rfl)]
  rfl
/-- A continuation may itself fail after the real child state changes and literal narrowing. -/
example (C : Contract) [FreshNames] (rc : ElabRec C) (ambient : Bool) (context : ECtx) (msg : String)
    (t : Tree (.binop .sub (.num 1) (.num 3))) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (do let (_, _) ← t.hoistSyntax C (advancingRec C rc context) ambient
        (throw msg : ElabM Nat)) sc st memo = .error msg := by
  rw [Tree.hoistSyntax_neg_bind_run (k := 2) (next := fun _ _ => (throw msg : ElabM Nat)) (folded := rfl)]
  rfl
private def uncapturedUpdateRec (C : Contract) (rc : ElabRec C) (context : ECtx) : ElabRec C :=
  {rc with hoist := fun _ =>
    (advancingRec C rc (("x", .val .int 8) :: context)).hoist (.incDec .preInc (.name "x"))}
private theorem uncapturedUpdate_check (C : Contract) [FreshNames] (Γ : NCtx) :
    check C Γ .int (.unop .neg (.incDec .preInc (.name "x"))) =
      .error "`++` or `−−` under a short-circuit operator or in a conditional's branch" := by
  rw [check, checkVia, synth, synth] <;> first | rfl | simp
private theorem uncapturedUpdate_narrow (C : Contract) [FreshNames] (sc : ElabScope)
    (context : ECtx) (k : Nat) (memo : CallMemo) :
    narrowCapture C (.unop .neg (.incDec .preInc (.name "x"))) sc (("x", .val .int 8) :: context, k) memo =
      .error "`++` or `−−` under a short-circuit operator or in a conditional's branch" := by
  have width : checkedNarrow? C (("x", .val .int 8) :: context)
      (.unop .neg (.incDec .preInc (.name "x"))) = some (.int, 8) := rfl
  simp only [narrowCapture, bind, ReaderT.bind, StateT.bind, ctx, nctx, checkIn,
    pure, ReaderT.pure, StateT.pure, get, getThe, MonadStateOf.get, StateT.get,
    liftM, MonadLift.monadLift, MonadLiftT.monadLift, Except.bind, Except.pure, width]
  rw [uncapturedUpdate_check C (ECtx.toNCtx (("x", .val .int 8) :: context))]
  rfl
/-- The returned update is narrow, but the unchanged value checker refuses the unhoisted update. -/
example (C : Contract) [FreshNames] (sc : ElabScope) (context : ECtx) (k : Nat) (memo : CallMemo) :
    checkedNarrow? C (("x", .val .int 8) :: context) (.unop .neg (.incDec .preInc (.name "x"))) =
        some (.int, 8) ∧
      narrowCapture C (.unop .neg (.incDec .preInc (.name "x"))) sc (("x", .val .int 8) :: context, k) memo =
        .error "`++` or `−−` under a short-circuit operator or in a conditional's branch" :=
  ⟨rfl, uncapturedUpdate_narrow C sc context k memo⟩
/-- A real child state change is followed by narrowing refusal, before any arbitrary continuation. -/
example (C : Contract) [FreshNames] (rc : ElabRec C) (ambient : Bool) (context : ECtx)
    (t : Tree (.binop .sub (.num 1) (.num 3)))
    (next : SProg C → (Σ out, Tree (.binop .sub (.num 1) (.num 3)) × Tree out) → ElabM Nat)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (do let (program, out) ← t.hoistSyntax C (uncapturedUpdateRec C rc context) ambient
        next program out) sc st memo =
      .error "`++` or `−−` under a short-circuit operator or in a conditional's branch" := by
  let stop := fun (_ : SProg C) (_ : Σ out, Tree (.binop .sub (.num 1) (.num 3)) × Tree out) =>
    (throw "unreached continuation" : ElabM Nat)
  refine Eq.trans (b := (do let (program, out) ← t.hoistSyntax C (uncapturedUpdateRec C rc context) ambient
                            stop program out) sc st memo) ?_ ?_
  · apply Tree.hoistSyntax_neg_continuation_congr (k := 2) t C _ ambient next stop sc st memo rfl
    intro P a st₁ memo₁ Q out st₂ memo₂ child capture
    change Except.ok ((([], .incDec .preInc (.name "x")),
      (("x", .val .int 8) :: context, st.2 + 3)),
      {memo with starts := ("child", st.2) :: memo.starts}) = .ok (((P, a), st₁), memo₁) at child
    cases child
    rw [uncapturedUpdate_narrow] at capture
    cases capture
  · exact Tree.hoistSyntax_neg_bind_capture_error (k := 2) (a := .incDec .preInc (.name "x"))
      t C (uncapturedUpdateRec C rc context) ambient stop sc st (("x", .val .int 8) :: context, st.2 + 3) memo
      {memo with starts := ("child", st.2) :: memo.starts} [] rfl rfl
      (uncapturedUpdate_narrow C sc context (st.2 + 3) _)
/-- Real named selection pads the missing zipped value before a state-changing callback.
The output order is declaration order, while original provenance remains the named input. -/
example (C : Contract) [FreshNames] (rc : ElabRec C) (ambient : Bool) (context : ECtx)
    (fields : C.structFields "Pair" = [("a", .prim .uint), ("b", .prim .uint)])
    (t : Tree (.named "Pair" ["b", "a"] [.num 2]))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (do
      let (_, out) ← t.hoistSyntax C (advancingRec C rc context) ambient
      (fun scope state cache => .ok (((out.1, scope, state.2), state), cache) :
        ElabM (RawExpr × ElabScope × Nat))) sc st memo =
      .ok (((.call "Pair" [.num 0, .num 2], sc, st.2 + 3), (context, st.2 + 3)),
        {memo with starts := ("child", st.2) :: memo.starts}) := by
  rw [Tree.hoistSyntax_named_bind_run C (advancingRec C rc context) "Pair" ["b", "a"] [.num 2] t ambient
    (fun _ out scope state cache => .ok (((out.1, scope, state.2), state), cache))
    (by rw [fields]; rfl) (by rw [fields]; rfl)
    (by simp [fields, RawExpr.hasIncDec, RawExpr.any])]
  rw [fields]
  rfl
private def extraEffect : RawExpr := .incDec .preInc (.name "unused")
/-- The trailing effect is omitted by zipped selection but remains in the original effect scan. -/
example : (namedSelections ["b", "a"] [.num 2, .num 1, extraEffect] ["a", "b"]).map Prod.snd =
    [.num 1, .num 2] ∧ [.num 2, .num 1, extraEffect].any (·.hasIncDec) = true := by
  constructor
  · rfl
  · simp [extraEffect, RawExpr.hasIncDec, RawExpr.any]
/-- Reordered names reject the omitted effect before any callback or continuation can run. -/
example (C : Contract) [FreshNames] (rc : ElabRec C) (ambient : Bool)
    (fields : C.structFields "Pair" = [("a", .prim .uint), ("b", .prim .uint)])
    (t : Tree (.named "Pair" ["b", "a"] [.num 2, .num 1, extraEffect]))
    (next : SProg C → (Σ out, Tree (.named "Pair" ["b", "a"] [.num 2, .num 1, extraEffect]) × Tree out) → ElabM Nat)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (do let (program, out) ← t.hoistSyntax C rc ambient; next program out) sc st memo =
      .error "Pair({…}): an argument with an effect, out of the members' order" := by
  apply Tree.hoistSyntax_named_effect_error
  · rw [fields]; rfl
  · rw [fields]; rfl
  · simp [fields, extraEffect, RawExpr.hasIncDec, RawExpr.any]
/-- In declaration order the same extra effect does not trigger reordering refusal; callback runs. -/
example (C : Contract) [FreshNames] (rc : ElabRec C) (ambient : Bool)
    (fields : C.structFields "Pair" = [("a", .prim .uint), ("b", .prim .uint)])
    (t : Tree (.named "Pair" ["a", "b"] [.num 1, .num 2, extraEffect]))
    (next : SProg C → (Σ out, Tree (.named "Pair" ["a", "b"] [.num 1, .num 2, extraEffect]) × Tree out) → ElabM Nat)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (do let (program, out) ← t.hoistSyntax C {rc with hoist := fun _ => throw "callback reached"} ambient
        next program out) sc st memo = .error "callback reached" := by
  rw [Tree.hoistSyntax_named_bind_run C _ _ _ _ t ambient next
    (by rw [fields]; rfl) (by rw [fields]; rfl) (by simp [fields])]
  rfl
/-- Actual whole-fold success fixes both trees and the complete unchanged producer receipt. -/
example (C : Contract) [FreshNames] (rc : ElabRec C) (ambient : Bool) (t original : Tree foldRaw)
    (output : Tree (.num 2)) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    t.hoistSyntax C rc ambient sc st memo = .ok ((([], ⟨.num 2, (original, output)⟩), st), memo) ↔
      original = t ∧ output = Tree.fromRaw ambient (.num 2) := by
  rw [Tree.hoistSyntax_ok_iff, Decode.SuccessfulExpr.Normalize.foldConst_hoist_num C rc (k := 2) rfl]
  exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
/-- A forged output check cannot be reported as a successful annotation of the folded literal. -/
example (C : Contract) [FreshNames] (rc : ElabRec C) (t : Tree foldRaw)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    t.hoistSyntax C rc true sc st memo ≠
      .ok ((([], ⟨.num 2, (t, Tree.fromRaw false (.num 2))⟩), st), memo) := by
  intro success
  have trees := (Tree.hoistSyntax_ok_iff t t (Tree.fromRaw false (.num 2)) C rc true []
    sc st st memo memo).mp success
  have checks := congrArg Tree.checked trees.2.2
  simp only [Tree.checked_fromRaw, rootMode] at checks
  cases checks
/-- An annotated refusal recovers the exact original refusal message, without a post-state. -/
example (C : Contract) [FreshNames] (rc : ElabRec C) (ambient : Bool)
    (t : Tree (.binop .div (.num 1) (.num 2))) (msg : String)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    t.hoistSyntax C rc ambient sc st memo = .error msg ↔ msg = "a non-integral rational constant" := by
  rw [Tree.hoistSyntax_error_iff, Decode.SuccessfulExpr.Normalize.foldConst_hoist_error C rc rfl]
  change Except.error "a non-integral rational constant" = Except.error msg ↔ _
  simp [eq_comm]
/-- Actual negative-fold callback states, not the initial ones, characterize continuation success. -/
example {α} (C : Contract) [FreshNames] (rc : ElabRec C) (ambient : Bool) (context : ECtx)
    (t : Tree (.binop .sub (.num 1) (.num 3)))
    (next : SProg C → (Σ out, Tree (.binop .sub (.num 1) (.num 3)) × Tree out) → ElabM α)
    (sc : ElabScope) (st final : ECtx × Nat) (memo finalMemo : CallMemo) (value : α) :
    (do let (program, out) ← t.hoistSyntax C (advancingRec C rc context) ambient
        next program out) sc st memo = .ok ((value, final), finalMemo) ↔
      next [] ⟨.unop .neg (.num 2), (t, Tree.fromRaw ambient (.unop .neg (.num 2)))⟩
        sc (context, st.2 + 3) {memo with starts := ("child", st.2) :: memo.starts} =
          .ok ((value, final), finalMemo) := by
  have receipt : hoistWith C (advancingRec C rc context) (.binop .sub (.num 1) (.num 3)) sc st memo =
      .ok ((([], .unop .neg (.num 2)), (context, st.2 + 3)),
        {memo with starts := ("child", st.2) :: memo.starts}) := by
    rw [Decode.SuccessfulExpr.Normalize.foldConst_hoist_neg C _ (k := 2) rfl]
    rfl
  rw [Tree.hoistSyntax_bind_ok_iff, receipt]
  simp [and_assoc]
/-- After callback-free folding, the recovered failure must belong to the continuation. -/
example {α} (C : Contract) [FreshNames] (rc : ElabRec C) (ambient : Bool) (t : Tree foldRaw)
    (next : SProg C → (Σ out, Tree foldRaw × Tree out) → ElabM α)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) (msg : String) :
    (do let (program, out) ← t.hoistSyntax C rc ambient; next program out) sc st memo = .error msg ↔
      next [] ⟨.num 2, (t, Tree.fromRaw ambient (.num 2))⟩ sc st memo = .error msg := by
  have receipt : hoistWith C rc foldRaw sc st memo = .ok ((([], .num 2), st), memo) := by
    rw [Decode.SuccessfulExpr.Normalize.foldConst_hoist_num C rc (k := 2) rfl]
    rfl
  rw [Tree.hoistSyntax_bind_error_iff, receipt]
  simp [and_assoc]
private def selectedRec (C : Contract) (rc : ElabRec C) (context : ECtx) (selected : RawExpr → Bool) : ElabRec C :=
  {rc with hoist := fun raw =>
    if selected raw then (advancingRec C rc context).hoist raw else throw "unselected callback"}
/-- Callbacks disagree off the reached input: no global callback equivalence is available. -/
example (C : Contract) (rc : ElabRec C) (context : ECtx)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (selectedRec C rc context (fun | .num 2 => true | _ => false)).hoist (.num 3) sc st memo = .error "unselected callback" ∧
      (advancingRec C rc context).hoist (.num 3) sc st memo =
        .ok ((([], .num 3), (context, st.2 + 3)), {memo with starts := ("child", st.2) :: memo.starts}) :=
  ⟨rfl, rfl⟩
/-- Agreement at the actual negative-fold child preserves every subsequent action and failure. -/
example {α} (C : Contract) [FreshNames] (rc : ElabRec C) (ambient : Bool) (context : ECtx)
    (t : Tree (.binop .sub (.num 1) (.num 3)))
    (next : SProg C → (Σ out, Tree (.binop .sub (.num 1) (.num 3)) × Tree out) → ElabM α)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (do let (program, out) ← t.hoistSyntax C (selectedRec C rc context (fun | .num 2 => true | _ => false)) ambient
        next program out) sc st memo =
      (do let (program, out) ← t.hoistSyntax C (advancingRec C rc context) ambient
          next program out) sc st memo := by
  exact Tree.hoistSyntax_neg_callback_congr t C _ _ ambient next sc st memo (k := 2) rfl rfl
/-- Named selection agreement is checked on the actual padded call, not the original argument list. -/
example {α} (C : Contract) [FreshNames] (rc : ElabRec C) (ambient : Bool) (context : ECtx)
    (fields : C.structFields "Pair" = [("a", .prim .uint), ("b", .prim .uint)])
    (t : Tree (.named "Pair" ["b", "a"] [.num 2]))
    (next : SProg C → (Σ out, Tree (.named "Pair" ["b", "a"] [.num 2]) × Tree out) → ElabM α)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (do let (program, out) ← t.hoistSyntax C (selectedRec C rc context (fun | .call "Pair" [.num 0, .num 2] => true | _ => false)) ambient
        next program out) sc st memo =
      (do let (program, out) ← t.hoistSyntax C (advancingRec C rc context) ambient
          next program out) sc st memo := by
  apply Tree.hoistSyntax_named_callback_congr
  · rw [fields]; rfl
  · rw [fields]; rfl
  · simp [fields, RawExpr.hasIncDec, RawExpr.any]
  · rw [fields]; rfl
/-- Whole (1/2)*4 folding bypasses even callbacks that abort or mutate every state.
No child-fold receipt is required for the fractional subexpression. -/
example {α} (C : Contract) [FreshNames] (rc : ElabRec C) (ambient : Bool) (context : ECtx)
    (t : Tree foldRaw) (next : SProg C → (Σ out, Tree foldRaw × Tree out) → ElabM α)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (do let (program, out) ← t.hoistSyntax C {rc with hoist := fun _ => throw "callback forbidden"} ambient
        next program out) sc st memo =
      (do let (program, out) ← t.hoistSyntax C (advancingRec C rc context) ambient
          next program out) sc st memo := by
  rw [Tree.hoistSyntax_num_bind (k := 2) (folded := rfl),
    Tree.hoistSyntax_num_bind (k := 2) (folded := rfl)]
/-- The fractional subexpression itself refuses, before either callback or a state-changing continuation. -/
example (C : Contract) [FreshNames] (rc : ElabRec C) (ambient : Bool) (context : ECtx)
    (t : Tree (.binop .div (.num 1) (.num 2)))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (do let (_, _) ← t.hoistSyntax C (advancingRec C rc context) ambient
        (fun _ state cache => .ok ((state.2, (state.1, state.2 + 1)), cache) : ElabM Nat)) sc st memo =
      .error "a non-integral rational constant" := by
  exact Tree.hoistSyntax_fold_error_bind t C (advancingRec C rc context) ambient
    (fun _ _ _ state cache => .ok ((state.2, (state.1, state.2 + 1)), cache)) sc st memo rfl
/-- Recovered intermediate receipts rule out success after the actual narrowing refusal,
even when the child already changed context, counter and memo and the continuation is arbitrary. -/
example {α} (C : Contract) [FreshNames] (rc : ElabRec C) (ambient : Bool) (context : ECtx)
    (t : Tree (.binop .sub (.num 1) (.num 3)))
    (next : SProg C → (Σ out, Tree (.binop .sub (.num 1) (.num 3)) × Tree out) → ElabM α)
    (sc : ElabScope) (st final : ECtx × Nat) (memo finalMemo : CallMemo) (value : α) :
    (do let (program, out) ← t.hoistSyntax C (uncapturedUpdateRec C rc context) ambient
        next program out) sc st memo ≠ .ok ((value, final), finalMemo) := by
  intro success
  obtain ⟨P, a, st₁, memo₁, Q, out, st₂, memo₂, child, capture, _⟩ :=
    (Tree.hoistSyntax_neg_bind_ok_iff t C (uncapturedUpdateRec C rc context) ambient next
      sc st final memo finalMemo value (k := 2) rfl).mp success
  change Except.ok ((([], .incDec .preInc (.name "x")), (("x", .val .int 8) :: context, st.2 + 3)),
    {memo with starts := ("child", st.2) :: memo.starts}) = .ok (((P, a), st₁), memo₁) at child
  cases child
  rw [uncapturedUpdate_narrow] at capture
  cases capture
/-- Actual narrowing refusal fixes the error message, regardless of the later continuation. -/
example {α} (C : Contract) [FreshNames] (rc : ElabRec C) (ambient : Bool) (context : ECtx)
    (t : Tree (.binop .sub (.num 1) (.num 3)))
    (next : SProg C → (Σ out, Tree (.binop .sub (.num 1) (.num 3)) × Tree out) → ElabM α)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) (msg : String) :
    (do let (program, out) ← t.hoistSyntax C (uncapturedUpdateRec C rc context) ambient
        next program out) sc st memo = .error msg ↔
      msg = "`++` or `−−` under a short-circuit operator or in a conditional's branch" := by
  rw [Tree.hoistSyntax_neg_bind_error_iff (k := 2) (folded := rfl)]
  have child : (uncapturedUpdateRec C rc context).hoist (.num 2) sc st memo =
      .ok ((([], .incDec .preInc (.name "x")), (("x", .val .int 8) :: context, st.2 + 3)),
        {memo with starts := ("child", st.2) :: memo.starts}) := rfl
  rw [child]
  simp [and_assoc, uncapturedUpdate_narrow, eq_comm]
/-- A later failure is admitted by actual successful child and narrowing receipts,
including the child's changed context, counter and memo. -/
example (C : Contract) [FreshNames] (rc : ElabRec C) (ambient : Bool) (context : ECtx)
    (t : Tree (.binop .sub (.num 1) (.num 3))) (msg : String)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (do let (_, _) ← t.hoistSyntax C (advancingRec C rc context) ambient
        (throw msg : ElabM Nat)) sc st memo = .error msg := by
  apply (Tree.hoistSyntax_neg_bind_error_iff t C (advancingRec C rc context) ambient
    (fun _ _ => (throw msg : ElabM Nat)) sc st memo msg (k := 2) rfl).mpr
  refine Or.inr ⟨[], .num 2, (context, st.2 + 3),
    {memo with starts := ("child", st.2) :: memo.starts}, rfl, Or.inr ?_⟩
  exact ⟨[], .unop .neg (.num 2), (context, st.2 + 3),
    {memo with starts := ("child", st.2) :: memo.starts}, rfl, rfl⟩
/-- A padded named call succeeds exactly when its continuation succeeds at the callback's
changed context, counter and memo; no equality of argument and name lengths is needed. -/
example {α} (C : Contract) [FreshNames] (rc : ElabRec C) (ambient : Bool) (context : ECtx)
    (fields : C.structFields "Pair" = [("a", .prim .uint), ("b", .prim .uint)])
    (t : Tree (.named "Pair" ["b", "a"] [.num 2]))
    (next : SProg C → (Σ out, Tree (.named "Pair" ["b", "a"] [.num 2]) × Tree out) → ElabM α)
    (sc : ElabScope) (st final : ECtx × Nat) (memo finalMemo : CallMemo) (value : α) :
    (do let (program, out) ← t.hoistSyntax C (advancingRec C rc context) ambient
        next program out) sc st memo = .ok ((value, final), finalMemo) ↔
      next [] ⟨.call "Pair" [.num 0, .num 2],
        (t, Tree.fromRaw ambient (.call "Pair" [.num 0, .num 2]))⟩ sc (context, st.2 + 3)
        {memo with starts := ("child", st.2) :: memo.starts} = .ok ((value, final), finalMemo) := by
  rw [Tree.hoistSyntax_named_bind_ok_iff]
  simp [fields, namedSelections, namedOrigin, advancingRec, RawExpr.hasIncDec, RawExpr.any, and_assoc]
  rfl
/-- Success would recover the original effect guard, including the omitted extra argument. -/
example {α} (C : Contract) [FreshNames] (rc : ElabRec C) (ambient : Bool)
    (fields : C.structFields "Pair" = [("a", .prim .uint), ("b", .prim .uint)])
    (t : Tree (.named "Pair" ["b", "a"] [.num 2, .num 1, extraEffect]))
    (next : SProg C → (Σ out, Tree (.named "Pair" ["b", "a"] [.num 2, .num 1, extraEffect]) × Tree out) → ElabM α)
    (sc : ElabScope) (st final : ECtx × Nat) (memo finalMemo : CallMemo) (value : α) :
    (do let (program, out) ← t.hoistSyntax C rc ambient; next program out) sc st memo ≠
      .ok ((value, final), finalMemo) := by
  intro success
  have effects := (Tree.hoistSyntax_named_bind_ok_iff C rc _ _ _ t ambient next
    sc st final memo finalMemo value).mp success |>.2.2.1
  simp [fields, extraEffect, RawExpr.hasIncDec, RawExpr.any] at effects
/-- A padded selection's callback refusal fixes the error before any continuation runs. -/
example {α} (C : Contract) [FreshNames] (rc : ElabRec C) (ambient : Bool)
    (fields : C.structFields "Pair" = [("a", .prim .uint), ("b", .prim .uint)])
    (t : Tree (.named "Pair" ["b", "a"] [.num 2]))
    (next : SProg C → (Σ out, Tree (.named "Pair" ["b", "a"] [.num 2]) × Tree out) → ElabM α)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) (msg : String) :
    (do let (program, out) ← t.hoistSyntax C {rc with hoist := fun _ => throw "callback"} ambient
        next program out) sc st memo = .error msg ↔ msg = "callback" := by
  rw [Tree.hoistSyntax_named_bind_error_iff C _ _ _ _ t ambient next
    (by rw [fields]; rfl) (by rw [fields]; rfl)
    (by simp [fields, RawExpr.hasIncDec, RawExpr.any])]
  change ((Except.error "callback" : Except String (((SProg C × RawExpr) × (ECtx × Nat)) × CallMemo)) = _ ∨ _) ↔ _
  constructor
  · rintro (failure | ⟨program, out, middle, middleMemo, impossible, _⟩)
    · exact (Except.error.inj failure).symm
    · change Except.error "callback" = Except.ok _ at impossible
      cases impossible
  · intro failure
    subst msg
    exact Or.inl rfl
/-- A later named-call failure requires the real changed callback states, including padding. -/
example (C : Contract) [FreshNames] (rc : ElabRec C) (ambient : Bool) (context : ECtx)
    (fields : C.structFields "Pair" = [("a", .prim .uint), ("b", .prim .uint)])
    (t : Tree (.named "Pair" ["b", "a"] [.num 2])) (msg : String)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    (do let (_, _) ← t.hoistSyntax C (advancingRec C rc context) ambient
        (throw msg : ElabM Nat)) sc st memo = .error msg := by
  apply (Tree.hoistSyntax_named_bind_error_iff C _ _ _ _ t ambient
    (fun _ _ => (throw msg : ElabM Nat)) (by rw [fields]; rfl) (by rw [fields]; rfl)
    (by simp [fields, RawExpr.hasIncDec, RawExpr.any]) sc st memo msg).mpr
  refine Or.inr ⟨[], .call "Pair" [.num 0, .num 2], (context, st.2 + 3),
    {memo with starts := ("child", st.2) :: memo.starts}, ?_, rfl⟩
  rw [fields]; rfl
end ModeControl
end Solidity.Examples.Lowering.Total.AnnotatedExpr
