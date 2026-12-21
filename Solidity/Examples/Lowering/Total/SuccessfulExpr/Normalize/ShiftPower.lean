import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr
import Solidity.Correctness.Lowering.Total.CalleeInference.Dispatch
import Solidity.Correctness.Lowering.Total.CalleeSelection
import Solidity.Correctness.Lowering.Total.ArithmeticInference.Steps

/-! Ordinary shift/power normalization fixtures with actual inference, full mode/state behavior and refusal boundaries. -/

namespace Solidity.Examples.Lowering.Total.SuccessfulExpr.Normalize.ShiftPower
open Source
open Solidity.Correctness.Lowering.Total
open Decode.SuccessfulExpr.Normalize CallSpellExt

private def Γ : Source.Ctx := { env := (Syn.unit .nil).env, scope := none, locals := [] }

private def unaryΓ (τ : STy) : Source.Ctx := { Γ with locals := [("x", τ)] }

private def unaryLocal (τ : STy) : Typed (unaryΓ τ) (.ident "x") τ :=
  ((Typed.inferN 2 (unaryΓ τ) (.ident "x")).get (by rfl)).2

private def unaryI8 : IntTy := ⟨true, 8, by decide⟩

private def fixedBitTy : STy := .fixedBytes 1 (by decide)

private def normalizedCompoundΓ : Source.Ctx := {Γ with locals := [("x", .int IntTy.u8)]}

private def normalizedCompoundLoc : Source.LVal normalizedCompoundΓ (.ident "x") (.int IntTy.u8) :=
  ((Source.LVal.inferN 2 normalizedCompoundΓ (.ident "x")).get (by rfl)).2

private def writeOne : Typed normalizedCompoundΓ
    (.assign .assign (.ident "x") (Decode.num 1)) (.int IntTy.u8) :=
  .assign normalizedCompoundLoc (.const rfl rfl rfl) rfl rfl

private def writeTwo : Typed normalizedCompoundΓ
    (.assign .assign (.ident "x") (Decode.num 2)) (.int IntTy.u8) :=
  .assign normalizedCompoundLoc (.const rfl rfl rfl) rfl rfl

private def byteSyntax (k : Nat) : Syn .expr :=
  .call (.elemType (.int false 8 (by decide)) (by decide)) (.positional (.cons (Decode.num k) .nil))

private def byteEntry : CallSpelling := ⟨"byte", fun
  | [.num k] => some (byteSyntax k)
  | _ => none⟩

private def d2 : Typed Γ (byteSyntax 2) (.int IntTy.u8) :=
  ((Typed.inferN 4 Γ (byteSyntax 2)).get (by rfl)).2

private def d8 : Typed Γ (Decode.num 8) (.rational (Q.ofInt 8)) := .const rfl rfl rfl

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

private def shiftComparisonTyped : Typed (unaryΓ (.int unaryI8))
    (.order .lt (.shift .sar (.ident "x") (Decode.num 1)) (.ident "x")) .bool :=
  comparisonTyped false (da := signedShiftTyped) (db := unaryLocal _) rfl rfl rfl
private def shiftComparison : Decode.AnnotatedExpr.Expr (unaryΓ (.int unaryI8)).env
    (unaryΓ (.int unaryI8)).tys .bool :=
  let left := (⟨signedShiftTyped.toR, fun _ => true⟩ : Decode.AnnotatedExpr.Expr _ _ _).convert false
    (common?_left (show STy.common? (unaryΓ (.int unaryI8)).isBase
      (unaryΓ (.int unaryI8)).mapFree (.int unaryI8) (.int unaryI8) = some (.int unaryI8) from rfl))
  let right := (⟨(unaryLocal (.int unaryI8)).toR, fun _ => false⟩ : Decode.AnnotatedExpr.Expr _ _ _).convert false
    (common?_right (show STy.common? (unaryΓ (.int unaryI8)).isBase
      (unaryΓ (.int unaryI8)).mapFree (.int unaryI8) (.int unaryI8) = some (.int unaryI8) from rfl))
  ⟨.compare .lt left.erase right.erase, Decode.AnnotatedExpr.Mode.node false
    (fun i => if i = 0 then left.mode else right.mode)⟩

-- A comparison parent retains the shifted child's complete independently checked subtree.
example (C : Contract) (T : Decode.Tables) (R : Registry) :
    Typed.inferN 4 (unaryΓ (.int unaryI8))
        (.order .lt (.shift .sar (.ident "x") (Decode.num 1)) (.ident "x")) =
      some ⟨.bool, shiftComparisonTyped⟩ ∧ shiftComparison.erase = shiftComparisonTyped.toR ∧
      (∀ path, shiftComparison.mode (0 :: 0 :: path) = true) ∧
      (∀ path, shiftComparison.mode (1 :: 0 :: path) = false) := by
  have h := orderNamed_compare_infer_eval (Γ := unaryΓ (.int unaryI8)) (T := T) (R := R) C false
    (funs := []) (op := .lt) (f := Syn.order .lt) (a := .binop .shr (.name "x") (.num 1))
    (b := .name "x") (da := signedShiftTyped) (db := unaryLocal _) (n := 3)
    rfl rfl rfl (.binary rfl (.existing (.name "x")) (.existing (.num 1)))
    (.existing (.name "x")) rfl rfl rfl rfl rfl rfl rfl (fun _ => true) (fun _ => false) false
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩
private theorem shiftComparison_legacy (G : Glob (unaryΓ (.int unaryI8)).env) (F : Fr)
    (state : Source.St (unaryΓ (.int unaryI8)).env) (selected : G.pipeline = .legacy) :
    (shiftComparison.eval G F 7).run (.cons (intWrap unaryI8 (-4)) .nil, state) =
      (.ok (.val (.bool false)), (.cons (intWrap unaryI8 (-4)) .nil, state)) := by
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩
  dsimp only at selected
  cases selected
  rfl

private theorem shiftComparison_viaIR (G : Glob (unaryΓ (.int unaryI8)).env) (F : Fr)
    (state : Source.St (unaryΓ (.int unaryI8)).env) (selected : G.pipeline = .viaIR) :
    (shiftComparison.eval G F 7).run (.cons (intWrap unaryI8 (-4)) .nil, state) =
      (.ok (.val (.bool false)), (.cons (intWrap unaryI8 (-4)) .nil, state)) := by
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩
  dsimp only at selected
  cases selected
  rfl

example (G : Glob (unaryΓ (.int unaryI8)).env) (F : Fr) (state : Source.St (unaryΓ (.int unaryI8)).env) :
    (shiftComparison.eval G F 7).run (.cons (intWrap unaryI8 (-4)) .nil, state) =
      (.ok (.val (.bool false)), (.cons (intWrap unaryI8 (-4)) .nil, state)) := by
  cases selected : G.pipeline
  · exact shiftComparison_legacy G F state selected
  · exact shiftComparison_viaIR G F state selected

-- Constant comparison sees the whole power value without asking either child to infer.
example (C : Contract) (T : Decode.Tables) (R : Registry) (G : Glob Γ.env) (F : Fr) :
    ∃ dt : Typed Γ (.order .lt (.exp (Decode.num 2) (Decode.num 3)) (Decode.num 9)) .bool,
      Typed.inferN 1 Γ (.order .lt (.exp (Decode.num 2) (Decode.num 3)) (Decode.num 9)) = some ⟨.bool, dt⟩ ∧
      dt.toR = .compareConst .lt (Q.ofInt 8) (Q.ofInt 9) ∧
      (⟨dt.toR, fun _ => false⟩ : Decode.AnnotatedExpr.Expr _ _ _).eval G F 1 = pure (.val (.bool true)) := by
  have h := orderNamed_compare_const_infer_eval (Γ := Γ) (T := T) (R := R) C false
    (funs := []) (op := .lt) (f := Syn.order .lt) (a := .binop .pow (.num 2) (.num 3)) (b := .num 9)
    (n := 0) rfl rfl rfl (.binary rfl (.existing (.num 2)) (.existing (.num 3)))
    (.existing (.num 9)) rfl rfl rfl rfl (fun _ => false)
  exact ⟨_, h.2.2.1, h.2.2.2.1, rfl⟩

private def powerIndex : Syn .expr := .exp (Decode.num 1) (Decode.num 0)
private def powerIndexTyped (τ : STy) : Typed (unaryΓ τ) powerIndex (.rational (Q.ofInt 1)) :=
  .const rfl rfl rfl
private def indexedArrayTy : STy := .array .memory (.int IntTy.u8) (some 2)
private def indexedArrayTyped : Typed (unaryΓ indexedArrayTy)
    (.index (.ident "x") (.some powerIndex)) (.int IntTy.u8) :=
  .indexArray (unaryLocal _) (powerIndexTyped _) rfl rfl

-- A power-valued index uses the actual array procedure and keeps both child subtrees.
example (C : Contract) (T : Decode.Tables) (R : Registry) :
    ∃ built : Decode.AnnotatedExpr.Expr (unaryΓ indexedArrayTy).env
        (unaryΓ indexedArrayTy).tys (.int IntTy.u8),
      Typed.inferN 3 (unaryΓ indexedArrayTy) (.index (.ident "x") (.some powerIndex)) =
        some ⟨.int IntTy.u8, indexedArrayTyped⟩ ∧ built.erase = indexedArrayTyped.toR ∧
      (∀ path, built.mode (0 :: path) = true) ∧ (∀ path, built.mode (1 :: path) = false) := by
  have h := orderNamed_indexArray_infer_eval (Γ := unaryΓ indexedArrayTy) (T := T) (R := R) C
    (funs := []) (a := .name "x") (i := .binop .pow (.num 1) (.num 0))
    (da := unaryLocal _) (di := powerIndexTyped _) (n := 2) rfl rfl
    (.existing (.name "x")) (.binary rfl (.existing (.num 1)) (.existing (.num 0)))
    rfl rfl rfl rfl (fun _ => true) (fun _ => false) false
  exact ⟨_, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

private def indexedMappingTy : STy := .mapping (.int IntTy.u8) (.int IntTy.u8)
-- Mapping keys keep their real implicit conversion; no array-index premise is added.
example (C : Contract) (T : Decode.Tables) (R : Registry) :
    ∃ dt : Typed (unaryΓ indexedMappingTy) (.index (.ident "x") (.some powerIndex)) (.int IntTy.u8),
      Typed.inferN 3 (unaryΓ indexedMappingTy) (.index (.ident "x") (.some powerIndex)) =
        some ⟨.int IntTy.u8, dt⟩ ∧
      dt.toR = .indexMapping (unaryLocal indexedMappingTy).toR
        (.conv (powerIndexTyped indexedMappingTy).toR (.inl (by rfl))) := by
  have h := orderNamed_indexMapping_infer_eval (Γ := unaryΓ indexedMappingTy) (T := T) (R := R) C
    (funs := []) (a := .name "x") (i := .binop .pow (.num 1) (.num 0))
    (da := unaryLocal _) (di := powerIndexTyped _) (n := 2) rfl rfl
    (.existing (.name "x")) (.binary rfl (.existing (.num 1)) (.existing (.num 0)))
    rfl rfl rfl (fun _ => true) (fun _ => false) false
  exact ⟨_, h.2.2.1, rfl⟩

private def indexedBytesTy : STy := .fixedBytes 2 (by decide)
private def indexedBytesTyped : Typed (unaryΓ indexedBytesTy)
    (.index (.ident "x") (.some powerIndex)) (.fixedBytes 1 (by decide)) :=
  .indexBytes (unaryLocal _) rfl (powerIndexTyped _) rfl rfl
private def indexedBytes : Decode.AnnotatedExpr.Expr (unaryΓ indexedBytesTy).env
    (unaryΓ indexedBytesTy).tys (.fixedBytes 1 (by decide)) :=
  ⟨.indexBytes (unaryLocal indexedBytesTy).toR (powerIndexTyped indexedBytesTy).toR (by rfl),
    Decode.AnnotatedExpr.Mode.node false (fun j => if j = 0 then (fun _ => true) else (fun _ => false))⟩

example (C : Contract) (T : Decode.Tables) (R : Registry) :
    Typed.inferN 3 (unaryΓ indexedBytesTy) (.index (.ident "x") (.some powerIndex)) =
      some ⟨.fixedBytes 1 (by decide), indexedBytesTyped⟩ ∧ indexedBytes.erase = indexedBytesTyped.toR ∧
      (∀ path, indexedBytes.mode (0 :: path) = true) ∧
      (∀ path, indexedBytes.mode (1 :: path) = false) := by
  have h := orderNamed_indexBytes_infer_eval (Γ := unaryΓ indexedBytesTy) (T := T) (R := R) C
    (funs := []) (a := .name "x") (i := .binop .pow (.num 1) (.num 0))
    (da := unaryLocal _) (di := powerIndexTyped _) (n := 2) rfl rfl
    (.existing (.name "x")) (.binary rfl (.existing (.num 1)) (.existing (.num 0)))
    rfl rfl rfl rfl rfl (fun _ => true) (fun _ => false) false
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩
example (G : Glob (unaryΓ indexedBytesTy).env) (F : Fr) (state : Source.St (unaryΓ indexedBytesTy).env) :
    (indexedBytes.eval G F 2).run (.cons (.fixedBytes [7, 9] rfl) .nil, state) =
      (.ok (.val (.fixedBytes [9] rfl)), (.cons (.fixedBytes [7, 9] rfl) .nil, state)) := rfl
example (G : Glob (unaryΓ indexedBytesTy).env) (F : Fr) : indexedBytes.eval G F 1 = EM.halt .timeout := rfl

-- Static bounds and mapping-key conversion retain their distinct refusals.
example : Typed.inferN 3 (unaryΓ (.array .memory (.int IntTy.u8) (some 0)))
    (.index (.ident "x") (.some powerIndex)) = none := rfl
example : Typed.inferN 3 (unaryΓ indexedBytesTy)
    (.index (.ident "x") (.some (.exp (Decode.num 2) (Decode.num 1)))) = none := rfl
example : Typed.inferN 3 (unaryΓ (.mapping .bool (.int IntTy.u8)))
    (.index (.ident "x") (.some powerIndex)) = none := rfl
example : (Typed.inferN 3 (unaryΓ (.mapping .bool (.int IntTy.u8)))
    (.index (.ident "x") (.some (.lit (.bool true))))).isSome = true := rfl

private def dynamicIndexΓ : Source.Ctx :=
  { Γ with locals := [("x", indexedBytesTy), ("i", .int IntTy.u8)] }
private def dynamicByteBase : Typed dynamicIndexΓ (.ident "x") indexedBytesTy :=
  ((Typed.inferN 2 dynamicIndexΓ (.ident "x")).get (by rfl)).2
private def dynamicByteKey : Typed dynamicIndexΓ (.ident "i") (.int IntTy.u8) :=
  ((Typed.inferN 2 dynamicIndexΓ (.ident "i")).get (by rfl)).2
private def dynamicByteTyped : Typed dynamicIndexΓ (.index (.ident "x") (.some (.ident "i")))
    (.fixedBytes 1 (by decide)) := .indexBytes dynamicByteBase rfl dynamicByteKey rfl rfl
private def dynamicByteIndex : Decode.AnnotatedExpr.Expr dynamicIndexΓ.env dynamicIndexΓ.tys
    (.fixedBytes 1 (by decide)) := ⟨.indexBytes dynamicByteBase.toR dynamicByteKey.toR (by rfl), fun _ => false⟩

-- A nonconstant index is admitted but its actual value can still panic, preserving the state.
example : Typed.inferN 3 dynamicIndexΓ (.index (.ident "x") (.some (.ident "i"))) =
    some ⟨.fixedBytes 1 (by decide), dynamicByteTyped⟩ ∧ dynamicByteIndex.erase = dynamicByteTyped.toR := ⟨rfl, rfl⟩
example (G : Glob dynamicIndexΓ.env) (F : Fr) (state : Source.St dynamicIndexΓ.env) :
    (dynamicByteIndex.eval G F 2).run (.cons (.fixedBytes [7, 9] rfl) (.cons (intWrap IntTy.u8 2) .nil), state) =
      (.error (.revert (panicData .index)), (.cons (.fixedBytes [7, 9] rfl) (.cons (intWrap IntTy.u8 2) .nil), state)) := rfl
example : Typed.inferN 3 {dynamicIndexΓ with locals := [("x", indexedBytesTy), ("i", .int unaryI8)]}
    (.index (.ident "x") (.some (.ident "i"))) = none := rfl

private def byteLengthTyped : Typed (unaryΓ indexedBytesTy) (.member (.ident "x") "length") (.int IntTy.u8) :=
  .length (unaryLocal _) rfl
private def byteLength : Decode.AnnotatedExpr.Expr (unaryΓ indexedBytesTy).env
    (unaryΓ indexedBytesTy).tys (.int IntTy.u8) :=
  ⟨.length (unaryLocal indexedBytesTy).toR (by rfl), Decode.AnnotatedExpr.Mode.node false (fun _ _ => true)⟩

-- Fixed-byte length really infers uint8, and remains usable as a power operand.
example (C : Contract) (T : Decode.Tables) (R : Registry) :
    Typed.inferN 3 (unaryΓ indexedBytesTy) (.member (.ident "x") "length") =
      some ⟨.int IntTy.u8, byteLengthTyped⟩ ∧ byteLength.erase = byteLengthTyped.toR ∧
      (∀ path, byteLength.mode (0 :: path) = true) := by
  have h := orderNamed_length_infer_eval (Γ := unaryΓ indexedBytesTy) (T := T) (R := R) C
    (funs := []) (a := .name "x") (da := unaryLocal _) (n := 2)
    rfl (.existing (.name "x")) rfl rfl rfl (fun _ => true) false
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1⟩
example : (Typed.inferN 4 (unaryΓ indexedBytesTy)
    (.exp (.member (.ident "x") "length") (Decode.num 1))).isSome = true := rfl
example (G : Glob (unaryΓ indexedBytesTy).env) (F : Fr) (state : Source.St (unaryΓ indexedBytesTy).env) :
    (byteLength.eval G F 2).run (.cons (.fixedBytes [7, 9] rfl) .nil, state) =
      (.ok (.val (intWrap IntTy.u8 2)), (.cons (.fixedBytes [7, 9] rfl) .nil, state)) := rfl
example (G : Glob (unaryΓ indexedBytesTy).env) (F : Fr) : byteLength.eval G F 1 = EM.halt .timeout := rfl
example : Typed.inferN 3 (unaryΓ indexedBytesTy) (.member (.ident "x") "balance") = none := rfl
example : Typed.inferN 3 (unaryΓ (.string .memory)) (.member (.ident "x") "length") = none := rfl

private def addressBalanceTyped : Typed (unaryΓ (.address false))
    (.member (.ident "x") "balance") (.int IntTy.u256) := .balance (unaryLocal _)
private def addressBalance : Decode.AnnotatedExpr.Expr (unaryΓ (.address false)).env
    (unaryΓ (.address false)).tys (.int IntTy.u256) :=
  ⟨.balance (unaryLocal (.address false)).toR, Decode.AnnotatedExpr.Mode.node true (fun _ _ => false)⟩

example (C : Contract) (T : Decode.Tables) (R : Registry) :
    Typed.inferN 3 (unaryΓ (.address false)) (.member (.ident "x") "balance") =
      some ⟨.int IntTy.u256, addressBalanceTyped⟩ ∧ addressBalance.erase = addressBalanceTyped.toR ∧
      (∀ path, addressBalance.mode (0 :: path) = false) := by
  have h := orderNamed_balance_infer_eval (Γ := unaryΓ (.address false)) (T := T) (R := R) C
    (funs := []) (a := .name "x") (da := unaryLocal _) (n := 2)
    rfl (.existing (.name "x")) rfl rfl (fun _ => false) true
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1⟩
-- Both real balance branches are checked for every account state and ledger function.
example (G : Glob (unaryΓ (.address false)).env) (F : Fr)
    (state : Source.St (unaryΓ (.address false)).env) (x : Solidity.Roadmap.Address) :
    let w := match (state.ex.world.accounts x).code with
      | some _ => Source.Monetary.wordView (state.ex.world.accounts x).balance
      | none => G.fixed.ledger G.balance0 state.events x
    (addressBalance.eval G F 2).run (.cons (.address x) .nil, state) =
      (.ok (.val (intWrap IntTy.u256 w.val)), (.cons (.address x) .nil, state)) := rfl
example : Typed.inferN 3 (unaryΓ (.address true)) (.member (.ident "x") "length") = none := rfl

private def memberΓ (l : DataLoc) : Source.Ctx :=
  { Γ with
    env := (Syn.unit (.cons (.topPart (.struct "S" (.structMember (.elem .bool) "a") .nil)) .nil)).env
    locals := [("x", .struct l ⟨none, "S"⟩)] }
private def memberLocal (l : DataLoc) : Typed (memberΓ l) (.ident "x") (.struct l ⟨none, "S"⟩) :=
  ((Typed.inferN 2 (memberΓ l) (.ident "x")).get (by rfl)).2
private def memberTyped (l : DataLoc) : Typed (memberΓ l) (.member (.ident "x") "a") .bool :=
  .member (memberLocal l) (by rfl)
private def memberBuilt (l : DataLoc) : Decode.AnnotatedExpr.Expr (memberΓ l).env (memberΓ l).tys .bool :=
  ⟨.member (memberLocal l).toR 0 (Env.fieldTy?_of_fieldAt (show (memberΓ l).env.fieldAt ⟨none, "S"⟩ l "a" = some (0, .bool) from rfl)),
    Decode.AnnotatedExpr.Mode.node false (fun _ _ => true)⟩

-- Field selection uses the actual table at every admitted data location.
example (C : Contract) (T : Decode.Tables) (R : Registry) (l : DataLoc) :
    Typed.inferN 3 (memberΓ l) (.member (.ident "x") "a") = some ⟨.bool, memberTyped l⟩ ∧
      (memberBuilt l).erase = (memberTyped l).toR ∧
      (∀ path, (memberBuilt l).mode (0 :: path) = true) := by
  have h := orderNamed_member_infer_eval (Γ := memberΓ l) (T := T) (R := R) C
    (funs := []) (a := .name "x") (f := "a") (da := memberLocal l) (n := 2)
    rfl (.existing (.name "x")) rfl rfl rfl (fun _ => true) false
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1⟩
example : Typed.inferN 3 (memberΓ .memory) (.member (.ident "x") "missing") = none := rfl
-- Successful field inference does not suppress the existing calldata runtime refusal.
example (G : Glob (memberΓ .calldata).env) (F : Fr) (state : Source.St (memberΓ .calldata).env) :
    ((memberBuilt .calldata).eval G F 2).run (.cons (.cdRef (τ := .struct .calldata ⟨none, "S"⟩) (by rfl) 0 1) .nil, state) =
      (.error (.stuck "member of calldata"), (.cons (.cdRef (τ := .struct .calldata ⟨none, "S"⟩) (by rfl) 0 1) .nil, state)) := rfl
example (G : Glob (memberΓ .calldata).env) (F : Fr) :
    (memberBuilt .calldata).eval G F 2 none false = EM.halt (.stuck "unsupported calldata observation") := rfl

-- A magic namespace need not typecheck as a child: its parent still infers at fuel one.
example (C : Contract) (T : Decode.Tables) (R : Registry) (G : Glob Γ.env) (F : Fr) :
    ∃ dt : Typed Γ (.member (.ident "msg") "sender") (.address false),
      Typed.inferN 1 Γ (.member (.ident "msg") "sender") = some ⟨.address false, dt⟩ ∧
      Typed.inferN 0 Γ (.ident "msg") = none ∧
      (⟨dt.toR, fun _ => false⟩ : Decode.AnnotatedExpr.Expr _ _ _).at [0] = none ∧
      (⟨dt.toR, fun _ => false⟩ : Decode.AnnotatedExpr.Expr _ _ _).eval G F 1 = pure (.val (.address F.sender)) := by
  have h := orderNamed_magic_infer_eval (Γ := Γ) (T := T) (R := R) C
    (funs := []) (a := .name "msg") (g := "msg") (m := "sender") (b := .msg) (n := 0)
    rfl (.existing (.name "msg")) rfl rfl rfl rfl (fun _ => false)
  exact ⟨_, h.2.2.1, rfl, h.2.2.2.2.1, rfl⟩
example : Typed.inferN 3 {Γ with msgValue := false} (.member (.ident "msg") "value") = none := rfl
example : Typed.inferN 3 Γ (.member (.ident "block") "number") = none := rfl
private def shadowedMsgΓ : Source.Ctx := {Γ with locals := [("msg", indexedBytesTy)]}
example : Typed.inferN 3 shadowedMsgΓ (.member (.ident "msg") "sender") = none := rfl
example : (Typed.inferN 3 shadowedMsgΓ (.member (.ident "msg") "length")).isSome = true := rfl

private def tupleWritesSource : Syn .expr :=
  .tuple (.some (.assign .assign (.ident "x") (Decode.num 1)))
    (.cons (.some (.assign .assign (.ident "x") (Decode.num 2))) (.cons (.some (.ident "x")) .nil))
private def tupleWritesSlots : TypedSlots normalizedCompoundΓ
    (.cons (.some (.assign .assign (.ident "x") (Decode.num 2))) (.cons (.some (.ident "x")) .nil))
    [.int IntTy.u8, .int IntTy.u8] := .cons writeTwo (.cons (unaryLocal _) .nil)
private def tupleWritesTyped : Typed normalizedCompoundΓ tupleWritesSource
    (.tuple [.int IntTy.u8, .int IntTy.u8, .int IntTy.u8]) :=
  .tuple writeOne tupleWritesSlots (by decide)
private def tupleWritesRest := Decode.AnnotatedExpr.Args.cons
  ((⟨writeTwo.toR, fun _ => false⟩ : Decode.AnnotatedExpr.Expr _ _ _).convert false mobile_conv)
  (Decode.AnnotatedExpr.Args.cons
    ((⟨(unaryLocal (.int IntTy.u8)).toR, fun _ => true⟩ : Decode.AnnotatedExpr.Expr _ _ _).convert false mobile_conv)
    Decode.AnnotatedExpr.Args.nil)
private def tupleWrites : Decode.AnnotatedExpr.Expr normalizedCompoundΓ.env normalizedCompoundΓ.tys
    (.tuple [.int IntTy.u8, .int IntTy.u8, .int IntTy.u8]) :=
  let values := Decode.AnnotatedExpr.Args.cons
    ((⟨writeOne.toR, fun _ => true⟩ : Decode.AnnotatedExpr.Expr _ _ _).convert false mobile_conv) tupleWritesRest
  ⟨.tuple values.term, Decode.AnnotatedExpr.Mode.node false (fun _ => values.mode)⟩

-- The actual tail helper consumes fuel for each slot, retaining inserted mobile conversions.
example (C : Contract) (T : Decode.Tables) (R : Registry) :
    Typed.inferN 4 normalizedCompoundΓ tupleWritesSource = some ⟨_, tupleWritesTyped⟩ ∧
      tupleWrites.erase = tupleWritesTyped.toR ∧
      (∀ path, tupleWrites.mode (0 :: 0 :: 0 :: path) = true) ∧
      (∀ path, tupleWrites.mode (0 :: 1 :: path) = tupleWritesRest.mode path) := by
  have slots : TypedSlots.inferN 3 normalizedCompoundΓ
      (.cons (.some (.assign .assign (.ident "x") (Decode.num 2))) (.cons (.some (.ident "x")) .nil)) =
        some ⟨_, tupleWritesSlots⟩ := inferN_slots_cons rfl (inferN_slots_cons rfl rfl)
  have h := orderNamed_tuple_infer_eval (Γ := normalizedCompoundΓ) (T := T) (R := R) C
    (funs := []) (args := [.assign (.name "x") (.num 1), .assign (.name "x") (.num 2), .name "x"])
    [(.name "x", .ident "x")] (da := writeOne) (ds := tupleWritesSlots) (n := 3) rfl
    (.assign (.existing (.name "x")) (.existing (.num 1)))
    (.assign (.existing (.name "x")) (.existing (.num 2)))
    (by
      intro i
      cases i with
      | mk i hi =>
        have hz : i = 0 := by simp only [List.length_cons, List.length_nil] at hi; omega
        subst i
        exact .existing (.name "x"))
    rfl slots (fun _ => true) tupleWritesRest.mode false
  exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1⟩

-- Tuples always traverse forward, including under the legacy pipeline.
example (G : Glob normalizedCompoundΓ.env) (F : Fr) (state : Source.St normalizedCompoundΓ.env) :
    (tupleWrites.eval G F 8).run (.cons (intWrap IntTy.u8 3) .nil, state) =
      (.ok (.tuple (.cons (.val (intWrap IntTy.u8 1))
        (.cons (.val (intWrap IntTy.u8 2)) (.cons (.val (intWrap IntTy.u8 2)) .nil)))),
        (.cons (intWrap IntTy.u8 2) .nil, state)) := rfl
example (G : Glob normalizedCompoundΓ.env) (F : Fr) : tupleWrites.eval G F 1 = EM.halt .timeout := rfl
-- Rational components become actual mobile integer slots, not rational runtime slots.
example : (Typed.inferN 3 Γ (.tuple (.some (Decode.num 1)) (.cons (.some (.lit (.bool true))) .nil))).map Sigma.fst =
    some (.tuple [.int IntTy.u8, .bool]) := rfl
example : TypedSlots.inferN 0 Γ .nil = none := rfl
example : TypedSlots.inferN 3 Γ (.cons .none .nil) = none := rfl
example (C : Contract) [FreshNames] (rc : ElabRec C) (args : List RawExpr) :
    hoistWith C rc (.tuple args) = throw "a tuple is the right-hand side of a tuple assignment or of a `return`" := rfl

private def modularBuiltin : ModOp → Builtin | .addmod => .addmod | .mulmod => .mulmod
private def modularFeature : ModOp → String | .addmod => "addmodBuiltin" | .mulmod => "mulmodBuiltin"
private def modularOriginal (op : ModOp) (asCall : Bool) : RawExpr :=
  if asCall then .call op.toStr [.assign (.name "x") (.num 1), .assign (.name "x") (.num 2), .name "x"]
  else .modular op (.assign (.name "x") (.num 1)) (.assign (.name "x") (.num 2)) (.name "x")
private def modularSource (op : ModOp) : Syn .expr :=
  .call (.ident op.toStr) (.positional (.cons (.assign .assign (.ident "x") (Decode.num 1))
    (.cons (.assign .assign (.ident "x") (Decode.num 2)) (.cons (.ident "x") .nil))))
private def modularWrites (op : ModOp) := Decode.AnnotatedExpr.Expr.builtin false (modularBuiltin op)
  (Decode.AnnotatedExpr.Args.cons (⟨writeOne.toR, fun _ => true⟩ : Decode.AnnotatedExpr.Expr _ _ _)
    (Decode.AnnotatedExpr.Args.cons ⟨writeTwo.toR, fun _ => false⟩
      (Decode.AnnotatedExpr.Args.cons ⟨(unaryLocal (.int IntTy.u8)).toR, fun _ => true⟩ Decode.AnnotatedExpr.Args.nil)))
  (show (modularBuiltin op).callTy normalizedCompoundΓ.isBase normalizedCompoundΓ.mapFree
    [.int IntTy.u8, .int IntTy.u8, .int IntTy.u8] = some (.int IntTy.u256) by cases op <;> rfl)

-- Both original root forms use their own actual callback fuel and selected builtin.
example (C : Contract) (T : Decode.Tables) (R : Registry) (op : ModOp) (asCall : Bool) :
    ∃ dt : Typed normalizedCompoundΓ (modularSource op) (.int IntTy.u256),
      (modularOriginal op asCall).orderNamed [] = .ok (.modular op
        (.assign (.name "x") (.num 1)) (.assign (.name "x") (.num 2)) (.name "x")) ∧
      Typed.inferN 5 normalizedCompoundΓ (modularSource op) = some ⟨.int IntTy.u256, dt⟩ ∧
      (modularWrites op).erase = dt.toR ∧
      (∀ path, (modularWrites op).mode (0 :: 1 :: 0 :: path) = false) := by
  have h := orderNamed_modular_builtin_infer_eval (Γ := normalizedCompoundΓ) (T := T) (R := R) C
    (funs := []) (original := modularOriginal op asCall) (op := op)
    (da := writeOne) (db := writeTwo) (dk := unaryLocal _) (n := 0) (bfn := modularBuiltin op) (feature := modularFeature op)
    (by cases asCall <;> cases op <;> rfl)
    (by cases asCall <;> cases op <;> rfl) (by cases asCall <;> cases op <;> rfl)
    (by cases asCall <;> cases op <;> rfl)
    (.assign (.existing (.name "x")) (.existing (.num 1)))
    (.assign (.existing (.name "x")) (.existing (.num 2))) (.existing (.name "x"))
    rfl rfl rfl (by cases op <;> rfl) (by cases op <;> rfl) (by cases op <;> rfl)
    (fun _ => true) (fun _ => false) (fun _ => true) false
  exact ⟨_, h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.2.2.2.1⟩

example (op : ModOp) (G : Glob normalizedCompoundΓ.env) (F : Fr) (state : Source.St normalizedCompoundΓ.env) :
    let last : Int := match G.pipeline with | .legacy => 1 | .viaIR => 2
    let answer : Int := match op, G.pipeline with
      | .addmod, .legacy => 0 | .addmod, .viaIR => 1 | .mulmod, .legacy => 2 | .mulmod, .viaIR => 0
    ((modularWrites op).eval G F 8).run (.cons (intWrap IntTy.u8 3) .nil, state) =
      (.ok (.val (intWrap IntTy.u256 answer)), (.cons (intWrap IntTy.u8 last) .nil, state)) := by
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩
  cases op <;> cases pipeline <;> rfl
example : Typed.inferN 5 normalizedCompoundΓ (.call (.ident "addmod")
    (.positional (.cons (.ident "x") (.cons (.ident "x") (.cons (Decode.num 0) .nil))))) = none := rfl
example : (RawExpr.call "addmod" [.num 1, .num 2, .num 3]).orderNamed
    [("addmod", {params := [], body := []})] = .ok (.call "addmod" [.num 1, .num 2, .num 3]) := rfl

-- Dynamic zero is admitted by type inference; legacy argument order still exposes its panic and writes.
example (op : ModOp) (G : Glob normalizedCompoundΓ.env) (F : Fr) (state : Source.St normalizedCompoundΓ.env)
    (legacy : G.pipeline = .legacy) :
    ((modularWrites op).eval G F 8).run (.cons (intWrap IntTy.u8 0) .nil, state) =
      (.error (.revert (panicData .divZero)), (.cons (intWrap IntTy.u8 1) .nil, state)) := by
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩
  dsimp only at legacy
  cases legacy
  cases op <;> rfl

example : Typed.inferN 3 normalizedCompoundΓ tupleWritesSource = none := rfl
example (op : ModOp) : Typed.inferN 4 normalizedCompoundΓ (modularSource op) = none := by cases op <;> rfl
example : (RawExpr.call "addmod" [.num 1, .num 2]).orderNamed [] =
    .error "addmod takes three uint arguments" := rfl

-- Positional builtins use the actual argument procedure, including its nil tick.
private def assertArgs (v : Bool) : TypedArgs Γ (.cons (.lit (.bool v)) .nil) [.bool] :=
  .cons (.bool v) .nil
private def assertBuilt (v : Bool) : Decode.AnnotatedExpr.Expr Γ.env Γ.tys (.tuple []) :=
  Decode.AnnotatedExpr.Expr.builtin false .assert ⟨(assertArgs v).toR, fun _ => true⟩ rfl

example (C : Contract) (T : Decode.Tables) (v : Bool) :
    ∃ dt : Typed Γ (.call (.ident "assert") (.positional (.cons (.lit (.bool v)) .nil))) (.tuple []),
      (RawExpr.call "assert" [.bool v]).orderNamed [] = .ok (.call "assert" [.bool v]) ∧
      Nonempty (Decode.SuccessfulExpr.Input T [] C (.call "assert" [.bool v])
        (.call (.ident "assert") (.positional (.cons (.lit (.bool v)) .nil)))) ∧
      Typed.inferN 3 Γ (.call (.ident "assert") (.positional (.cons (.lit (.bool v)) .nil))) = some ⟨.tuple [], dt⟩ ∧
      (assertBuilt v).erase = dt.toR ∧
      (∀ path, (assertBuilt v).mode (0 :: path) = true) := by
  have h := orderNamed_call_builtin_infer_eval (Γ := Γ) (T := T) (R := []) C
    (funs := []) (f := "assert") (args := [.bool v])
    [(.bool v, .lit (.bool v))] (da := assertArgs v) (n := 2) (feature := "assertBuiltin")
    rfl rfl rfl (by
      intro ⟨i, hi⟩
      have hz : i = 0 := by simp only [List.length_cons, List.length_nil] at hi; omega
      subst i
      exact .existing (.bool v))
    rfl rfl rfl rfl (fun _ => true) false
  exact ⟨_, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1⟩

example (v : Bool) (G : Glob Γ.env) (F : Fr) (state : Source.St Γ.env) :
    ((assertBuilt v).eval G F 4).run (.nil, state) =
      ((if v then .ok .unit else .error (.revert (panicData .assert))), (.nil, state)) := by
  cases v <;> rfl
example (G : Glob Γ.env) (F : Fr) (state : Source.St Γ.env) :
    ((assertBuilt true).eval G F 1).run (.nil, state) =
      (.error .timeout, (.nil, state)) := rfl
example : Typed.inferN 2 Γ (.call (.ident "assert") (.positional (.cons (.lit (.bool true)) .nil))) = none := rfl
example : Typed.inferN 3 Γ (.call (.ident "assert") (.positional (.cons (Decode.num 1) .nil))) = none := rfl

private def revertBuilt : Decode.AnnotatedExpr.Expr Γ.env Γ.tys (.tuple []) :=
  Decode.AnnotatedExpr.Expr.builtin true .revert ⟨TypedArgs.toR (.nil : TypedArgs Γ .nil []), fun _ => false⟩ rfl
example (C : Contract) (T : Decode.Tables) :
    ∃ dt : Typed Γ (.call (.ident "revert") (.positional .nil)) (.tuple []),
      (RawExpr.call "revert" []).orderNamed [] = .ok (.call "revert" []) ∧
      Typed.inferN 2 Γ (.call (.ident "revert") (.positional .nil)) = some ⟨.tuple [], dt⟩ ∧
      revertBuilt.erase = dt.toR := by
  have h := orderNamed_call_builtin_infer_eval (Γ := Γ) (T := T) (R := []) C
    (funs := []) (f := "revert") (args := []) [] (da := .nil) (n := 1) (feature := "revertBuiltin")
    rfl rfl rfl (fun i => Fin.elim0 i) rfl rfl rfl rfl (fun _ => false) true
  exact ⟨_, h.1, h.2.2.1, h.2.2.2.1⟩
example (G : Glob Γ.env) (F : Fr) (state : Source.St Γ.env) :
    (revertBuilt.eval G F 3).run (.nil, state) = (.error (.revert []), (.nil, state)) := rfl
example : Typed.inferN 1 Γ (.call (.ident "revert") (.positional .nil)) = none := rfl

-- Actual Source overload selection keeps the helper conversions and their slots.
private def positionalΓ : Source.Ctx :=
  { Γ with scope := some "C", env := (Syn.unit (.cons (.contract false "C" .none .nil
      (.cons (.function (.ident "f")
        (.cons (.param (.elem (.int false 256 (by decide))) none (some "a"))
          (.cons (.param (.elem (.int false 256 (by decide))) none (some "b")) .nil))
        (some .internal) none .nil false none .nil (.some (.block .nil))) .nil)) .nil)).env }
private def positionalTerms : Syn (.list .expr) := .cons (Decode.num 1) (.cons (Decode.num 2) .nil)
private def positionalArgs : TypedArgs positionalΓ positionalTerms [.rational (Q.ofInt 1), .rational (Q.ofInt 2)] :=
  ((TypedArgs.inferN 3 positionalΓ positionalTerms).get (by rfl)).2
private def positionalDecl : Decl := (positionalΓ.functions "f")[0]'(by decide)
private def positionalBuilt (mode : Decode.AnnotatedExpr.Mode) :
    Decode.AnnotatedExpr.Expr positionalΓ.env positionalΓ.tys (.tuple []) :=
  ⟨(CalleeSelection.typedCall positionalArgs (f := "f") (d := positionalDecl) rfl rfl).toR,
    Decode.AnnotatedExpr.Mode.node false (fun _ => mode)⟩

example (C : Contract) (T : Decode.Tables) (mode : Decode.AnnotatedExpr.Mode) :
    ∃ dt : Typed positionalΓ (.call (.ident "f") (.positional positionalTerms)) (.tuple []),
      (RawExpr.call "f" [.num 1, .num 2]).orderNamed [] = .ok (.call "f" [.num 1, .num 2]) ∧
      Typed.inferN 4 positionalΓ (.call (.ident "f") (.positional positionalTerms)) = some ⟨.tuple [], dt⟩ ∧
      (positionalBuilt mode).erase = dt.toR ∧
      (∀ path, (positionalBuilt mode).mode (0 :: path) = mode path) := by
  have h := orderNamed_call_internal_infer_eval (Γ := positionalΓ) (T := T) (R := []) C
    (funs := []) (f := "f") (args := [.num 1, .num 2]) (da := positionalArgs) (fd := positionalDecl) (n := 3)
    [(.num 1, Decode.num 1), (.num 2, Decode.num 2)] rfl rfl rfl rfl rfl
    (by
      intro ⟨i, hi⟩
      simp only [List.length_cons, List.length_nil] at hi
      rcases i with _ | i
      · exact .existing (.num 1)
      rcases i with _ | i
      · exact .existing (.num 2)
      · omega)
    rfl rfl rfl mode false
  exact ⟨_, h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
example (mode : Decode.AnnotatedExpr.Mode) :
    (positionalBuilt mode).at [0, 0] = some
      ⟨.rational (Q.ofInt 1), ⟨.const (Q.ofInt 1), mode.child 0⟩⟩ := rfl
example (G : Glob positionalΓ.env) (F : Fr) (mode : Decode.AnnotatedExpr.Mode) :
    (positionalBuilt mode).eval G F 1 = EM.halt .timeout := rfl
example (G : Glob positionalΓ.env) (F : Fr) (mode : Decode.AnnotatedExpr.Mode)
    (missing : G.prog.body (G.dispatchFn F.contract positionalDecl) = none) :
    (positionalBuilt mode).eval G F 6 = EM.halt (.stuck "function without a body") := by
  change (do
    let (r, _) ← EM.sub (L0 positionalΓ.env)
      (Source.callInternal G {F with checked := false} 5 positionalDecl
        (.cons (intWrap IntTy.u256 1) (.cons (intWrap IntTy.u256 2) .nil)) [] none true)
    pure r) = _
  rw [Source.callInternal, missing]
  rfl
example : Typed.inferN 4 {positionalΓ with locals := [("f", .bool)]}
    (.call (.ident "f") (.positional positionalTerms)) = none := rfl
example : Typed.inferN 3 positionalΓ (.call (.ident "f") (.positional positionalTerms)) = none := rfl

private def positionalStructΓ : Source.Ctx :=
  { Γ with env := (Syn.unit (.cons
      (.topPart (.struct "S" (.structMember (.elem .bool) "a") .nil)) .nil)).env }
private def positionalStructArgs : TypedArgs positionalStructΓ (.cons (.lit (.bool true)) .nil) [.bool] :=
  .cons (.bool true) .nil
private def positionalStructBuilt (mode : Decode.AnnotatedExpr.Mode) :
    Decode.AnnotatedExpr.Expr positionalStructΓ.env positionalStructΓ.tys (.struct .memory ⟨none, "S"⟩) :=
  ⟨(Typed.structNew (S := "S") (dn := ⟨none, "S"⟩) (fs := [("a", .bool)]) rfl rfl positionalStructArgs rfl).toR,
    Decode.AnnotatedExpr.Mode.node false (fun _ => mode)⟩
example (C : Contract) (T : Decode.Tables) (mode : Decode.AnnotatedExpr.Mode) :
    ∃ dt : Typed positionalStructΓ (.call (.ident "S") (.positional (.cons (.lit (.bool true)) .nil))) (.struct .memory ⟨none, "S"⟩),
      (RawExpr.call "S" [.bool true]).orderNamed [] = .ok (.call "S" [.bool true]) ∧
      Typed.inferN 3 positionalStructΓ (.call (.ident "S") (.positional (.cons (.lit (.bool true)) .nil))) = some ⟨_, dt⟩ ∧
      (∀ path, (positionalStructBuilt mode).mode (0 :: path) = mode path) := by
  have h := orderNamed_call_struct_infer_eval (Γ := positionalStructΓ) (T := T) (R := []) C
    (funs := []) (f := "S") (args := [.bool true]) (da := positionalStructArgs) (n := 2) (fs := [("a", .bool)])
    [(.bool true, .lit (.bool true))] rfl rfl rfl rfl rfl
    (by
      intro ⟨i, hi⟩
      have hz : i = 0 := by simp only [List.length_cons, List.length_nil] at hi; omega
      subst i
      exact .existing (.bool true))
    rfl rfl rfl rfl rfl mode false
  exact ⟨_, h.1, h.2.2.1, h.2.2.2.1⟩
example (mode : Decode.AnnotatedExpr.Mode) :
    (positionalStructBuilt mode).at [0, 0] = some ⟨.bool, ⟨.bool true, mode.child 0⟩⟩ := rfl
example (mode : Decode.AnnotatedExpr.Mode) (G : Glob positionalStructΓ.env) (F : Fr)
    (plan : FailureExecution.RuntimePlan) (known : Bool) :
    (positionalStructBuilt mode).eval G F 4 plan known =
      (do pure (.val (← allocRef (Data.struct (.cons (.val (.bool true)) .nil))))) := by
  cases known <;> rfl
example (mode : Decode.AnnotatedExpr.Mode) (G : Glob positionalStructΓ.env) (F : Fr) :
    (positionalStructBuilt mode).eval G F 1 = EM.halt .timeout := rfl
example : Typed.inferN 3 positionalStructΓ (.call (.ident "S") (.positional (.cons (Decode.num 0) .nil))) = none := rfl

-- A selected spelling consumes the transformed list, not the original payload.
private def aliasOriginal : List RawExpr :=
  [.call "missing" [], .call "addmod" [.num 1, .num 2, .num 3]]
private def aliasOutput : List RawExpr :=
  [.call "missing" [], .modular .addmod (.num 1) (.num 2) (.num 3)]
private def aliasEntry (source : Syn .expr) : CallSpelling :=
  ⟨"#alias", fun | [_, .modular ..] => some source | _ => none⟩

example (source : Syn .expr) : (aliasEntry source).spell aliasOriginal = none := rfl
example (source : Syn .expr) : (aliasEntry source).spell aliasOutput = some source := rfl
example : Typed.inferN 8 Γ (.call (.ident "missing") (.positional .nil)) = none := rfl
example (T : Decode.Tables) (source : Syn .expr) :
    Decode.Calls.expr T [aliasEntry source] (.call "#alias" aliasOriginal) = none := rfl

-- Neither data child is required to infer: the selected Source child is generated.
example (T : Decode.Tables) (v : Bool) :
    ∃ dt : Typed Γ (.call (.ident "assert") (.positional (.cons (.lit (.bool v)) .nil))) (.tuple []),
      (RawExpr.call "#alias" aliasOriginal).orderNamed [] = .ok (.call "#alias" aliasOutput) ∧
      ExprX T [aliasEntry (.call (.ident "assert") (.positional (.cons (.lit (.bool v)) .nil)))]
        (.call "#alias" aliasOutput) (.call (.ident "assert") (.positional (.cons (.lit (.bool v)) .nil))) ∧
      Typed.inferN 3 Γ (.call (.ident "assert") (.positional (.cons (.lit (.bool v)) .nil))) = some ⟨.tuple [], dt⟩ ∧
      (assertBuilt v).erase = dt.toR ∧
      (∀ path, (assertBuilt v).mode (0 :: path) = true) := by
  have h := orderNamed_claimed_call_builtin_infer_eval (Γ := Γ) (T := T)
    (R := [aliasEntry (.call (.ident "assert") (.positional (.cons (.lit (.bool v)) .nil)))])
    (funs := []) (f := "#alias") (args := aliasOriginal) (es := aliasOutput)
    (da := assertArgs v) (n := 2) (feature := "assertBuiltin")
    rfl rfl rfl rfl rfl rfl rfl rfl (fun _ => true) false
  exact ⟨_, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

-- Raw arity two does not identify the two Source arguments: the first payload
-- is an untypable call and the second is a different modular computation.
example (T : Decode.Tables) (mode : Decode.AnnotatedExpr.Mode) :
    ∃ dt : Typed positionalΓ (.call (.ident "f") (.positional positionalTerms)) (.tuple []),
      (RawExpr.call "#alias" aliasOriginal).orderNamed [] = .ok (.call "#alias" aliasOutput) ∧
      ExprX T [aliasEntry (.call (.ident "f") (.positional positionalTerms))]
        (.call "#alias" aliasOutput) (.call (.ident "f") (.positional positionalTerms)) ∧
      Typed.inferN 4 positionalΓ (.call (.ident "f") (.positional positionalTerms)) = some ⟨.tuple [], dt⟩ ∧
      (positionalBuilt mode).erase = dt.toR ∧
      (∀ path, (positionalBuilt mode).mode (0 :: path) = mode path) := by
  have h := orderNamed_claimed_call_internal_infer_eval (Γ := positionalΓ) (T := T)
    (R := [aliasEntry (.call (.ident "f") (.positional positionalTerms))])
    (funs := []) (f := "#alias") (args := aliasOriginal) (es := aliasOutput)
    (da := positionalArgs) (fd := positionalDecl) (n := 3)
    rfl rfl rfl rfl rfl rfl rfl mode false
  exact ⟨_, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

example (T : Decode.Tables) (mode : Decode.AnnotatedExpr.Mode) :
    ∃ dt : Typed positionalStructΓ (.call (.ident "S") (.positional (.cons (.lit (.bool true)) .nil))) (.struct .memory ⟨none, "S"⟩),
      (RawExpr.call "#alias" aliasOriginal).orderNamed [] = .ok (.call "#alias" aliasOutput) ∧
      ExprX T [aliasEntry (.call (.ident "S") (.positional (.cons (.lit (.bool true)) .nil)))]
        (.call "#alias" aliasOutput) (.call (.ident "S") (.positional (.cons (.lit (.bool true)) .nil))) ∧
      Typed.inferN 3 positionalStructΓ (.call (.ident "S") (.positional (.cons (.lit (.bool true)) .nil))) = some ⟨_, dt⟩ ∧
      (∀ path, (positionalStructBuilt mode).mode (0 :: path) = mode path) := by
  have h := orderNamed_claimed_call_struct_infer_eval (Γ := positionalStructΓ) (T := T)
    (R := [aliasEntry (.call (.ident "S") (.positional (.cons (.lit (.bool true)) .nil)))])
    (funs := []) (f := "#alias") (args := aliasOriginal) (es := aliasOutput)
    (da := positionalStructArgs) (n := 2) (fs := [("a", .bool)])
    rfl rfl rfl rfl rfl rfl rfl rfl rfl mode false
  exact ⟨_, h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

-- Leaf constructors consume actual inference, even at their minimum positive fuel.
example (T : Decode.Tables) (R : Registry) (v : Bool) :
    (RawExpr.bool v).orderNamed [] = .ok (.bool v) ∧
      ExprX T R (.bool v) (.lit (.bool v)) ∧
      Typed.inferN 1 Γ (.lit (.bool v)) = some ⟨.bool, .bool v⟩ := by
  have h := orderNamed_bool_infer_eval (Γ := Γ) (T := T) (R := R) (funs := []) v 0 (fun _ => false)
  exact ⟨h.1, h.2.1, h.2.2.1⟩
example (T : Decode.Tables) (R : Registry) :
    let k := 2 ^ 300
    ∃ dt : Typed Γ (Decode.num k) (.rational (Source.NumLit.dec k 0 0).value),
      (RawExpr.num k).orderNamed [] = .ok (.num k) ∧ ExprX T R (.num k) (Decode.num k) ∧
      Typed.inferN 1 Γ (Decode.num k) = some ⟨_, dt⟩ := by
  have h := orderNamed_num_infer_eval (Γ := Γ) (T := T) (R := R) (funs := []) (2 ^ 300) 0 (fun _ => true)
  exact ⟨_, h.1, h.2.1, h.2.2.1⟩
example (v : Bool) (G : Glob Γ.env) (F : Fr) (state : Source.St Γ.env) (known : Bool) :
    (⟨.bool v, fun _ => false⟩ : Decode.AnnotatedExpr.Expr Γ.env Γ.tys .bool).eval G F 1 none known (.nil, state) =
      (.ok (.val (.bool v)), (.nil, state)) := by cases known <;> rfl
example : Typed.inferN 0 Γ (Decode.num (2 ^ 300)) = none := rfl

private def leafLocal (τ : STy) (mode : Decode.AnnotatedExpr.Mode) :
    Decode.AnnotatedExpr.Expr (unaryΓ τ).env (unaryΓ τ).tys τ := ⟨(unaryLocal τ).toR, mode⟩
example (T : Decode.Tables) (R : Registry) (τ : STy) (mode : Decode.AnnotatedExpr.Mode) :
    ∃ dt : Typed (unaryΓ τ) (.ident "x") τ,
      (RawExpr.name "x").orderNamed [] = .ok (.name "x") ∧ ExprX T R (.name "x") (.ident "x") ∧
      Typed.inferN 1 (unaryΓ τ) (.ident "x") = some ⟨τ, dt⟩ ∧ (leafLocal τ mode).at [0] = none := by
  have h := orderNamed_local_infer_eval (Γ := unaryΓ τ) (T := T) (R := R) (funs := []) (x := "x") (n := 0) rfl rfl mode
  exact ⟨_, h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
example (v : Bool) (mode : Decode.AnnotatedExpr.Mode) (G : Glob (unaryΓ .bool).env) (F : Fr)
    (state : Source.St (unaryΓ .bool).env) (known : Bool) :
    (leafLocal .bool mode).eval G F 1 none known (.cons (.bool v) .nil, state) =
      (.ok (.val (.bool v)), (.cons (.bool v) .nil, state)) := by cases known <;> rfl
example (mode : Decode.AnnotatedExpr.Mode) (G : Glob (unaryΓ (.bytes .calldata)).env) (F : Fr) :
    (leafLocal (.bytes .calldata) mode).eval G F 1 none false =
      EM.halt (.stuck "unsupported calldata observation") := rfl
example : Typed.inferN 1 Γ (.ident "missing") = none := rfl
example : Typed.inferN 0 (unaryΓ .bool) (.ident "x") = none := rfl

private def leafFlagDecl (constant : Bool) : Decl :=
  ⟨.stateVar, "flag", some "C", false,
    .stateVar (.elem .bool) none (if constant then some .constant else none) none false "flag" .none⟩
private def leafItemsDecl : Decl :=
  ⟨.stateVar, "items", some "C", false,
    .stateVar (.array (.elem .bool) .none) none none none false "items" .none⟩
private def leafStateΓ (constant : Bool) : Source.Ctx :=
  { Γ with scope := some "C", env := (Syn.unit (.cons (.contract false "C" .none .nil
    (.cons (leafFlagDecl constant).node (.cons leafItemsDecl.node .nil))) .nil)).env }
private def leafState (constant : Bool) (mode : Decode.AnnotatedExpr.Mode) :
    Decode.AnnotatedExpr.Expr (leafStateΓ constant).env [] .bool :=
  ⟨(Typed.state (x := "flag") (d := leafFlagDecl constant) rfl rfl).toR, mode⟩
example (T : Decode.Tables) (R : Registry) (constant : Bool) (mode : Decode.AnnotatedExpr.Mode) :
    ∃ dt : Typed (leafStateΓ constant) (.ident "flag") .bool,
      (RawExpr.name "flag").orderNamed [] = .ok (.name "flag") ∧ ExprX T R (.name "flag") (.ident "flag") ∧
      Typed.inferN 1 (leafStateΓ constant) (.ident "flag") = some ⟨.bool, dt⟩ ∧ (leafState constant mode).at [0] = none := by
  have h := orderNamed_state_infer_eval (Γ := leafStateΓ constant) (T := T) (R := R)
    (funs := []) (x := "flag") (d := leafFlagDecl constant) (n := 0) rfl rfl mode
  exact ⟨_, h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
example (mode : Decode.AnnotatedExpr.Mode) (G : Glob (leafStateΓ false).env) (F : Fr)
    (plan : FailureExecution.RuntimePlan) (known : Bool) :
    (leafState false mode).eval G F 1 plan known =
      (do return .val (← readAt {F with checked := mode []} (leafFlagDecl false).path .bool)) := by
  cases known <;> rfl
private def leafItems (mode : Decode.AnnotatedExpr.Mode) :
    Decode.AnnotatedExpr.Expr (leafStateΓ false).env [] (.array .storage .bool none) :=
  ⟨(Typed.state (x := "items") (d := leafItemsDecl) rfl rfl).toR, mode⟩
example (mode : Decode.AnnotatedExpr.Mode) (G : Glob (leafStateΓ false).env) (F : Fr)
    (plan : FailureExecution.RuntimePlan) (known : Bool) :
    (leafItems mode).eval G F 1 plan known = pure (.val (.storRef rfl leafItemsDecl.path)) := by
  cases known <;> rfl
example (mode : Decode.AnnotatedExpr.Mode) (G : Glob (leafStateΓ true).env) (F : Fr) (fuel : Nat)
    (missing : G.prog.consts (leafFlagDecl true) = none) (known : Bool) :
    (leafState true mode).eval G F (fuel + 1) none known = EM.halt (.stuck "constant without a value") := by
  change Source.withLibraryCalldata known .bool
    (Source.evalE G {F with checked := mode []} (fuel + 1) (.state (leafFlagDecl true) rfl) none known) = _
  rw [Source.evalE, missing]
  cases known <;> rfl
example (v : Bool) (mode : Decode.AnnotatedExpr.Mode) (G : Glob (leafStateΓ true).env) (F : Fr)
    (known : Bool) :
    let init : Source.RInit (leafStateΓ true).env := ⟨leafFlagDecl true, .bool, rfl, .bool v⟩
    let global := {G with prog := {G.prog with consts := fun _ => some init}}
    (leafState true mode).eval global F 2 none known = pure (.val (.bool v)) := by
  cases known <;> rfl
example (mode : Decode.AnnotatedExpr.Mode) (G : Glob (leafStateΓ true).env) (F : Fr) :
    (leafState true mode).eval G F 0 = EM.halt .timeout := rfl

private def leafThis (mode : Decode.AnnotatedExpr.Mode) :
    Decode.AnnotatedExpr.Expr (leafStateΓ false).env [] (.contract ⟨none, "C"⟩) :=
  ⟨(Typed.this (Γ := leafStateΓ false) rfl rfl).toR, mode⟩
example (T : Decode.Tables) (R : Registry) (mode : Decode.AnnotatedExpr.Mode) :
    ∃ dt : Typed (leafStateΓ false) (.ident "this") (.contract ⟨none, "C"⟩),
      (RawExpr.name "this").orderNamed [] = .ok (.name "this") ∧
      ExprX T R (.name "this") (.ident "this") ∧
      Typed.inferN 1 (leafStateΓ false) (.ident "this") = some ⟨_, dt⟩ ∧ (leafThis mode).at [0] = none := by
  have h := orderNamed_this_infer_eval (Γ := leafStateΓ false) (T := T) (R := R) (funs := []) (n := 0) rfl rfl mode
  exact ⟨_, h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
example (mode : Decode.AnnotatedExpr.Mode) (G : Glob (leafStateΓ false).env) (F : Fr) (known : Bool) :
    (leafThis mode).eval G F 1 none known = pure (.val (.contract F.this)) := by cases known <;> rfl
example : Typed.inferN 1 Γ (.ident "this") = none := rfl
example : (Typed.inferN 1 ((leafStateΓ false).push "this" .bool) (.ident "this")).map Sigma.fst = some .bool := rfl

-- A non-v1 table may spell any environment key as a supported magic leaf.
private def leafEnvTables (T : Decode.Tables) : Decode.Tables :=
  {T with env := fun _ => some (.member (.ident "msg") "sender")}
example (T : Decode.Tables) (R : Registry) (k : EnvKey) (mode : Decode.AnnotatedExpr.Mode) :
    ∃ dt : Typed Γ (.member (.ident "msg") "sender") (.address false),
      (RawExpr.env k).orderNamed [] = .ok (.env k) ∧ ExprX (leafEnvTables T) R (.env k) (.member (.ident "msg") "sender") ∧
      Typed.inferN 1 Γ (.member (.ident "msg") "sender") = some ⟨.address false, dt⟩ ∧
      (⟨dt.toR, mode⟩ : Decode.AnnotatedExpr.Expr Γ.env Γ.tys (.address false)).at [0] = none := by
  have h := orderNamed_env_magic_infer_eval (Γ := Γ) (T := leafEnvTables T) (R := R)
    (funs := []) (k := k) (n := 0) (feature := "msgSender") rfl rfl rfl rfl rfl mode
  exact ⟨_, h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
example (mode : Decode.AnnotatedExpr.Mode) (G : Glob Γ.env) (F : Fr) (known : Bool) :
    (⟨.magic .msg "sender" rfl, mode⟩ : Decode.AnnotatedExpr.Expr Γ.env Γ.tys (.address false)).eval G F 1 none known =
      pure (.val (.address F.sender)) := by cases known <;> rfl
example : Decode.env .msgSender = none := rfl
example : Typed.inferN 1 {Γ with msgValue := false} (.member (.ident "msg") "value") = none := rfl
example : Typed.inferN 1 Γ (.member (.ident "block") "number") = none := rfl

-- Self spellings keep their real Source nodes and accept arbitrary table keys.
private def selfEnvTables (T : Decode.Tables) (balance : Bool) : Decode.Tables :=
  {T with env := fun _ => some (if balance then Decode.thisBalance else Decode.thisAddress)}
private def selfAddressExpr (mode : Decode.AnnotatedExpr.Mode) :
    Decode.AnnotatedExpr.Expr (leafStateΓ false).env [] (.address false) :=
  ⟨(Version.Self.typedAddress (leafStateΓ false) rfl rfl).toR, mode⟩
private def selfBalanceExpr (mode : Decode.AnnotatedExpr.Mode) :
    Decode.AnnotatedExpr.Expr (leafStateΓ false).env [] (.int IntTy.u256) :=
  ⟨(Version.Self.typedBalance (leafStateΓ false) rfl rfl).toR, mode⟩

example (T : Decode.Tables) (R : Registry) (k : EnvKey) (mode : Decode.AnnotatedExpr.Mode) :
    ∃ dt : Typed (leafStateΓ false) Decode.thisAddress (.address false),
      (RawExpr.env k).orderNamed [] = .ok (.env k) ∧
      ExprX (selfEnvTables T false) R (.env k) Decode.thisAddress ∧
      Typed.inferN 2 (leafStateΓ false) Decode.thisAddress = some ⟨.address false, dt⟩ ∧
      (selfAddressExpr mode).at [0] = some ⟨.contract ⟨none, "C"⟩, ⟨.this "C", mode.child 0⟩⟩ := by
  have h := orderNamed_env_selfAddress_infer_eval (Γ := leafStateΓ false) (T := selfEnvTables T false) (R := R)
    (funs := []) (k := k) (n := 0) rfl rfl rfl mode
  exact ⟨_, h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
example (T : Decode.Tables) (R : Registry) (k : EnvKey) (mode : Decode.AnnotatedExpr.Mode) :
    ∃ dt : Typed (leafStateΓ false) Decode.thisBalance (.int IntTy.u256),
      (RawExpr.env k).orderNamed [] = .ok (.env k) ∧
      ExprX (selfEnvTables T true) R (.env k) Decode.thisBalance ∧
      Typed.inferN 3 (leafStateΓ false) Decode.thisBalance = some ⟨.int IntTy.u256, dt⟩ ∧
      (selfBalanceExpr mode).at [0] = some ⟨.address false, ⟨(Version.Self.typedAddress (leafStateΓ false) rfl rfl).toR, mode.child 0⟩⟩ ∧
      (selfBalanceExpr mode).at [0, 0] = some ⟨.contract ⟨none, "C"⟩, ⟨.this "C", fun path => mode (0 :: 0 :: path)⟩⟩ := by
  have h := orderNamed_env_selfBalance_infer_eval (Γ := leafStateΓ false) (T := selfEnvTables T true) (R := R)
    (funs := []) (k := k) (n := 0) rfl rfl rfl mode
  exact ⟨_, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩

example (mode : Decode.AnnotatedExpr.Mode) (G : Glob (leafStateΓ false).env) (F : Fr)
    (plan : FailureExecution.RuntimePlan) (known : Bool) (fuel : Nat)
    (state : Source.St (leafStateΓ false).env) :
    (selfAddressExpr mode).eval G F (fuel + 2) plan known (.nil, state) =
      (.ok (.val (.address F.this)), (.nil, state)) := by cases known <;> rfl
example (mode : Decode.AnnotatedExpr.Mode) (G : Glob (leafStateΓ false).env) (F : Fr)
    (plan : FailureExecution.RuntimePlan) (known : Bool) (fuel : Nat)
    (state : Source.St (leafStateΓ false).env) :
    let balance := match (state.ex.world.accounts F.this).code with
      | some _ => Source.Monetary.wordView (state.ex.world.accounts F.this).balance
      | none => G.fixed.ledger G.balance0 state.events F.this
    (selfBalanceExpr mode).eval G F (fuel + 3) plan known (.nil, state) =
      (.ok (.val (intWrap IntTy.u256 balance.val)), (.nil, state)) := by cases known <;> rfl
example (mode : Decode.AnnotatedExpr.Mode) (G : Glob (leafStateΓ false).env) (F : Fr) :
    (selfAddressExpr mode).eval G F 1 = EM.halt .timeout := rfl
example (mode : Decode.AnnotatedExpr.Mode) (G : Glob (leafStateΓ false).env) (F : Fr) :
    (selfBalanceExpr mode).eval G F 2 = EM.halt .timeout := rfl
example : Typed.inferN 1 (leafStateΓ false) Decode.thisAddress = none := rfl
example : Typed.inferN 2 (leafStateΓ false) Decode.thisBalance = none := rfl
example : Typed.inferN 2 Γ Decode.thisAddress = none := rfl
example : Typed.inferN 3 ((leafStateΓ false).push "this" .bool) Decode.thisBalance = none := rfl
example : Decode.env .selfAddress = none ∧ Decode.env .selfBalance = none := ⟨rfl, rfl⟩

-- All five landed self-aware table entries really infer at the common horizon.
example (k : EnvKey) :
    ∃ source, Decode.tablesT.env k = some source ∧
      (Typed.inferN 3 (leafStateΓ false) source).isSome = true := by
  cases k <;> exact ⟨_, rfl, rfl⟩

-- A written state leaf is not a zero-cost initializer: its closed body still needs fuel.
example (v : Bool) (mode : Decode.AnnotatedExpr.Mode) (G : Glob (leafStateΓ true).env) (F : Fr)
    (known : Bool) :
    let init : Source.RInit (leafStateΓ true).env := ⟨leafFlagDecl true, .bool, rfl, .bool v⟩
    let global := {G with prog := {G.prog with consts := fun _ => some init}}
    (leafState true mode).eval global F 1 none known = EM.halt .timeout := by
  cases known <;> rfl

-- Named contract/enum casts have argument-list inference ticks but no runtime Args node.
private def namedCastΓ : Source.Ctx :=
  { Γ with
    scope := some "C"
    locals := [("addr", .address false), ("index", .int IntTy.u8)]
    env := (Syn.unit (.cons (.contract false "C" .none .nil
      (.cons (.enum "Tag" "A" ["B"]) .nil)) .nil)).env }
private def namedAddress : Typed namedCastΓ (.ident "addr") (.address false) := .loc rfl rfl
private def namedIndex : Typed namedCastΓ (.ident "index") (.int IntTy.u8) := .loc rfl rfl
private def contractCast (mode : Decode.AnnotatedExpr.Mode) :
    Decode.AnnotatedExpr.Expr namedCastΓ.env namedCastΓ.tys (.contract ⟨none, "C"⟩) :=
  ⟨(Typed.convUser (Γ := namedCastΓ) (n := "C") rfl namedAddress rfl).toR,
    Decode.AnnotatedExpr.Mode.node false (fun _ => mode)⟩
private def enumCast (mode : Decode.AnnotatedExpr.Mode) :
    Decode.AnnotatedExpr.Expr namedCastΓ.env namedCastΓ.tys (.enum ⟨some "C", "Tag"⟩) :=
  ⟨(Typed.convUser (Γ := namedCastΓ) (n := "Tag") rfl namedIndex rfl).toR,
    Decode.AnnotatedExpr.Mode.node true (fun _ => mode)⟩

example (C : Contract) (T : Decode.Tables) (mode : Decode.AnnotatedExpr.Mode) :
    ∃ dt : Typed namedCastΓ (.call (.ident "C") (.positional (.cons (.ident "addr") .nil))) (.contract ⟨none, "C"⟩),
      (RawExpr.call "C" [.name "addr"]).orderNamed [] = .ok (.call "C" [.name "addr"]) ∧
      Nonempty (Decode.SuccessfulExpr.Input T [] C (.call "C" [.name "addr"])
        (.call (.ident "C") (.positional (.cons (.ident "addr") .nil)))) ∧
      Typed.inferN 3 namedCastΓ (.call (.ident "C") (.positional (.cons (.ident "addr") .nil))) = some ⟨_, dt⟩ ∧
      (contractCast mode).erase = dt.toR ∧
      (contractCast mode).at [0] = some ⟨.address false, ⟨namedAddress.toR, mode⟩⟩ := by
  have h := orderNamed_call_convUser_infer_eval (Γ := namedCastΓ) (T := T) (R := []) C
    (funs := []) (f := "C") (a := .name "addr") (dx := namedAddress) (n := 0)
    rfl rfl rfl (.existing (.name "addr")) rfl rfl rfl mode false
  exact ⟨_, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2.1⟩
example (C : Contract) (T : Decode.Tables) (mode : Decode.AnnotatedExpr.Mode) :
    ∃ dt : Typed namedCastΓ (.call (.ident "Tag") (.positional (.cons (.ident "index") .nil))) (.enum ⟨some "C", "Tag"⟩),
      (RawExpr.call "Tag" [.name "index"]).orderNamed [] = .ok (.call "Tag" [.name "index"]) ∧
      Typed.inferN 3 namedCastΓ (.call (.ident "Tag") (.positional (.cons (.ident "index") .nil))) = some ⟨_, dt⟩ ∧
      (enumCast mode).erase = dt.toR := by
  have h := orderNamed_call_convUser_infer_eval (Γ := namedCastΓ) (T := T) (R := []) C
    (funs := []) (f := "Tag") (a := .name "index") (dx := namedIndex) (n := 0)
    rfl rfl rfl (.existing (.name "index")) rfl rfl rfl mode true
  exact ⟨_, h.1, h.2.2.1, h.2.2.2.1⟩

private def namedCastEntry : CallSpelling :=
  ⟨"#cast", fun _ => some (.call (.ident "Tag") (.positional (.cons (.ident "index") .nil)))⟩
example (T : Decode.Tables) (mode : Decode.AnnotatedExpr.Mode) :
    ∃ dt : Typed namedCastΓ (.call (.ident "Tag") (.positional (.cons (.ident "index") .nil))) (.enum ⟨some "C", "Tag"⟩),
      (RawExpr.call "#cast" [.call "missing" [], .bool true]).orderNamed [] =
        .ok (.call "#cast" [.call "missing" [], .bool true]) ∧
      ExprX T [namedCastEntry] (.call "#cast" [.call "missing" [], .bool true])
        (.call (.ident "Tag") (.positional (.cons (.ident "index") .nil))) ∧
      Typed.inferN 3 namedCastΓ (.call (.ident "Tag") (.positional (.cons (.ident "index") .nil))) = some ⟨_, dt⟩ ∧
      (enumCast mode).erase = dt.toR := by
  have h := orderNamed_claimed_call_convUser_infer_eval (Γ := namedCastΓ) (T := T) (R := [namedCastEntry])
    (funs := []) (f := "#cast") (args := [.call "missing" [], .bool true]) (dx := namedIndex) (n := 0)
    rfl rfl rfl rfl rfl rfl rfl mode true
  exact ⟨_, h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

example (mode : Decode.AnnotatedExpr.Mode) (G : Glob namedCastΓ.env) (F : Fr)
    (address : Roadmap.Address) (index : Source.Val namedCastΓ.env.layout (.int IntTy.u8))
    (state : Source.St namedCastΓ.env) (known : Bool) :
    (contractCast mode).eval G F 2 none known (.cons (.address address) (.cons index .nil), state) =
      (.ok (.val (.contract address)), (.cons (.address address) (.cons index .nil), state)) := by
  cases known <;> rfl
example (mode : Decode.AnnotatedExpr.Mode) (G : Glob namedCastΓ.env) (F : Fr)
    (address : Roadmap.Address) (state : Source.St namedCastΓ.env) (known : Bool) :
    (enumCast mode).eval G F 2 none known (.cons (.address address) (.cons (intWrap IntTy.u8 1) .nil), state) =
      (.ok (.val (.enum ⟨1, by decide⟩)), (.cons (.address address) (.cons (intWrap IntTy.u8 1) .nil), state)) := by
  cases known <;> rfl
example (mode : Decode.AnnotatedExpr.Mode) (G : Glob namedCastΓ.env) (F : Fr)
    (address : Roadmap.Address) (state : Source.St namedCastΓ.env) (known : Bool) :
    (enumCast mode).eval G F 2 none known (.cons (.address address) (.cons (intWrap IntTy.u8 2) .nil), state) =
      (.error (.revert (panicData .enumConv)), (.cons (.address address) (.cons (intWrap IntTy.u8 2) .nil), state)) := by
  cases known <;> rfl
example (mode : Decode.AnnotatedExpr.Mode) (G : Glob namedCastΓ.env) (F : Fr) :
    (contractCast mode).eval G F 1 = EM.halt .timeout := rfl
example : Typed.inferN 2 namedCastΓ (.call (.ident "C") (.positional (.cons (.ident "addr") .nil))) = none := rfl
example : Typed.inferN 3 namedCastΓ (.call (.ident "C") (.positional (.cons (.lit (.bool true)) .nil))) = none := rfl
example : Typed.inferN 3 namedCastΓ (.call (.ident "C") (.positional .nil)) = none := rfl
example : Typed.inferN 3 (namedCastΓ.push "C" .bool)
    (.call (.ident "C") (.positional (.cons (.ident "addr") .nil))) = none := rfl
example : (Typed.inferN 3 namedCastΓ (.call (.ident "Tag") (.positional (.cons (Decode.num 2) .nil)))).isSome = true := rfl

-- Raw rational denominators are nonzero on success, but may be negative.
example : (RawExpr.binop .div (.num 2) (.unop .neg (.num 1))).constRat? = some (2, -1) := rfl
example : (-1 : Int) ≠ 0 :=
  constRat_den_ne_zero (.binop .div (.num 2) (.unop .neg (.num 1))) rfl
example : (RawExpr.binop .div (.num 2) (.unop .neg (.num 1))).foldConst = .ok (.unop .neg (.num 2)) := rfl
example : (RawExpr.binop .div (.num 1) (.num 2)).constRat? = some (1, 2) := rfl
example : (2 : Int) ≠ 0 := constRat_den_ne_zero (.binop .div (.num 1) (.num 2)) rfl
-- A zero divisor is not a successful rational receipt: folding preserves it.
example : (RawExpr.binop .div (.num 1) (.num 0)).constRat? = none := rfl
example : (RawExpr.binop .div (.num 1) (.num 0)).foldConst = .ok (.binop .div (.num 1) (.num 0)) := rfl

-- One actual whole fold uses add/sub/mul/div, negative denominators and fractional children.
private def rationalHalfRaw : RawExpr := .binop .div (.num 1) (.num 2)
private def rationalHalfSource : Syn .expr := .mulDivMod .div (Decode.num 1) (Decode.num 2)
private theorem rationalHalfSpelling (T : Decode.Tables) (R : Registry) :
    ExprX T R rationalHalfRaw rationalHalfSource := .binop rfl (.num 1) (.num 2) rfl
private def rationalMixedRaw : RawExpr :=
  .binop .mul (.binop .add rationalHalfRaw rationalHalfRaw)
    (.binop .sub (.binop .div (.num 6) (.unop .neg (.num 3))) (.num 1))
private def rationalMixedSource : Syn .expr :=
  .mulDivMod .mul (.addSub .add rationalHalfSource rationalHalfSource)
    (.addSub .sub (.mulDivMod .div (Decode.num 6) (.unaryPrefix .neg (Decode.num 3))) (Decode.num 1))
private theorem rationalMixedSpelling (T : Decode.Tables) (R : Registry) :
    ExprX T R rationalMixedRaw rationalMixedSource :=
  .binop rfl (.binop rfl (rationalHalfSpelling T R) (rationalHalfSpelling T R) rfl)
    (.binop rfl (.binop rfl (.num 6) (.neg (.num 3)) rfl) (.num 1) rfl) rfl

example (T : Decode.Tables) (R : Registry) :
    ∃ k : Int, Q.ofInt (-3) = Q.ofInt k ∧
      (RawExpr.unop .neg (.num 3)) = if k < 0 then .unop .neg (.num k.natAbs) else .num k.toNat := by
  exact (foldConst_source_value (rationalMixedSpelling T R) rfl rfl).resolve_left (by intro h; cases h)
example (T : Decode.Tables) (R : Registry) :
    (Q.ofInt (-3)).num * (-12) = 36 * ((Q.ofInt (-3)).den : Int) := by
  exact constRat_source_cross (rationalMixedSpelling T R) rfl rfl
example (T : Decode.Tables) (R : Registry) : Nat.gcd (Q.ofInt (-3)).num.natAbs (Q.ofInt (-3)).den = 1 :=
  constRat_source_coprime (rationalMixedSpelling T R) rfl rfl

-- The actual Source procedure collapses the whole expression before child inference.
example (T : Decode.Tables) (R : Registry) (ctx : Source.Ctx) :
    ∃ d : Typed ctx rationalMixedSource (.rational (Q.ofInt (-3))),
      Typed.inferN 1 ctx rationalMixedSource = some ⟨.rational (Q.ofInt (-3)), d⟩ ∧
      d.toR = .const (Q.ofInt (-3)) ∧
      (∀ (mode : Decode.AnnotatedExpr.Mode) (G : Glob ctx.env) (F : Fr) (n : Nat)
        (plan : FailureExecution.RuntimePlan) (known : Bool),
        (Decode.AnnotatedExpr.Expr.mk d.toR mode).eval G F (n + 1) plan known = pure (.const (Q.ofInt (-3)))) := by
  obtain ⟨d, infer, resolved, eval⟩ :=
    constRat_source_infer_eval (Γ := ctx) (rationalMixedSpelling T R) rfl rfl
  exact ⟨d, infer 0, resolved, eval⟩
example (ctx : Source.Ctx) : Typed.inferN 0 ctx rationalHalfSource = none := rfl

private def rationalMixedTyped : Typed Γ rationalMixedSource (.rational (Q.ofInt (-3))) := .const rfl rfl rfl
private def rationalFoldedTyped : Typed Γ (.unaryPrefix .neg (Decode.num 3)) (.rational (Q.ofInt (-3))) := .const rfl rfl rfl
example (original folded : Decode.AnnotatedExpr.Mode) (G : Glob Γ.env) (F : Fr) (n : Nat)
    (plan : FailureExecution.RuntimePlan) (known : Bool) :
    (Decode.AnnotatedExpr.Expr.mk rationalMixedTyped.toR original).eval G F (n + 1) plan known =
      (Decode.AnnotatedExpr.Expr.mk rationalFoldedTyped.toR folded).eval G F (n + 1) plan known := by
  cases known <;> rfl
example (mode : Decode.AnnotatedExpr.Mode) :
    (Decode.AnnotatedExpr.Expr.mk rationalMixedTyped.toR mode).at [0] = none := rfl
example (mode : Decode.AnnotatedExpr.Mode) (G : Glob Γ.env) (F : Fr) :
    (Decode.AnnotatedExpr.Expr.mk rationalMixedTyped.toR mode).eval G F 0 = EM.halt .timeout := rfl

-- Source constant success does not make a fractional whole integral.
example : rationalHalfSource.const = some (⟨1, 2, by decide⟩ : Q) := rfl
example : rationalHalfRaw.foldConst = .error "a non-integral rational constant" := rfl
example : (Syn.mulDivMod .div (Decode.num 1) (Decode.num 0)).const = none := rfl
example : Typed.inferN 3 Γ (.mulDivMod .div (Decode.num 1) (Decode.num 0)) = none := rfl

-- A registered spelling may ignore wrapping/data children and denote a fraction.
-- Its successful unchanged fold must not be forced into the integer branch.
private def rationalFractionEntry : CallSpelling where
  name := "#fraction"
  spell _ := some rationalHalfSource
private def rationalOpaqueRaw : RawExpr :=
  .call "#fraction" [.call "missing" [], .binop .addW (.num 255) (.num 1)]
example (T : Decode.Tables) {out : RawExpr} (run : rationalOpaqueRaw.foldConst = .ok out) :
    out = rationalOpaqueRaw := by
  have spelling : ExprX T [rationalFractionEntry] rationalOpaqueRaw rationalHalfSource := .claimed rfl rfl
  rcases foldConst_source_value spelling (q := (⟨1, 2, by decide⟩ : Q)) rfl run with unchanged | ⟨k, equal, _⟩
  · exact unchanged
  · have impossible : (2 : Nat) = 1 := congrArg Q.den equal
    cases impossible
example (T : Decode.Tables) : Decode.Calls.expr T [rationalFractionEntry] rationalOpaqueRaw = some rationalHalfSource := rfl

-- Consume the joint theorem: both actual procedures and complete computations agree.
example (T : Decode.Tables) (R : Registry) (ctx : Source.Ctx) :
    ∃ t, ∃ original : Typed ctx rationalMixedSource (.rational (Q.ofInt (-3))),
      ∃ folded : Typed ctx t (.rational (Q.ofInt (-3))),
      ExprX T R (.unop .neg (.num 3)) t ∧
      Typed.inferN 1 ctx rationalMixedSource = some ⟨.rational (Q.ofInt (-3)), original⟩ ∧
      Typed.inferN 1 ctx t = some ⟨.rational (Q.ofInt (-3)), folded⟩ ∧
      (∀ (before after : Decode.AnnotatedExpr.Mode) (G : Glob ctx.env) (F : Fr) (n : Nat)
        (plan : FailureExecution.RuntimePlan) (known : Bool),
        (Decode.AnnotatedExpr.Expr.mk original.toR before).eval G F (n + 1) plan known =
          (Decode.AnnotatedExpr.Expr.mk folded.toR after).eval G F (n + 1) plan known) := by
  rcases foldConst_source_infer_eval (Γ := ctx) (rationalMixedSpelling T R) rfl rfl with
    unchanged | ⟨t, original, folded, spelled, infer, inferFolded, _, _, eval⟩
  · cases unchanged
  · exact ⟨t, original, folded, spelled, infer 0, inferFolded 0, eval⟩

-- A non-existing carrier exercises the real binary/negation grammar closure.
private def rationalHalfInput (C : Contract) (T : Decode.Tables) (R : Registry) :
    Decode.SuccessfulExpr.Input T R C rationalHalfRaw rationalHalfSource :=
  .binary rfl (.existing (.num 1)) (.existing (.num 2))
private def rationalMixedInput (C : Contract) (T : Decode.Tables) (R : Registry) :
    Decode.SuccessfulExpr.Input T R C rationalMixedRaw rationalMixedSource :=
  .binary rfl (.binary rfl (rationalHalfInput C T R) (rationalHalfInput C T R))
    (.binary rfl (.binary rfl (.existing (.num 6)) (.neg (.existing (.num 3)))) (.existing (.num 1)))
private def rationalAnyTyped (ctx : Source.Ctx) :
    Typed ctx rationalMixedSource (.rational (Q.ofInt (-3))) := .const rfl rfl rfl

-- No Source constant-success receipt is passed to these new facts.
example (T : Decode.Tables) (R : Registry) (ctx : Source.Ctx) {τ : STy}
    (d : Typed ctx rationalMixedSource τ) :
    ∃ q, rationalMixedSource.const = some q ∧ τ = .rational q ∧
      HEq d.toR (RExpr.const (E := ctx.env) (Γ := ctx.tys) q) :=
  constRat_typed_constant (rationalMixedSpelling T R) rfl d
example (T : Decode.Tables) (R : Registry) (ctx : Source.Ctx) :
    (Typed.inferN 1 ctx rationalHalfSource).isSome = rationalHalfSource.const.isSome :=
  constRat_infer_isSome 0 (rationalHalfSpelling T R) rfl
example (C : Contract) (T : Decode.Tables) (R : Registry) (ctx : Source.Ctx) :
    ∃ t, ∃ folded : Typed ctx t (.rational (Q.ofInt (-3))),
      Nonempty (Decode.SuccessfulExpr.Input T R C (.unop .neg (.num 3)) t) ∧
      Typed.inferN 1 ctx t = some ⟨.rational (Q.ofInt (-3)), folded⟩ ∧
      (rationalAnyTyped ctx).toR = folded.toR ∧
      (∀ (mode : Decode.AnnotatedExpr.Mode) (G : Glob ctx.env) (F : Fr) (fuel : Nat)
        (plan : FailureExecution.RuntimePlan) (known : Bool),
        (Decode.AnnotatedExpr.Expr.mk (rationalAnyTyped ctx).toR mode).eval G F fuel plan known =
          (Decode.AnnotatedExpr.Expr.mk folded.toR mode).eval G F fuel plan known) :=
  foldConst_input_inferN_preserves C 0 (rationalMixedInput C T R) rfl rfl

-- Outside the raw-rational fragment, Source procedural inference can succeed
-- with no Source constant. The whole Input theorem keeps this wrapping carrier.
private def wrappingFoldRaw : RawExpr := .binop .addW (.call "byte" [.num 2]) (.call "byte" [.num 2])
private def wrappingFoldSource : Syn .expr := .addSub .add (byteSyntax 2) (byteSyntax 2)
private def wrappingFoldInput (C : Contract) (T : Decode.Tables) :
    Decode.SuccessfulExpr.Input T [byteEntry] C wrappingFoldRaw wrappingFoldSource :=
  .wrapping .add (.existing (.claimed rfl rfl)) (.existing (.claimed rfl rfl))
private def wrappingFoldTyped : Typed Γ wrappingFoldSource (.int IntTy.u8) :=
  ((Typed.inferN 6 Γ wrappingFoldSource).get (by rfl)).2
example : wrappingFoldRaw.constRat? = none := rfl
example : wrappingFoldSource.const = none := rfl
example : (Typed.inferN 6 Γ wrappingFoldSource).isSome = true := rfl
example (C : Contract) (T : Decode.Tables) :
    ∃ t, ∃ folded : Typed Γ t (.int IntTy.u8),
      Nonempty (Decode.SuccessfulExpr.Input T [byteEntry] C wrappingFoldRaw t) ∧
      Typed.inferN 6 Γ t = some ⟨.int IntTy.u8, folded⟩ ∧ wrappingFoldTyped.toR = folded.toR ∧
      (∀ (mode : Decode.AnnotatedExpr.Mode) (G : Glob Γ.env) (F : Fr) (fuel : Nat)
        (plan : FailureExecution.RuntimePlan) (known : Bool),
        (Decode.AnnotatedExpr.Expr.mk wrappingFoldTyped.toR mode).eval G F fuel plan known =
          (Decode.AnnotatedExpr.Expr.mk folded.toR mode).eval G F fuel plan known) :=
  foldConst_input_inferN_preserves C 5 (wrappingFoldInput C T) rfl rfl

-- Registered leaves consume transformed data, not a fictional typed raw child.
private def selectedString : Syn .expr := .lit (.unicodeStr [0, 255, 65])
private def selectedStringLeaf : LeafSelection Γ 1 selectedString (.stringLit [0, 255, 65]) :=
  .unicodeStr 0 _
example (T : Decode.Tables) :
    (RawExpr.call "#alias" aliasOriginal).orderNamed [] = .ok (.call "#alias" aliasOutput) ∧
      ExprX T [aliasEntry selectedString] (.call "#alias" aliasOutput) selectedString ∧
      Typed.inferN 1 Γ selectedString = some ⟨.stringLit [0, 255, 65], selectedStringLeaf.typed⟩ ∧
      (Decode.AnnotatedExpr.Term.expr selectedStringLeaf.typed.toR).parts = [] ∧
      (∀ (G : Glob Γ.env) (F : Fr) (fuel : Nat) (plan : FailureExecution.RuntimePlan) (known : Bool),
        (selectedStringLeaf.annotate (fun _ => F.checked)).eval G F fuel plan known =
          Source.evalE G F fuel selectedStringLeaf.typed.toR plan known) :=
  orderNamed_claimed_leaf_infer_eval rfl rfl rfl rfl selectedStringLeaf
example (mode : Decode.AnnotatedExpr.Mode) (G : Glob Γ.env) (F : Fr)
    (fuel : Nat) (plan : FailureExecution.RuntimePlan) (known : Bool) :
    (selectedStringLeaf.annotate mode).eval G F (fuel + 1) plan known = pure (.strLit [0, 255, 65]) := by
  cases known <;> rfl
example : Typed.inferN 0 Γ selectedString = none := rfl
example (mode : Decode.AnnotatedExpr.Mode) (G : Glob Γ.env) (F : Fr) :
    (selectedStringLeaf.annotate mode).eval G F 0 = EM.halt .timeout := rfl

-- All three string spellings retain the exact bytes, without a v1 restriction.
example (bytes : List UInt8) :
    Typed.inferN 1 Γ (.lit (.str bytes)) = some ⟨.stringLit bytes, (LeafSelection.str (Γ := Γ) 0 bytes).typed⟩ :=
  (LeafSelection.str (Γ := Γ) 0 bytes).infer
example (bytes : List UInt8) :
    Typed.inferN 1 Γ (.lit (.hexStr bytes)) = some ⟨.stringLit bytes, (LeafSelection.hexStr (Γ := Γ) 0 bytes).typed⟩ :=
  (LeafSelection.hexStr (Γ := Γ) 0 bytes).infer

private def selectedBytes : Syn .expr := .lit (.num (.hex [10, 11] false))
private def selectedBytesLeaf : LeafSelection Γ 1 selectedBytes (.hexConst (Q.ofInt 171) 1) := .bytes rfl
example : Typed.inferN 1 Γ selectedBytes = some ⟨.hexConst (Q.ofInt 171) 1, selectedBytesLeaf.typed⟩ :=
  selectedBytesLeaf.infer
example (mode : Decode.AnnotatedExpr.Mode) (G : Glob Γ.env) (F : Fr) :
    (selectedBytesLeaf.annotate mode).eval G F 1 = pure (.hex (Q.ofInt 171) 1) := rfl

-- Parentheses consume syntax inference fuel but introduce no evaluated child.
private def selectedParen : Syn .expr := .tuple (.some selectedString) .nil
private def selectedParenLeaf : LeafSelection Γ 2 selectedParen (.stringLit [0, 255, 65]) :=
  .paren rfl selectedStringLeaf
example : Typed.inferN 1 Γ selectedParen = none := rfl
example : Typed.inferN 2 Γ selectedParen = some ⟨.stringLit [0, 255, 65], selectedParenLeaf.typed⟩ :=
  selectedParenLeaf.infer
example (mode : Decode.AnnotatedExpr.Mode) (G : Glob Γ.env) (F : Fr)
    (fuel : Nat) (plan : FailureExecution.RuntimePlan) (known : Bool) :
    (selectedParenLeaf.annotate mode).eval G F fuel plan known =
      (selectedStringLeaf.annotate mode).eval G F fuel plan known := rfl
example (mode : Decode.AnnotatedExpr.Mode) (G : Glob Γ.env) (F : Fr)
    (fuel : Nat) (plan : FailureExecution.RuntimePlan) (known : Bool) :
    (selectedParenLeaf.annotate mode).eval G F fuel plan known =
      Source.evalE G {F with checked := mode []} fuel selectedParenLeaf.typed.toR plan known :=
  selectedParenLeaf.eval mode G F fuel plan known

-- Checksum-shaped address spellings keep Source's exact length/refusal boundary.
private def selectedAddress : Syn .expr := .lit (.num (.hex (List.replicate 40 1) true))
private def selectedAddressLeaf : LeafSelection Γ 1 selectedAddress (.address false) := .address rfl
example : Typed.inferN 1 Γ selectedAddress = some ⟨.address false, selectedAddressLeaf.typed⟩ :=
  selectedAddressLeaf.infer
example : Typed.inferN 1 Γ (.lit (.num (.hex (List.replicate 39 1) true))) = none := rfl
example : Typed.inferN 1 Γ (.lit (.num (.hex (List.replicate 41 1) true))) = none := rfl
example : Typed.inferN 1 Γ (.lit (.num (.hex (List.replicate 40 1) false))) = none := rfl
example (mode : Decode.AnnotatedExpr.Mode) (G : Glob Γ.env) (F : Fr)
    (fuel : Nat) (plan : FailureExecution.RuntimePlan) (known : Bool) :
    (selectedAddressLeaf.annotate mode).eval G F fuel plan known =
      Source.evalE G {F with checked := mode []} fuel selectedAddressLeaf.typed.toR plan known :=
  selectedAddressLeaf.eval mode G F fuel plan known

-- Registered Source casts are not restricted to the raw v1 integer aliases.
private def selectedFixed : Syn .expr :=
  .call (.elemType (.fixedBytes 1 (by decide)) (by decide)) (.positional (.cons (byteSyntax 2) .nil))
private def selectedFixedTyped : Typed Γ selectedFixed fixedBitTy := .convElem d2 rfl rfl
private def selectedFixedBuilt (mode : Decode.AnnotatedExpr.Mode) : Decode.AnnotatedExpr.Expr Γ.env Γ.tys fixedBitTy :=
  ⟨selectedFixedTyped.toR, Decode.AnnotatedExpr.Mode.node false (fun _ => mode)⟩
example (T : Decode.Tables) (mode : Decode.AnnotatedExpr.Mode) :
    (RawExpr.call "#alias" aliasOriginal).orderNamed [] = .ok (.call "#alias" aliasOutput) ∧
      Typed.inferN 5 Γ selectedFixed = some ⟨fixedBitTy, selectedFixedTyped⟩ ∧
      (selectedFixedBuilt mode).at [0] = some ⟨.int IntTy.u8, ⟨d2.toR, mode⟩⟩ := by
  have h := orderNamed_claimed_elem_infer_eval (Γ := Γ) (T := T) (R := [aliasEntry selectedFixed])
    (funs := []) (f := "#alias") (args := aliasOriginal) (es := aliasOutput) (da := d2) (n := 4)
    (el := .fixedBytes 1 (by decide)) (by decide) rfl rfl rfl rfl rfl rfl mode false
  exact ⟨h.1, h.2.2.1, h.2.2.2.1⟩
example : Typed.inferN 5 Γ (.call (.elemType (.fixedBytes 2 (by decide)) (by decide))
    (.positional (.cons (byteSyntax 2) .nil))) = none := rfl
example (mode : Decode.AnnotatedExpr.Mode) (path : List Nat) :
    (selectedFixedBuilt mode).mode (0 :: path) = mode path := rfl

private def selectedSender : Syn .expr := .member (.ident "msg") "sender"
private def selectedSenderTyped : Typed Γ selectedSender (.address false) := .magic rfl rfl rfl rfl
private def selectedPayable : Syn .expr := .payableConv (.positional (.cons selectedSender .nil))
private def selectedPayableTyped : Typed Γ selectedPayable (.address true) := .payable selectedSenderTyped rfl
private def selectedPayableBuilt (mode : Decode.AnnotatedExpr.Mode) : Decode.AnnotatedExpr.Expr Γ.env Γ.tys (.address true) :=
  ⟨selectedPayableTyped.toR, Decode.AnnotatedExpr.Mode.node false (fun _ => mode)⟩
example (T : Decode.Tables) (mode : Decode.AnnotatedExpr.Mode) :
    (RawExpr.call "#alias" aliasOriginal).orderNamed [] = .ok (.call "#alias" aliasOutput) ∧
      Typed.inferN 2 Γ selectedPayable = some ⟨.address true, selectedPayableTyped⟩ ∧
      (selectedPayableBuilt mode).at [0] = some ⟨.address false, ⟨selectedSenderTyped.toR, mode⟩⟩ := by
  have h := orderNamed_claimed_payable_infer_eval (Γ := Γ) (T := T) (R := [aliasEntry selectedPayable])
    (funs := []) (f := "#alias") (args := aliasOriginal) (es := aliasOutput) (da := selectedSenderTyped) (n := 1)
    rfl rfl rfl rfl rfl rfl mode false
  exact ⟨h.1, h.2.2.1, h.2.2.2.1⟩
example (mode : Decode.AnnotatedExpr.Mode) (G : Glob Γ.env) (F : Fr)
    (plan : FailureExecution.RuntimePlan) (known : Bool) :
    (selectedPayableBuilt mode).eval G F 2 plan known = pure (.val (.address F.sender)) := by
  cases known <;> rfl
example (mode : Decode.AnnotatedExpr.Mode) (G : Glob Γ.env) (F : Fr) :
    (selectedPayableBuilt mode).eval G F 1 = EM.halt .timeout := rfl
example : Typed.inferN 2 Γ (.payableConv (.positional (.cons (.lit (.bool true)) .nil))) = none := rfl
example : Typed.inferN 2 Γ (.payableConv (.positional (.cons selectedSender (.cons selectedSender .nil)))) = none := rfl

private def selectedArrayName : Syn .typeName := .array (.elem .bool) .none
private def selectedArray (size : Nat) : Syn .expr :=
  .call (.new selectedArrayName) (.positional (.cons (Decode.num size) .nil))
private def selectedSizeNat (large : Bool) : Nat := if large then 18446744073709551616 else 3
private def selectedSize (large : Bool) : Typed Γ (Decode.num (selectedSizeNat large))
    (.rational (Q.ofInt (selectedSizeNat large))) := by
  cases large <;> exact .const rfl rfl rfl
private def selectedArrayTyped (large : Bool) : Typed Γ (selectedArray (selectedSizeNat large)) (.array .memory .bool none) := by
  cases large <;> exact .newArray rfl rfl (selectedSize _) rfl
private def selectedArrayBuilt (large : Bool) (mode : Decode.AnnotatedExpr.Mode) :
    Decode.AnnotatedExpr.Expr Γ.env Γ.tys (.array .memory .bool none) :=
  ⟨(selectedArrayTyped large).toR, Decode.AnnotatedExpr.Mode.node false (fun _ => mode)⟩
example (T : Decode.Tables) (mode : Decode.AnnotatedExpr.Mode) :
    (RawExpr.call "#alias" aliasOriginal).orderNamed [] = .ok (.call "#alias" aliasOutput) ∧
      Typed.inferN 2 Γ (selectedArray 3) = some ⟨.array .memory .bool none, selectedArrayTyped false⟩ ∧
      (selectedArrayBuilt false mode).at [0] = some ⟨.rational (Q.ofInt 3), ⟨(selectedSize false).toR, mode⟩⟩ := by
  have h := orderNamed_claimed_newArray_infer_eval (Γ := Γ) (T := T) (R := [aliasEntry (selectedArray 3)])
    (funs := []) (f := "#alias") (args := aliasOriginal) (es := aliasOutput) (da := selectedSize false) (n := 1)
    rfl rfl rfl rfl rfl rfl rfl rfl mode false
  exact ⟨h.1, h.2.2.1, h.2.2.2.1⟩
example (mode : Decode.AnnotatedExpr.Mode) (G : Glob Γ.env) (F : Fr)
    (plan : FailureExecution.RuntimePlan) (known : Bool) :
    (selectedArrayBuilt false mode).eval G F 3 plan known =
      (do pure (.val (← allocRef (← EM.lift (newData (.array .memory .bool none) 3))))) := by
  cases known <;> rfl
example (mode : Decode.AnnotatedExpr.Mode) (G : Glob Γ.env) (F : Fr) :
    (selectedArrayBuilt true mode).eval G F 3 = EM.lift (panic .alloc) := rfl
example : Typed.inferN 2 Γ (.call (.new selectedArrayName) (.positional (.cons (.lit (.bool true)) .nil))) = none := rfl
example : Typed.inferN 1 Γ (selectedArray 3) = none := rfl
example : (Typed.inferN 2 Γ (selectedArray 18446744073709551616)).isSome = true := rfl

-- Decode's second syntax argument denotes types and is not a runtime value.
-- solc 0.8.38 requires a tuple of types (error 6444), so `(bool)` is a one-element tuple.
private def selectedDecodeTypes : Syn .expr := .tuple (.some (.elemType .bool (by decide))) .nil
private def selectedDecodeData (bs : List UInt8) : Syn .expr := .lit (.hexStr bs)
private def selectedDecode (bs : List UInt8) : Syn .expr :=
  .call (.member (.ident "abi") "decode") (.positional (.cons (selectedDecodeData bs) (.cons selectedDecodeTypes .nil)))
private def selectedDecodeTyped (bs : List UInt8) : Typed Γ (selectedDecode bs) .bool :=
  Typed.abiDecode (g := "abi") (ts := selectedDecodeTypes) (τs := [.bool]) rfl (.hexStr bs) rfl rfl rfl
private def selectedDecodeBuilt (bs : List UInt8) (mode : Decode.AnnotatedExpr.Mode) : Decode.AnnotatedExpr.Expr Γ.env Γ.tys .bool :=
  ⟨(selectedDecodeTyped bs).toR, Decode.AnnotatedExpr.Mode.node false (fun _ => mode)⟩
example : Γ.decodeTys selectedDecodeTypes = some [.bool] := rfl
example : Typed.inferN 8 Γ selectedDecodeTypes = none := rfl
example (bs : List UInt8) : Source.TypedArgs.inferN 8 Γ
    (.cons (selectedDecodeData bs) (.cons selectedDecodeTypes .nil)) = none := rfl
example (T : Decode.Tables) (bs : List UInt8) (mode : Decode.AnnotatedExpr.Mode) :
    (RawExpr.call "#alias" aliasOriginal).orderNamed [] = .ok (.call "#alias" aliasOutput) ∧
      Typed.inferN 2 Γ (selectedDecode bs) = some ⟨.bool, selectedDecodeTyped bs⟩ ∧
      (selectedDecodeBuilt bs mode).at [0] = some ⟨.stringLit bs, ⟨(.hexStr bs : Typed Γ (selectedDecodeData bs) (.stringLit bs)).toR, mode⟩⟩ := by
  have h := orderNamed_claimed_abiDecode_infer_eval (Γ := Γ) (T := T) (R := [aliasEntry (selectedDecode bs)])
    (funs := []) (f := "#alias") (args := aliasOriginal) (es := aliasOutput)
    (g := "abi") (ts := selectedDecodeTypes) (τs := [.bool])
    (dx := (.hexStr bs : Typed Γ (selectedDecodeData bs) (.stringLit bs))) (n := 1)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl mode false
  exact ⟨h.1, h.2.2.1, h.2.2.2.1⟩
private theorem selectedDecode_eval (bs : List UInt8) (mode : Decode.AnnotatedExpr.Mode)
    (G : Glob Γ.env) (F : Fr) (fuel : Nat) (plan : FailureExecution.RuntimePlan) (known : Bool) :
    (selectedDecodeBuilt bs mode).eval G F (fuel + 2) plan known = Source.abiDecodeData bs [.bool] := by
  cases known <;> rfl
private def encodedTrue : List UInt8 := List.replicate 31 0 ++ [1]
example (mode : Decode.AnnotatedExpr.Mode) (G : Glob Γ.env) (F : Fr)
    (plan : FailureExecution.RuntimePlan) (known : Bool) :
    (selectedDecodeBuilt encodedTrue mode).eval G F 3 plan known = pure (.val (.bool true)) := by
  have word : Source.wordAt encodedTrue 0 = 1 := by decide
  have size : ¬ encodedTrue.length < 32 * ([.bool] : List STy).length := by decide
  rw [selectedDecode_eval encodedTrue mode G F 1 plan known]
  rw [Source.abiDecodeData, if_neg size]
  simp only [Source.decodeArgs, Source.decodeArg, word, Source.decodeWord, Source.decodeElemWord]
  rfl
example (mode : Decode.AnnotatedExpr.Mode) (G : Glob Γ.env) (F : Fr)
    (plan : FailureExecution.RuntimePlan) (known : Bool) :
    (selectedDecodeBuilt [] mode).eval G F 2 plan known = EM.halt (.revert []) := by
  cases known <;> rfl
example (mode : Decode.AnnotatedExpr.Mode) (G : Glob Γ.env) (F : Fr) :
    (selectedDecodeBuilt [] mode).eval G F 1 = EM.halt .timeout := rfl
example : Typed.inferN 4 Γ (.call (.member (.ident "abi") "decode")
    (.positional (.cons (.lit (.bool true)) (.cons selectedDecodeTypes .nil)))) = none := rfl
example : Typed.inferN 4 Γ (.call (.member (.ident "abi") "decode")
    (.positional (.cons (selectedDecodeData encodedTrue) (.cons (.lit (.bool true)) .nil)))) = none := rfl

-- The ABI namespace is not an evaluated receiver; only its arguments are slots.
private def selectedEncodeArgs : Syn (.list .expr) := .cons (.lit (.bool true)) .nil
private def selectedEncodeTypedArgs : Source.TypedArgs Γ selectedEncodeArgs [.bool] := .cons (.bool true) .nil
private def selectedEncode : Syn .expr := .call (.member (.ident "abi") "encodePacked") (.positional selectedEncodeArgs)
private def selectedEncodeTyped : Typed Γ selectedEncode (.bytes .memory) := .abiEncode rfl rfl selectedEncodeTypedArgs rfl
private def selectedEncodeBuilt (mode : Decode.AnnotatedExpr.Mode) : Decode.AnnotatedExpr.Expr Γ.env Γ.tys (.bytes .memory) :=
  ⟨selectedEncodeTyped.toR, Decode.AnnotatedExpr.Mode.node false (fun _ => mode)⟩
example : Typed.inferN 8 Γ (.ident "abi") = none := rfl
example (T : Decode.Tables) (mode : Decode.AnnotatedExpr.Mode) :
    (RawExpr.call "#alias" aliasOriginal).orderNamed [] = .ok (.call "#alias" aliasOutput) ∧
      Typed.inferN 3 Γ selectedEncode = some ⟨.bytes .memory, selectedEncodeTyped⟩ ∧
      (Decode.AnnotatedExpr.Term.expr (selectedEncodeBuilt mode).erase).at [0] = some (.args selectedEncodeTypedArgs.toR) ∧
      (selectedEncodeBuilt mode).mode.child 0 = mode := by
  have h := orderNamed_claimed_abiEncode_infer_eval (Γ := Γ) (T := T) (R := [aliasEntry selectedEncode])
    (funs := []) (f := "#alias") (args := aliasOriginal) (es := aliasOutput)
    (g := "abi") (name := "encodePacked") (kind := .encodePacked) (da := selectedEncodeTypedArgs) (n := 2)
    rfl rfl rfl rfl rfl rfl rfl rfl mode false
  exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩
example (mode : Decode.AnnotatedExpr.Mode) (G : Glob Γ.env) (F : Fr)
    (plan : FailureExecution.RuntimePlan) (known : Bool) :
    (selectedEncodeBuilt mode).eval G F 3 plan known =
      (do pure (.val (← allocRef (Data.bytes (l := .memory) [1])))) := by
  cases known <;> rfl
example (mode : Decode.AnnotatedExpr.Mode) (G : Glob Γ.env) (F : Fr) :
    (selectedEncodeBuilt mode).eval G F 2 = EM.halt .timeout := rfl
example : Typed.inferN 3 Γ (.call (.member (.ident "abi") "encodeWithSelector") (.positional selectedEncodeArgs)) = none := rfl
example : Typed.inferN 3 Γ (.call (.member (.ident "abi") "encodeWithSignature") (.positional selectedEncodeArgs)) = none := rfl
example : Typed.inferN 3 Γ (.call (.member (.ident "abi") "encodeWithSignature") (.positional .nil)) = none := rfl

-- Registered payment operands keep the receiver and converted amount distinct.
private def paymentOne : Typed (unaryΓ (.address true)) (Decode.num 1) (.rational (Q.ofInt 1)) := .const rfl rfl rfl
example (send : Bool) (T : Decode.Tables) (ma mv : Decode.AnnotatedExpr.Mode) :
    (RawExpr.call "#alias" aliasOriginal).orderNamed [] = .ok (.call "#alias" aliasOutput) ∧
      Typed.inferN 3 (unaryΓ (.address true)) (paymentSpelling send (.ident "x") (Decode.num 1)) =
        some ⟨if send then .bool else .tuple [], paymentTyped send (unaryLocal _) paymentOne rfl⟩ ∧
      (paymentAnnotated send (unaryLocal _) paymentOne rfl ma mv false).at [1, 0] =
        some ⟨.rational (Q.ofInt 1), ⟨paymentOne.toR, mv⟩⟩ := by
  have h := orderNamed_claimed_payment_infer_eval send (Γ := unaryΓ (.address true)) (T := T)
    (R := [aliasEntry (paymentSpelling send (.ident "x") (Decode.num 1))])
    (funs := []) (f := "#alias") (args := aliasOriginal) (es := aliasOutput)
    (dc := unaryLocal _) (dv := paymentOne) (n := 0) rfl rfl rfl rfl rfl rfl rfl ma mv false
  exact ⟨h.1, h.2.2.1, h.2.2.2.2.1⟩
example (send : Bool) (ma mv : Decode.AnnotatedExpr.Mode) (G : Glob (unaryΓ (.address true)).env) (F : Fr) :
    (paymentAnnotated send (unaryLocal _) paymentOne rfl ma mv false).eval G F 1 = EM.halt .timeout := by
  cases send <;> rfl
example : Typed.inferN 3 (unaryΓ (.address false)) (paymentSpelling true (.ident "x") (Decode.num 1)) = none := rfl
example : Typed.inferN 3 (unaryΓ (.address true)) (paymentSpelling false (.ident "x") (.lit (.bool true))) = none := rfl
example : Typed.inferN 3 (unaryΓ (.address true)) (.call (.member (.ident "x") "send") (.positional .nil)) = none := rfl
example : Typed.inferN 2 (unaryΓ (.address true)) (paymentSpelling true (.ident "x") (Decode.num 1)) = none := rfl
example (data : List UInt8) : (paymentResult (E := Γ.env) (Δ := Γ.tys) false (.revert data)) = EM.halt (.revert data) := rfl
example (data : List UInt8) : (paymentResult (E := Γ.env) (Δ := Γ.tys) true (.revert data)) = pure (.val (.bool false)) := rfl

-- A contract method named decode is not the ABI namespace's decode branch.
private def externalDecl (paid : Bool) : Decl :=
  ⟨.function, "decode", some "C", false, .function (.ident "decode") .nil (some .external)
    (if paid then some .payable else none) .nil false none .nil (.some (.block .nil))⟩
private def externalΓ (paid : Bool) : Source.Ctx :=
  {Γ with env := ⟨[externalDecl paid]⟩, locals := [("x", .contract ⟨none, "C"⟩)]}
private def externalReceiver (paid : Bool) : Typed (externalΓ paid) (.ident "x") (.contract ⟨none, "C"⟩) :=
  ((Typed.inferN 1 (externalΓ paid) (.ident "x")).get (by cases paid <;> rfl)).2
private def externalSource : Syn .expr := .call (.member (.ident "x") "decode") (.positional .nil)
private def externalAmount (paid : Bool) : Typed (externalΓ paid) (Decode.num 1) (.rational (Q.ofInt 1)) := .const rfl rfl rfl
example (paid : Bool) (T : Decode.Tables) (mt mg : Decode.AnnotatedExpr.Mode) :
    (RawExpr.call "#alias" aliasOriginal).orderNamed [] = .ok (.call "#alias" aliasOutput) ∧
      Typed.inferN 2 (externalΓ paid) externalSource =
        some ⟨.tuple [], Typed.extCall (f := "decode") (d := externalDecl paid) (ps := []) (rs := []) (externalReceiver paid) .nil (by cases paid <;> rfl) (by cases paid <;> rfl)⟩ := by
  have h := orderNamed_claimed_external_infer_eval (Γ := externalΓ paid) (T := T) (R := [aliasEntry externalSource])
    (funs := []) (f := "#alias") (args := aliasOriginal) (es := aliasOutput) (dc := externalReceiver paid)
    (da := Source.TypedArgs.nil) (name := "decode") (fd := externalDecl paid) (ps := []) (rs := []) (n := 1)
    rfl rfl rfl rfl (by cases paid <;> rfl) rfl (by cases paid <;> rfl) (by cases paid <;> rfl) mt mg false
  exact ⟨h.1, h.2.2.1⟩
example (T : Decode.Tables) (mt mv mg : Decode.AnnotatedExpr.Mode) :
    (RawExpr.call "#alias" aliasOriginal).orderNamed [] = .ok (.call "#alias" aliasOutput) ∧
      Typed.inferN 2 (externalΓ true) (externalValueSpelling (.ident "x") "decode" (Decode.num 1) .nil) =
        some ⟨.tuple [], Typed.extCallValue (f := "decode") (d := externalDecl true) (ps := []) (rs := []) (externalReceiver true) (externalAmount true) rfl .nil rfl rfl rfl⟩ := by
  have h := orderNamed_claimed_externalValue_infer_eval (Γ := externalΓ true) (T := T)
    (R := [aliasEntry (externalValueSpelling (.ident "x") "decode" (Decode.num 1) .nil)])
    (funs := []) (f := "#alias") (args := aliasOriginal) (es := aliasOutput)
    (dc := externalReceiver true) (dv := externalAmount true) (da := Source.TypedArgs.nil)
    (name := "decode") (fd := externalDecl true) (ps := []) (rs := []) (n := 1)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl mt mv mg false
  exact ⟨h.1, h.2.2.1⟩
example : Typed.inferN 2 (externalΓ false) (externalValueSpelling (.ident "x") "decode" (Decode.num 1) .nil) = none := rfl
example : Typed.inferN 2 (externalΓ true) (externalValueSpelling (.ident "x") "decode" (.lit (.bool true)) .nil) = none := rfl
example : Typed.inferN 1 (externalΓ true) externalSource = none := rfl
example : Typed.inferN 2 (externalΓ true) (.call (.member (.ident "x") "missing") (.positional .nil)) = none := rfl

-- Complete payment execution reaches the depth refusal, beyond operand evaluation.
example (send : Bool) (ma mv : Decode.AnnotatedExpr.Mode) (G : Glob (unaryΓ (.address true)).env)
    (F : Fr) (state : Source.St (unaryΓ (.address true)).env) (x : Solidity.Roadmap.Address) :
    ((paymentAnnotated send (unaryLocal _) paymentOne rfl ma mv false).eval G {F with depth := 1024, static := false} 5).run
      (.cons (.address x) .nil, state) =
        (paymentResult (E := (unaryΓ (.address true)).env) (Δ := (unaryΓ (.address true)).tys)
          send (.revert [])).run (.cons (.address x) .nil, state) := by
  cases send <;> rfl
private def externalBuilt (mt mv mg : Decode.AnnotatedExpr.Mode) :
    Decode.AnnotatedExpr.Expr (externalΓ true).env (externalΓ true).tys (.tuple []) :=
  externalAnnotated ⟨(externalReceiver true).toR, mt⟩
    ((⟨(externalAmount true).toR, mv⟩ : Decode.AnnotatedExpr.Expr _ _ _).convert false (.inl rfl))
    .nil mg (externalDecl true) rfl false
example (mt mv mg : Decode.AnnotatedExpr.Mode) :
    (externalBuilt mt mv mg).at [0] = some ⟨.contract ⟨none, "C"⟩, ⟨(externalReceiver true).toR, mt⟩⟩ ∧
      (externalBuilt mt mv mg).at [1, 0] = some ⟨.rational (Q.ofInt 1), ⟨(externalAmount true).toR, mv⟩⟩ ∧
      (Decode.AnnotatedExpr.Term.expr (externalBuilt mt mv mg).erase).at [2] = some (.convArgs .nil) ∧
      (externalBuilt mt mv mg).mode.child 2 = mg := by
  have h := externalAnnotated_slots ⟨(externalReceiver true).toR, mt⟩
    ((⟨(externalAmount true).toR, mv⟩ : Decode.AnnotatedExpr.Expr _ _ _).convert false (.inl rfl))
    .nil mg (externalDecl true) rfl false
  exact ⟨h.1, rfl, h.2.2.1, h.2.2.2⟩
example (mt mv mg : Decode.AnnotatedExpr.Mode) (G : Glob (externalΓ true).env) (F : Fr)
    (state : Source.St (externalΓ true).env) (x : Solidity.Roadmap.Address) :
    ((externalBuilt mt mv mg).eval G F 2).run (.cons (.contract x) .nil, state) =
      (.error .timeout, (.cons (.contract x) .nil, state)) := rfl

-- Two actual arguments exercise the decode-prefix candidate, whose typed
-- contract receiver rules out namespace resolution without a name exclusion.
private def externalDecode2 : Decl :=
  ⟨.function, "decode", some "C", false, .function (.ident "decode") (.cons (.param (.elem .bool) none none)
    (.cons (.param (.elem .bool) none none) .nil)) (some .external) none .nil false none .nil (.some (.block .nil))⟩
example : (Typed.inferN 4 {externalΓ false with env := ⟨[externalDecode2]⟩}
    (.call (.member (.ident "x") "decode")
      (.positional (.cons (.lit (.bool true)) (.cons (.lit (.bool false)) .nil))))).isSome = true := rfl

end Solidity.Examples.Lowering.Total.SuccessfulExpr.Normalize.ShiftPower
