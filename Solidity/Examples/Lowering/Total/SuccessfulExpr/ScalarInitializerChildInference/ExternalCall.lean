import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.ScalarInitializerChildInference.ExternalCall

/-! Scalar initializers rooted in external calls: actual Source inference at `S.at L` and
predecessor fuel, for `bool b = x.get(true)` and `bool b = x.pay{value: 1}()`, with the
arity, argument-type, value-fit, payability and tuple-return refusals. -/

namespace Solidity.Examples.Lowering.Total.SuccessfulExpr.ScalarInitializerChildInference.ExternalCall
open Source
open Solidity.Correctness.Lowering.Total
open Decode.SuccessfulExpr.ScalarInitializerChildInference Decode.SuccessfulExpr.Normalize CallSpellExt

private def boolParam : Syn .param := .param (.elem .bool) none none

/-- `function get(bool) external returns (bool)` in contract `C`. -/
private def getDecl : Decl :=
  ⟨.function, "get", some "C", false, .function (.ident "get") (.cons boolParam .nil) (some .external)
    none .nil false none (.cons boolParam .nil) (.some (.block .nil))⟩
/-- `function pay() external payable returns (bool)`. -/
private def payDecl : Decl :=
  ⟨.function, "pay", some "C", false, .function (.ident "pay") .nil (some .external)
    (some .payable) .nil false none (.cons boolParam .nil) (.some (.block .nil))⟩
/-- `function pair() external returns (bool, bool)`. -/
private def pairDecl : Decl :=
  ⟨.function, "pair", some "C", false, .function (.ident "pair") .nil (some .external)
    none .nil false none (.cons boolParam (.cons boolParam .nil)) (.some (.block .nil))⟩
/-- `function payPair() external payable returns (bool, bool)`. -/
private def payPairDecl : Decl :=
  ⟨.function, "payPair", some "C", false, .function (.ident "payPair") .nil (some .external)
    (some .payable) .nil false none (.cons boolParam (.cons boolParam .nil)) (.some (.block .nil))⟩

private def S : Source.Ctx := { env := ⟨[getDecl, payDecl, pairDecl, payPairDecl]⟩, scope := none, locals := [] }
private def L : List (String × STy) := [("x", .contract ⟨none, "C"⟩)]

private def receiver : Typed (S.at L) (.ident "x") (.contract ⟨none, "C"⟩) :=
  ((Typed.inferN 1 (S.at L) (.ident "x")).get rfl).2
private def yes : Typed (S.at L) (.lit (.bool true)) .bool := .bool true
private def one : Typed (S.at L) (Decode.num 1) (.rational (Q.ofInt 1)) := .const rfl rfl rfl
private def trueArgs : Syn (.list .expr) := .cons (.lit (.bool true)) .nil

/-- `x.get(true)`: receiver and argument enter as local equations at fuel `a.nodes.length`. -/
example : Typed.infer (S.at L) (externalSpelling (.ident "x") "get" trueArgs) =
    some ⟨.bool, .extCall (d := getDecl) (ps := [.bool]) (rs := [.bool]) receiver (.cons yes .nil) rfl rfl⟩ :=
  infer_external (r := .bool) ⟨rfl, rfl⟩ rfl rfl

/-- `x.pay{value: 1}()`: receiver, value and arguments, with the payable guard. -/
example : Typed.infer (S.at L) (externalValueSpelling (.ident "x") "pay" (Decode.num 1) .nil) =
    some ⟨.bool, .extCallValue (d := payDecl) (ps := []) (rs := [.bool]) receiver one rfl .nil rfl rfl rfl⟩ :=
  infer_externalValue (r := .bool) ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl

/-- `bool b = x.get(true)` is then accepted by the unchanged declaration. -/
example : (StmtD.inferSimple S (k := .body) L (.declVar (.varDecl (.elem .bool) none "b")
    (.some (externalSpelling (.ident "x") "get" trueArgs)))).isSome = true := rfl

/-- Arity mismatch `x.get()`: no overload fits, so Source refuses. -/
example : Typed.infer (S.at L) (externalSpelling (.ident "x") "get" .nil) = none :=
  infer_external_unselected (dc := receiver) (da := .nil) ⟨rfl, rfl⟩ (fun _ h => nomatch h)

/-- Argument-type mismatch `x.get(1)`. -/
example : Typed.infer (S.at L) (externalSpelling (.ident "x") "get" (.cons (Decode.num 2) .nil)) = none :=
  infer_external_unselected (dc := receiver) (da := .cons (.const rfl rfl rfl) .nil) ⟨rfl, rfl⟩
    (fun _ h => nomatch h)

/-- A value that is not a `uint256`: `x.pay{value: true}()`. -/
example : Typed.infer (S.at L) (externalValueSpelling (.ident "x") "pay" (.lit (.bool true)) .nil) = none :=
  infer_externalValue_unfit (dc := receiver) (dv := .bool true) (da := .nil) ⟨rfl, rfl, rfl⟩ rfl

/-- A non-payable callee with a value: `x.get{value: 1}(true)`. -/
example : Typed.infer (S.at L) (externalValueSpelling (.ident "x") "get" (Decode.num 1) trueArgs) = none :=
  infer_externalValue_unpayable (dc := receiver) (dv := one) (da := .cons yes .nil) (fd := getDecl)
    ⟨rfl, rfl, rfl⟩ rfl (fun h => nomatch h)

/-- Value-option arity mismatch `x.pay{value: 1}(true)`. -/
example : Typed.infer (S.at L) (externalValueSpelling (.ident "x") "pay" (Decode.num 1) trueArgs) = none :=
  infer_externalValue_unselected (dc := receiver) (dv := one) (da := .cons yes .nil) ⟨rfl, rfl, rfl⟩
    (fun _ h => nomatch h)

/-- The parent consumes the child equation: `bool b = x.get(true)` is accepted at head `b : bool`. -/
example : ∃ sd, StmtD.inferSimple S (k := .body) L (.declVar (.varDecl (.elem .bool) none "b")
    (.some (externalSpelling (.ident "x") "get" trueArgs))) = some ⟨("b", .bool) :: L, sd⟩ :=
  Decode.SuccessfulExpr.Capture.ScalarKind.infer_decl .boolean S L "b"
    (infer_external (dc := receiver) (da := .cons yes .nil) (r := .bool) ⟨rfl, rfl⟩ rfl rfl)

/-- A tuple return `bool b = x.pair()` is inferred as a tuple and the declaration is refused. -/
example : STy.ret [.bool, .bool] = .tuple [.bool, .bool] ∧
    StmtD.inferSimple S (k := .body) L (.declVar (.varDecl (.elem .bool) none "b")
      (.some (externalSpelling (.ident "x") "pair" .nil))) = none :=
  infer_external_tuple_refused .boolean "b" (dc := receiver) (da := .nil) (fd := pairDecl) (ps := [])
    ⟨rfl, rfl⟩ rfl rfl (fun _ h => nomatch h)

/-- Payable tuple return `bool b = x.payPair{value: 1}()`: the value form refuses it too. -/
example : StmtD.inferSimple S (k := .body) L (.declVar (.varDecl (.elem .bool) none "b")
      (.some (externalValueSpelling (.ident "x") "payPair" (Decode.num 1) .nil))) = none :=
  infer_externalValue_tuple_refused .boolean "b" (dc := receiver) (dv := one) (da := .nil)
    (fd := payPairDecl) (ps := []) ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl (fun _ h => nomatch h)

/-- Too little fuel refuses: the child equations really sit at the predecessor fuel. -/
example : Typed.inferN 1 (S.at L) (externalSpelling (.ident "x") "get" trueArgs) = none := rfl

private def entry (source : Syn .expr) : CallSpelling := ⟨"#ext", fun _ => some source⟩

/-- Producer success: the registered raw call `#ext()` spells `x.get(true)`; the annotated
root keeps the receiver, the generated zero payment and the converted argument slot. -/
example (T : Decode.Tables) (mt mg : Decode.AnnotatedExpr.Mode) :
    (RawExpr.call "#ext" []).orderNamed [] = .ok (.call "#ext" []) ∧
      ExprX T [entry (externalSpelling (.ident "x") "get" trueArgs)] (.call "#ext" [])
        (externalSpelling (.ident "x") "get" trueArgs) := by
  have h := producer_external (S := S) (L := L) (T := T)
    (R := [entry (externalSpelling (.ident "x") "get" trueArgs)]) (funs := []) (f := "#ext") (args := [])
    (es := []) (dc := receiver) (da := .cons yes .nil) (fd := getDecl) (ps := [.bool]) (r := .bool)
    rfl rfl rfl rfl ⟨rfl, rfl⟩ rfl rfl mt mg false
  exact ⟨h.1, h.2.1⟩

/-- The same producer fixture yields the inference equation and the receiver slot. -/
example (T : Decode.Tables) (mt mg : Decode.AnnotatedExpr.Mode) :
    Typed.infer (S.at L) (externalSpelling (.ident "x") "get" trueArgs) =
        some ⟨.bool, .extCall (d := getDecl) (ps := [.bool]) (rs := [.bool]) receiver (.cons yes .nil) rfl rfl⟩ ∧
      (Decode.AnnotatedExpr.Expr.externalCall false ⟨receiver.toR, mt⟩ getDecl rfl
        ((⟨.const (Q.ofInt 0), fun _ => false⟩ : Decode.AnnotatedExpr.Expr S.env (S.at L).tys _).convert false
          (.inl (zero_u256 _ _)))
        ⟨RArgs.convert [.bool] (TypedArgs.cons yes .nil).toR rfl, mg⟩).mode.child 2 = mg := by
  have h := producer_external (S := S) (L := L) (T := T)
    (R := [entry (externalSpelling (.ident "x") "get" trueArgs)]) (funs := []) (f := "#ext") (args := [])
    (es := []) (dc := receiver) (da := .cons yes .nil) (fd := getDecl) (ps := [.bool]) (r := .bool)
    rfl rfl rfl rfl ⟨rfl, rfl⟩ rfl rfl mt mg false
  exact ⟨h.2.2.1, h.2.2.2.2.2.2.2.1⟩

/-- Value-option producer: the paid value sits under its conversion at path `[1, 0]`. -/
example (T : Decode.Tables) (mt mv mg : Decode.AnnotatedExpr.Mode) :
    (RawExpr.call "#ext" []).orderNamed [] = .ok (.call "#ext" []) := by
  have h := producer_externalValue (S := S) (L := L) (T := T)
    (R := [entry (externalValueSpelling (.ident "x") "pay" (Decode.num 1) .nil)]) (funs := []) (f := "#ext")
    (args := []) (es := []) (dc := receiver) (dv := one) (da := .nil) (fd := payDecl) (ps := []) (r := .bool)
    rfl rfl rfl rfl ⟨rfl, rfl, rfl⟩ rfl rfl rfl rfl mt mv mg false
  exact h.1

end Solidity.Examples.Lowering.Total.SuccessfulExpr.ScalarInitializerChildInference.ExternalCall
