import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulStmt.Steps
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat
import Solidity.Correctness.Lowering.Total.CalleeInference.Dispatch
import Solidity.Correctness.Lowering.Total.CalleeSelection
import Solidity.Correctness.Lowering.Total.ArithmeticInference.Steps

/-! Scalar initializers rooted in array, mapping and bytes index access and in member,
balance and payable projections: kernel-checked Source successes and refusals at the
production context and predecessor fuel, one fully concrete capture composition, and
pinned producer runs for the other roots. -/
namespace Solidity.Examples.Lowering.Total.SuccessfulExpr.ScalarInitializerChildInference.Access
open Source
open Solidity.Correctness.Lowering.Total
open Decode.SuccessfulExpr Decode.SuccessfulExpr.ScalarInitializerChildInference CallSpellExt
open Decode.SuccessfulExpr.Capture (Outcome)

private def S : Source.Ctx :=
  { env := (Syn.unit (.cons (.topPart (.struct "S" (.structMember (.elem .bool) "a") .nil)) .nil)).env
    scope := none, locals := [] }
private def u8 : STy := .int IntTy.u8
/-- Locals `x : τ` (the receiver) and `i : uint8` (the key). -/
private def L (τ : STy) : List (String × STy) := [("x", τ), ("i", u8)]
private def x (τ : STy) : Typed (S.at (L τ)) (.ident "x") τ :=
  ((Typed.inferN 2 (S.at (L τ)) (.ident "x")).get (by rfl)).2
private def i (τ : STy) : Typed (S.at (L τ)) (.ident "i") u8 :=
  ((Typed.inferN 2 (S.at (L τ)) (.ident "i")).get (by rfl)).2
private def ix : Syn .expr := .index (.ident "x") (.some (.ident "i"))

private def arrTy : STy := .array .memory u8 (some 2)
private def mapTy : STy := .mapping u8 u8
private def mapStrTy : STy := .mapping .bool u8
private def bytesTy : STy := .fixedBytes 2 (by decide)
private def structTy : STy := .struct .memory ⟨none, "S"⟩

/-- `uint8 z = x[i]` over `uint8[2] memory x` infers the array read. -/
example (C : Contract) [FreshNames] (T : Decode.Tables) (R : Registry) {sc locals next memo out locals1 next1 memo1}
    (run : captureExpr C (.index (.name "x") (.name "i")) sc (locals, next) memo =
      .ok ((out, (locals1, next1)), memo1)) :
    Typed.infer (S.at (L arrTy)) ix = some ⟨u8, .indexArray (x arrTy) (i arrTy) rfl rfl⟩ :=
  (scalarInit_indexArray (T := T) (R := R) C S (L arrTy) run (.name "x") (.name "i")
    rfl rfl rfl rfl false (fun _ => true) (fun _ => false)).2.2.1
/-- `x[i]` over `uint8[2] x` with a `bool` key is refused. -/
example : Typed.infer (S.at [("x", arrTy), ("i", .bool)]) ix = none :=
  scalarInit_indexArray_refused S [("x", arrTy), ("i", .bool)]
    (da := ((Typed.inferN 2 (S.at [("x", arrTy), ("i", .bool)]) (.ident "x")).get (by rfl)).2)
    (di := ((Typed.inferN 2 (S.at [("x", arrTy), ("i", .bool)]) (.ident "i")).get (by rfl)).2)
    rfl rfl (.inl rfl)

/-- `uint8 z = m[i]` over `mapping(uint8 => uint8)` infers the mapping read. -/
example (C : Contract) [FreshNames] (T : Decode.Tables) (R : Registry) {sc locals next memo out locals1 next1 memo1}
    (run : captureExpr C (.index (.name "x") (.name "i")) sc (locals, next) memo =
      .ok ((out, (locals1, next1)), memo1)) :
    Typed.infer (S.at (L mapTy)) ix = some ⟨u8, .indexMapping (x mapTy) (i mapTy) rfl⟩ :=
  (scalarInit_indexMapping (T := T) (R := R) C S (L mapTy) run (.name "x") (.name "i")
    rfl rfl rfl false (fun _ => true) (fun _ => false)).2.2.1
/-- `m[i]` over `mapping(bool => uint8)` with a `uint8` key is refused. -/
example : Typed.infer (S.at (L mapStrTy)) ix = none :=
  scalarInit_indexMapping_refused S (L mapStrTy) (da := x mapStrTy) (di := i mapStrTy) rfl rfl rfl

/-- `bytes1 z = b[i]` over `bytes2 b` infers the byte read. -/
example (C : Contract) [FreshNames] (T : Decode.Tables) (R : Registry) {sc locals next memo out locals1 next1 memo1}
    (run : captureExpr C (.index (.name "x") (.name "i")) sc (locals, next) memo =
      .ok ((out, (locals1, next1)), memo1)) :
    Typed.infer (S.at (L bytesTy)) ix =
      some ⟨.fixedBytes 1 (by decide), .indexBytes (x bytesTy) rfl (i bytesTy) rfl rfl⟩ :=
  (scalarInit_indexBytes (T := T) (R := R) C S (L bytesTy) run (.name "x") (.name "i")
    rfl rfl rfl rfl rfl false (fun _ => true) (fun _ => false)).2.2.1
/-- `b[i]` over `bytes2 b` with a `bool` key is refused. -/
example : Typed.infer (S.at [("x", bytesTy), ("i", .bool)]) ix = none :=
  scalarInit_indexBytes_refused S [("x", bytesTy), ("i", .bool)]
    (da := ((Typed.inferN 2 (S.at [("x", bytesTy), ("i", .bool)]) (.ident "x")).get (by rfl)).2)
    (di := ((Typed.inferN 2 (S.at [("x", bytesTy), ("i", .bool)]) (.ident "i")).get (by rfl)).2)
    rfl rfl rfl (.inl rfl)

/-- `bool z = s.a` over `S memory s` selects field `a`. -/
example (C : Contract) [FreshNames] (T : Decode.Tables) (R : Registry) {sc locals next memo out locals1 next1 memo1}
    (run : captureExpr C (.field (.name "x") "a") sc (locals, next) memo =
      .ok ((out, (locals1, next1)), memo1)) :
    Typed.infer (S.at (L structTy)) (.member (.ident "x") "a") = some ⟨.bool, .member (x structTy) rfl⟩ :=
  (scalarInit_member (T := T) (R := R) C S (L structTy) run (.name "x") rfl rfl false (fun _ => true)).2.2.1
/-- `s.missing` is refused: `S` declares no such field. -/
example : Typed.infer (S.at (L structTy)) (.member (.ident "x") "missing") = none :=
  scalarInit_member_refused S (L structTy) (da := x structTy) rfl rfl

/-- `uint z = a.balance` over `address payable a` reads the balance. -/
example (C : Contract) [FreshNames] (T : Decode.Tables) (R : Registry) {sc locals next memo out locals1 next1 memo1}
    (run : captureExpr C (.field (.name "x") "balance") sc (locals, next) memo =
      .ok ((out, (locals1, next1)), memo1)) :
    Typed.infer (S.at (L (.address true))) (.member (.ident "x") "balance") =
      some ⟨_, .balance (x (.address true))⟩ :=
  (scalarInit_balance (T := T) (R := R) C S (L (.address true)) run (.name "x") rfl
    false (fun _ => true)).2.2.1
/-- `i.balance` on `uint8 i` is refused at the same fuel. -/
example : Typed.infer (S.at (L u8)) (.member (.ident "i") "balance") = none := rfl
private def Sk : Source.Ctx := { S with scope := some "K" }
/-- `uint z = address(this).balance`: the producer's own-balance root, inferred from its
receiver `address(this)` at the predecessor fuel. -/
example (C : Contract) [FreshNames] (R : Registry) {sc locals next memo out locals1 next1 memo1}
    (run : captureExpr C (.env .selfBalance) sc (locals, next) memo =
      .ok ((out, (locals1, next1)), memo1)) :
    Typed.infer (Sk.at []) Decode.thisBalance =
      some ⟨_, .balance (Version.Self.typedAddress (Sk.at []) rfl rfl)⟩ :=
  (scalarInit_selfBalance (T := Decode.tablesT) (R := R) C Sk [] run rfl rfl
    false (fun _ => true)).2.2.1
/-- Without a contract scope `address(this)` is refused, and so is its balance. -/
example : Typed.infer (S.at []) Decode.thisBalance = none :=
  inferN_member_child_refused rfl rfl
/-- An unbound receiver `y` refuses `y.balance`: no magic namespace intervenes. -/
example : Typed.infer (S.at (L u8)) (.member (.ident "y") "balance") = none :=
  inferN_member_child_refused rfl rfl

private def payableEntry : CallSpelling := ⟨"address", fun
  | [.name y] => some (.payableConv (.positional (.cons (.ident y) .nil)))
  | _ => none⟩
/-- `address payable z = payable(a)` over `address a`, through the registered spelling. -/
example (C : Contract) [FreshNames] (T : Decode.Tables) {sc locals next memo out locals1 next1 memo1}
    (run : captureExpr C (.call "address" [.name "x"]) sc (locals, next) memo =
      .ok ((out, (locals1, next1)), memo1)) :
    Typed.infer (S.at (L (.address false))) (.payableConv (.positional (.cons (.ident "x") .nil))) =
      some ⟨_, .payable (x (.address false)) rfl⟩ :=
  (scalarInit_payable (T := T) (R := [payableEntry]) C S (L (.address false)) run rfl rfl
    rfl rfl false (fun _ => true)).2.2.1
/-- `payable(i)` over `uint8 i` is refused by the Source argument guard. -/
example : Typed.infer (S.at (L u8)) (.payableConv (.positional (.cons (.ident "i") .nil))) = none :=
  inferN_payable_refused (da := i u8) rfl rfl

/-- `x[i]` has only its canonical spelling, and `Typed.infer` is the predecessor fuel plus one. -/
example (T : Decode.Tables) (R : Registry) {a : Syn .expr}
    (h : ExprX T R (.index (.name "x") (.name "i")) a) : a = ix ∧
      Typed.infer S a = Typed.inferN (a.nodes.length + 1) S a := by
  obtain ⟨_, _, rfl, hb, hk⟩ := spell_index h
  cases hb; cases hk
  exact ⟨rfl, infer_eq _⟩
/-- `s.a` has only its canonical member spelling. -/
example (T : Decode.Tables) (R : Registry) {a : Syn .expr}
    (h : ExprX T R (.field (.name "x") "a") a) : a = .member (.ident "x") "a" := by
  obtain ⟨_, rfl, hb⟩ := spell_field h
  cases hb
  rfl
/-- An unbound base `y` refuses `y[i]`. -/
example : Typed.infer (S.at (L u8)) (.index (.ident "y") (.some (.ident "i"))) = none :=
  inferN_index_child_refused (.inl rfl)
/-- An unbound argument `y` refuses `payable(y)`. -/
example : Typed.infer (S.at (L u8)) (.payableConv (.positional (.cons (.ident "y") .nil))) = none :=
  inferN_payable_child_refused rfl

/-! A fully concrete composition: the actual capture of `se7[0]` over a storage `uint[]` alias. -/
private def ec : ECtx := [("se7", .alias (.array (.prim .uint)) [])]
private def Ls : List (String × STy) := [("se7", .array .storage u8 none)]
private def C0 : Contract := { vars := [] }
private def se7 : Typed (S.at Ls) (.ident "se7") (.array .storage u8 none) :=
  ((Typed.inferN 2 (S.at Ls) (.ident "se7")).get (by rfl)).2
private def zero : Typed (S.at Ls) (Decode.num 0) (.rational (Q.ofInt 0)) := .const rfl rfl rfl
/-- `uint8 se1 = se7[0]`: actual producer entry, canonical spelling and Source inference. -/
theorem concrete (T : Decode.Tables) (R : Registry) :
    ∃ out locals1, (Outcome C0 (.index (.name "se7") (.num 0)) ec 1 out locals1 2) ∧
      ExprX T R (.index (.name "se7") (.num 0)) (.index (.ident "se7") (.some (Decode.num 0))) ∧
      Typed.infer (S.at Ls) (.index (.ident "se7") (.some (Decode.num 0))) =
        some ⟨u8, .indexArray se7 zero rfl rfl⟩ := by
  have run := Decode.SuccessfulExpr.Capture.capture_alias_scalar_index_zero_eq C0 "se7" .uint []
    [] { funs := [] } 1 {}
  have h := scalarInit_indexArray (T := T) (R := R) C0 S Ls run (.name "se7") (.num 0)
    rfl rfl rfl rfl false (fun _ => true) (fun _ => false)
  exact ⟨_, _, h.1.2, h.2.1, h.2.2.1⟩

/-! Producer runs: each root reaches scalar capture; a raw `.balance` on a non-struct does not. -/
private def Cp : Contract :=
  { vars := [("m", .mapping .uint (.prim .uint)), ("s", .prim .uint), ("t", .ref (.struct "Token"))] }
private def ran (e : RawExpr) : Bool := (captureExpr Cp e { funs := [] } ([], 1) {}).toBool
#guard ran (.index (.name "m") (.num 0))
#guard ran (.field (.name "t") "value")
#guard ran (.env .selfBalance)
#guard ran (.call "address" [.name "s"])
#guard !ran (.field (.name "s") "balance")
end Solidity.Examples.Lowering.Total.SuccessfulExpr.ScalarInitializerChildInference.Access
