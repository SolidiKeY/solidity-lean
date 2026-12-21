import Solidity.Correctness.Elab.KnotStable.HoistArgumentTrace
import Solidity.Correctness.Lowering.Total.Versions.Marked
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat

/-! Controls for the conversion arms of `hoistWith`: an address conversion, an
enum conversion, an integer cast, arity refusals that reach no callback, the
production branch priority, and the failure when the decrease is omitted. -/
namespace Solidity.Examples.ElabTotal.HoistConversionConditional
open Solidity Semantics ElabAgree ElabAgree.Conversion

private def C0 : Contract := { vars := [], enums := [("E", ["A", "B"]), ("uint8", ["Z"])] }

/-- The one argument is a call: it is the knot's direct `.hoist` request. It
declares a fresh local and moves the counter, so the capture must run at the
produced state; any other request fails. -/
private def fetchKnot : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C0) := fun i => match i with
  | .hoist (.call "fetch" []) => do
    modify fun (Γ, n) => (("v", .val .uint) :: Γ, n + 3)
    modifyThe CallMemo fun m => {m with starts := ("fetched", 1) :: m.starts}
    pure ([], .name "v")
  | .hoist _ => throw "wrong argument request"
  | .stmt _ => throw "unexpected statement"
  | .callRet .. => throw "unexpected call"

private def silentKnot : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C0) :=
  fun _ => throw "callback reached"

private def rank : ElabV2.Call → ElabScope → Nat := fun _ _ => 0
private def sc0 : ElabScope := {funs := []}
private def fetch : RawExpr := .call "fetch" []

/-- `castTy?` does not reduce in the kernel; its character-list form does. -/
private theorem castUint16 : castTy? "uint16" = some (.uint, 16) := by
  have hn : narrowTy? "uint16" = some (.uint, 16) :=
    (Correctness.Lowering.Total.FunctionTypeRoundTrip.narrowTy?_mk _).trans (by decide)
  unfold castTy?
  rw [hn]

/-- `uint16(…)` selects the cast arm at the argument lists used below. -/
private theorem selectUint16 (args : List RawExpr) (h : args = [fetch] ∨ args = [fetch, fetch]) :
    select C0 sc0 "uint16" args = some .cast := by
  rw [select, castUint16]
  rcases h with rfl | rfl <;> decide

/- Selection follows production priority. -/
#guard select C0 sc0 "address" [fetch] == some .address
#guard select C0 sc0 "E" [fetch] == some (.enum 2)
#guard select C0 sc0 "uint16" [fetch] == some .cast
-- an enum named like a cast type is an enum conversion (enum before cast)
#guard select C0 sc0 "uint8" [fetch] == some (.enum 1)
-- a declared function named `address` shadows the builtin
#guard select C0 {funs := [("address", default)]} "address" [fetch] == none
-- a declared function does not shadow an enum: enum conversions are not builtin-gated
#guard select C0 {funs := [("E", default)]} "E" [fetch] == some (.enum 2)
-- earlier builtins, the bytes literal and dedicated patterns are not conversions
#guard select C0 sc0 "keccak256" [fetch] == none
#guard select C0 sc0 bytesLitName [.num 1] == none
#guard select C0 sc0 "#array" [fetch] == none
#guard select C0 sc0 "f" [fetch] == none

/- `address(fetch())`: the argument callback runs first; the capture then
allocates `se` at the produced counter 6 and declares one local. -/
#guard match knotF C0 (ElabV2.cut rank 1 fetchKnot) (.hoist (.call "address" [fetch]))
    sc0 ([], 3) {} with
  | .ok (((P, .name x), (Γ, q)), memo) =>
    P.length == 1 && x == toString (Var.fresh "se" 6) && q == 7 && Γ.length == 2 &&
      memo.starts.head? == some ("fetched", 1)
  | _ => false

/- `E(fetch())`: a captured `uint` and its membership check. -/
#guard match knotF C0 (ElabV2.cut rank 1 fetchKnot) (.hoist (.call "E" [fetch]))
    sc0 ([], 3) {} with
  | .ok (((P, .name x), (Γ, q)), _) =>
    P.length == 2 && x == toString (Var.fresh "se" 6) && q == 7 && Γ.length == 2
  | _ => false

/- `uint16(fetch())`: one captured narrow local at the produced counter. -/
#guard match knotF C0 (ElabV2.cut rank 1 fetchKnot) (.hoist (.call "uint16" [fetch]))
    sc0 ([], 3) {} with
  | .ok (((P, .name x), (Γ, q)), _) =>
    P.length == 1 && x == toString (Var.fresh "se" 6) && q == 7 && Γ.length == 2
  | _ => false

/- Omitting the decrease (cut at level 0) refuses the reached argument callback. -/
#guard match knotF C0 (ElabV2.cut rank 0 fetchKnot) (.hoist (.call "address" [fetch]))
    sc0 ([], 3) {} with
  | .error "" => true
  | _ => false

/-- `address(fetch())` survives the cut with only the argument's decrease. -/
example (st : ECtx × Nat) (memo : CallMemo) :
    knotF C0 (ElabV2.cut rank 1 fetchKnot) (.hoist (.call "address" [fetch])) sc0 st memo =
      knotF C0 fetchKnot (.hoist (.call "address" [fetch])) sc0 st memo :=
  conversion_call_cut_run C0 rank 1 fetchKnot sc0 st memo "address" "fetch" [] .address
    (by decide) (Nat.zero_lt_succ 0)

/-- `E(fetch())`, an enum conversion, for every state and memo. -/
example (st : ECtx × Nat) (memo : CallMemo) :
    knotF C0 (ElabV2.cut rank 1 fetchKnot) (.hoist (.call "E" [fetch])) sc0 st memo =
      knotF C0 fetchKnot (.hoist (.call "E" [fetch])) sc0 st memo :=
  conversion_call_cut_run C0 rank 1 fetchKnot sc0 st memo "E" "fetch" [] (.enum 2)
    (by decide) (Nat.zero_lt_succ 0)

/-- `uint16(fetch())`, an integer cast, for every state and memo. -/
example (st : ECtx × Nat) (memo : CallMemo) :
    knotF C0 (ElabV2.cut rank 1 fetchKnot) (.hoist (.call "uint16" [fetch])) sc0 st memo =
      knotF C0 fetchKnot (.hoist (.call "uint16" [fetch])) sc0 st memo :=
  conversion_call_cut_run C0 rank 1 fetchKnot sc0 st memo "uint16" "fetch" [] .cast
    (selectUint16 _ (by simp [fetch])) (Nat.zero_lt_succ 0)

/-- A structural argument, `address(fetch() + 1)`: its hoist recurses through
the binary operator; only the requests it actually reaches must decrease. -/
example (st : ECtx × Nat) (memo : CallMemo) :
    knotF C0 (ElabV2.cut rank 1 fetchKnot)
      (.hoist (.call "address" [.binop .add fetch (.num 1)])) sc0 st memo =
      knotF C0 fetchKnot (.hoist (.call "address" [.binop .add fetch (.num 1)])) sc0 st memo :=
  conversion_cut_run C0 rank 1 fetchKnot sc0 st memo "address" _ .address
    (by decide) (fun _ _ _ _ => Nat.zero_lt_succ 0)

/- The structural argument reaches `fetch` through the operator under the cut,
and the capture runs at the counter it produced. -/
#guard match knotF C0 (ElabV2.cut rank 1 fetchKnot)
    (.hoist (.call "address" [.binop .add fetch (.num 1)])) sc0 ([], 3) {} with
  | .ok ((_, (_, q)), memo) => q ≥ 7 && memo.starts.head? == some ("fetched", 1)
  | _ => false

/- Omitting the decrease refuses the structural argument's reached request too. -/
#guard match knotF C0 (ElabV2.cut rank 0 fetchKnot)
    (.hoist (.call "address" [.binop .add fetch (.num 1)])) sc0 ([], 3) {} with
  | .error "" => true
  | _ => false

/-- An arity refusal is its exact error under the empty cut: the callback,
which would fail, is not reached, and no decrease is supplied. -/
example (st : ECtx × Nat) (memo : CallMemo) :
    knotF C0 (ElabV2.cut rank 0 silentKnot) (.hoist (.call "address" [fetch, fetch]))
      sc0 st memo = .error "an address conversion takes one argument" := by
  rw [conversion_refusal_cut_run C0 rank 0 silentKnot sc0 st memo "address" _ .address
    (by decide) (by decide)]
  exact hoistWith_conversion_refusal C0 _ sc0 st memo "address" _ .address
    (by decide) (by decide)

/-- An enum conversion with no argument refuses before any callback. -/
example (st : ECtx × Nat) (memo : CallMemo) :
    knotF C0 (ElabV2.cut rank 0 silentKnot) (.hoist (.call "E" [])) sc0 st memo =
      .error "a conversion E(…) takes one argument" :=
  hoistWith_conversion_refusal C0 _ sc0 st memo "E" [] (.enum 2) (by decide) (by decide)

/-- A cast with two arguments refuses before any callback. -/
example (st : ECtx × Nat) (memo : CallMemo) :
    knotF C0 (ElabV2.cut rank 0 silentKnot) (.hoist (.call "uint16" [fetch, fetch]))
      sc0 st memo = .error "a cast uint16(…) takes one argument" :=
  hoistWith_conversion_refusal C0 _ sc0 st memo "uint16" _ .cast (selectUint16 _ (by simp [fetch])) (by decide)

/-- info: 'Solidity.ElabAgree.Conversion.hoistWith_conversion' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.ElabAgree.Conversion.hoistWith_conversion

/-- info: 'Solidity.ElabAgree.Conversion.knotF_conversion_cut_run_of_argument' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.ElabAgree.Conversion.knotF_conversion_cut_run_of_argument

/-- info: 'Solidity.ElabAgree.Conversion.conversion_call_cut_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.ElabAgree.Conversion.conversion_call_cut_run

/-- info: 'Solidity.ElabAgree.Conversion.conversion_refusal_cut_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.ElabAgree.Conversion.conversion_refusal_cut_run

/-- info: 'Solidity.ElabAgree.Conversion.conversion_cut_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.ElabAgree.Conversion.conversion_cut_run

/-- info: 'Solidity.ElabAgree.Conversion.argument_cut_run' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Solidity.ElabAgree.Conversion.argument_cut_run

end Solidity.Examples.ElabTotal.HoistConversionConditional
