import Solidity.Correctness.Elab.KnotStable.HoistDecodeConditional

/-! Controls exercise actual decoder producers, with observable state and memo
changes. They make no claim about execution of the generated EVM program. -/
namespace Solidity.Examples.ElabTotal.HoistDecodeConditional
open Solidity Semantics ElabAgree

private def C0 : Contract := { vars := [] }
private def full : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C0) :=
  fun i => match i with
  | .hoist e => do
    match e with
    | .call f [.name "input", .name "bytes", .num 0, .num 1] =>
      if f != abiDecodeName then throw "wrong generated callee"
    | _ => throw "wrong generated request"
    modify fun (Γ, n) => (("kept", .val .uint) :: Γ, n + 7)
    modifyThe CallMemo fun m => {m with starts := ("decoded", 19) :: m.starts}
    pure ([], .name "result")
  | .stmt _ => throw "first statement failed"
  | .callRet _ _ _ _ _ _ _ _ => throw "unexpected call"
private def rank (i : ElabV2.Call) (_ : ElabScope) : Nat :=
  match i with
  | .hoist _ => 0
  | .stmt (.eval []) => 0
  | _ => 1
private def below := ElabV2.cut rank 1 full

/- `abi.decode(input,bytes)` retains callback context, numbering and memo. -/
#guard match hoistDecode C0 below "abi.decode" [.name "input", .name "bytes"] {funs := []} ([], 3) {} with
  | .ok ((([], .name "result"), ([("kept", .val .uint)], 10)), memo) =>
    memo.starts == [("decoded", 19)]
  | _ => false

/- Removing the sole reached decrease changes the public result. -/
#guard match hoistDecode C0 (ElabV2.cut rank 0 full) "abi.decode"
    [.name "input", .name "bytes"] {funs := []} ([], 3) {} with
  | .error "" => true
  | _ => false

/-- The public tuple refusal reaches no callback, even with an empty cut. -/
example (sc : ElabScope) :
    Agree sc (hoistDecode C0 full "abi.decode" [.name "input", .tuple []])
      (hoistDecode C0 (ElabV2.cut rank 0 full) "abi.decode" [.name "input", .tuple []]) := by
  apply hoistDecode_public_cut_agree
  intro h
  cases h

/-- A failing first generated statement does not require the second decrease. -/
example (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    elabStmtsPWith C0 (fun s => full (.stmt s)) [.eval [], .revert] sc st memo =
      elabStmtsPWith C0 (fun s => below (.stmt s)) [.eval [], .revert] sc st memo := by
  apply decodeStmts_cut_run C0 rank 1 full
  intro s next nextMemo h
  rcases h with ⟨rfl, _, _⟩ | ⟨P, st', memo', he, _⟩
  · exact Nat.zero_lt_succ 0
  · cases he

private def shortBytes : ByteSrc := ByteSrc.mk "input" none (some (.num 0))
private def byteHook : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C0) :=
  fun i => match i with
  | .stmt (.require (.binop .ge (.num 0) (.num 32))) => do
    if (← get).2 != 9 then throw "wrong allocation state"
    throw "dynamic length requirement"
  | .stmt _ => throw "wrong generated statement"
  | .hoist _ => throw "unexpected byte hoist"
  | .callRet _ _ _ _ _ _ _ _ => throw "unexpected byte call"
private def byteRank (i : ElabV2.Call) (_ : ElabScope) : Nat :=
  match i with
  | .stmt (.require (.binop .ge (.num 0) (.num 32))) => 0
  | _ => 1

/- A zero-length dynamic view still emits the original requirement. Its
callback sees exactly four allocations and fails before all later statements. -/
#guard match abiDecodeBytesWith C0 (fun s => ElabV2.cut byteRank 1 byteHook (.stmt s))
    "bytes" shortBytes 0 1 {funs := []} ([], 5) {} with
  | .error "dynamic length requirement" => true
  | _ => false

/-- The dynamic-byte helper needs no decrease for its unreachable copy loop. -/
example :
    abiDecodeBytesWith C0 (fun s => byteHook (.stmt s)) "bytes" shortBytes 0 1 {funs := []} ([], 5) {} =
      abiDecodeBytesWith C0 (fun s => ElabV2.cut byteRank 1 byteHook (.stmt s))
        "bytes" shortBytes 0 1 {funs := []} ([], 5) {} := by
  apply decodeBytes_cut_run C0 byteRank 1 byteHook
  intro s next nextMemo h
  rcases h with ⟨rfl, _, _⟩ | ⟨P, st', memo', he, _⟩
  · exact Nat.zero_lt_succ 0
  · cases he

/-- Empty argument lists refuse at either dispatch name without any decrease. -/
example (f : String) (sc : ElabScope) :
    Agree sc (hoistDecode C0 full f [])
      (hoistDecode C0 (ElabV2.cut rank 0 full) f []) := by
  apply hoistDecode_refusal_cut_agree
  · intro _ b ty h
    cases h
  · intro _ b ty i n h
    cases h

end Solidity.Examples.ElabTotal.HoistDecodeConditional
