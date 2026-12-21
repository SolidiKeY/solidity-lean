import Solidity.Correctness.Elab.HashCongruence
import Solidity.Correctness.Elab.KnotStable.HoistDecodeConditional

/-! Controls for conditional ERC-7201 cut agreement: refusals and literal
folds under an empty cut, the strictness of the single reached decrease, and
retained failures, outputs, states and memos. -/
namespace Solidity.Examples.ElabTotal.HoistERC7201Conditional
open Solidity ElabAgree
variable (C : Contract) [FreshNames]

/-- Succeeds only on the exact synthesized masking expression of `input`. -/
private def synthKnot : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)
  | .hoist (.binop .band (.call "uint256" [.call "keccak256" [.call "abi.encode"
      [.binop .subW (.call "uint256" [.call "keccak256" [.name "input"]]) (.num 1)]]])
      (.num n)) =>
    if n == 2 ^ 256 - 256 then pure ([], .name "slot") else throw "wrong mask"
  | .hoist _ => throw "wrong expression"
  | .stmt _ => throw "unexpected statement"
  | .callRet .. => throw "unexpected call"

/-- Ranks only the masking request low; every other request sits at the cutoff. -/
private def synthRank : ElabV2.Call → ElabScope → Nat
  | .hoist (.binop .band _ _), _ => 0
  | _, _ => 1

/-- The arity refusal survives an empty cut with no premise, at any state. -/
example (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) (a b : RawExpr) :
    erc7201WithKnot C (ElabV2.cut (fun _ _ => (0 : Nat)) 0 k) [a, b] sc st memo =
      .error "erc7201 takes one string argument" := by
  rw [hoistERC7201_cut_run C (fun _ _ => (0 : Nat)) 0 k sc st memo [a, b]
    (fun _ h => by cases h)]
  dsimp only [erc7201WithKnot]
  rw [hoistERC7201With_arity C _ [a, b] (fun _ h => by cases h)]
  rfl

/-- The empty argument list refuses identically. -/
example (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    erc7201WithKnot C (ElabV2.cut (fun _ _ => (0 : Nat)) 0 k) [] sc st memo =
      erc7201WithKnot C k [] sc st memo :=
  hoistERC7201_cut_run C (fun _ _ => (0 : Nat)) 0 k sc st memo []
    (fun _ h => by cases h)

/-- A literal folds under an empty cut: no callback is reached, and the
incoming context, counter and memo are returned unchanged. -/
example (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    erc7201WithKnot C (ElabV2.cut (fun _ _ => (0 : Nat)) 0 k)
      [RawExpr.bytesLit [1, 2]] sc st memo =
      .ok ((([], .num (ERC7201.root [1, 2]).val), st), memo) := by
  rw [hoistERC7201_cut_run C (fun _ _ => (0 : Nat)) 0 k sc st memo _
    (fun a ha hn => by cases ha; cases hn)]
  rfl

/-- Request form: only the masking request decreases, and the result is the
knot's exact output at the incoming state and memo. -/
example (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    hoistERC7201With C (fun e => ElabV2.cut synthRank 1 (synthKnot C) (.hoist e))
      [.name "input"] sc st memo = .ok ((([], .name "slot"), st), memo) := by
  rw [hoistERC7201Request_cut_run C synthRank 1 (synthKnot C) sc st memo _
    (fun a ha _ => by cases ha; exact Nat.zero_lt_one)]
  rfl

/-- Strictness control: cutting at the request's own rank refuses it. -/
example (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    hoistERC7201With C (fun e => ElabV2.cut synthRank 0 (synthKnot C) (.hoist e))
      [.name "input"] sc st memo = .error "" := by
  rfl

/-- A failing reached callback keeps its own error below the cut. -/
example (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    hoistERC7201With C (fun e => ElabV2.cut (fun _ _ => (0 : Nat)) 1
      (fun i => (throw "mask failed" : ElabM (ElabV2.Call.Res C i))) (.hoist e))
      [.name "input"] sc st memo = .error "mask failed" := by
  rw [hoistERC7201Request_cut_run C (fun _ _ => (0 : Nat)) 1 _ sc st memo _
    (fun _ _ _ => Nat.zero_lt_one)]
  rfl

/-- Production form at an arbitrary knot, argument, state and memo, with a
measure below the cutoff at every reached site. -/
example (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (args : List RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    erc7201WithKnot C (ElabV2.cut (fun _ _ => (0 : Nat)) 1 k) args sc st memo =
      erc7201WithKnot C k args sc st memo :=
  hoistERC7201_cut_run C (fun _ _ => (0 : Nat)) 1 k sc st memo args
    (fun _ _ _ _ _ => Nat.zero_lt_one)

end Solidity.Examples.ElabTotal.HoistERC7201Conditional
