import Solidity.Correctness.Elab.AbiDecodeCongruence

namespace Solidity.Examples.ElabTotal.AbiDecodeCongruence

open Solidity Semantics ElabAgree

variable (C : Contract) [FreshNames]

private def rejectH (_ : RawExpr) : ElabM (SProg C × RawExpr) := throw "unused hoist"
private def rejectM (_ : RawExpr) : ElabM (SProg C × String) := throw "unused memory"
private def rejectS (_ : List RawStmt) : ElabM (SProg C) := throw "unused statements"
private def echoD (ty : String) (d : ByteSrc) (off n : Nat) : ElabM (SProg C × String) :=
  match d.off, d.len? with
  | none, some (.num 64) =>
    if ty == "bytes" && d.d == "input" && off == 32 && n == 2 then pure ([], "decoded")
    else throw "unexpected decoder arguments"
  | _, _ => throw "unexpected slice bounds"

/-- `abi.decode(view, bytes)` reaches the byte callback with the slice base
and original head position, without hoisting or allocating a memory copy. -/
theorem slice_bytes_success (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo) :
    abiDecodeWith C (rejectH C) (rejectM C) (rejectS C) (echoD C) abiDecodeName
      [.call sliceViewName [.name "input", .num 0, .num 64], .name "bytes", .num 1, .num 2]
      sc st m = .ok ((([], .name "decoded"), st), m) := by
  rfl

/-- The public agreement lemma permits the two hoists to disagree away from
its synthesized request, and preserves an arbitrary emitted program. -/
theorem public_instantiated (sc : ElabScope) (b : RawExpr) (P : SProg C) :
    Agree sc
      (abiDecodeWith C (fun _ => pure (P, .name "result"))
        (rejectM C) (rejectS C) (echoD C) "abi.decode" [b, .name "bytes"])
      (abiDecodeWith C (fun e => match e with
          | .call _ _ => pure (P, .name "result")
          | _ => throw "outside the request")
        (fun _ => pure ([], "unused")) (fun _ => pure []) (echoD C)
        "abi.decode" [b, .name "bytes"]) := by
  apply abiDecodeWith_public_agree
  intro _
  exact agree_refl _ _

/-- A malformed public call refuses before invoking any callback. -/
theorem public_arity_failure (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo) :
    abiDecodeWith C (rejectH C) (rejectM C) (rejectS C) (echoD C) "abi.decode" [] sc st m =
      .error "abi.decode(b, (T)) takes a byte string and a type" := by
  rfl

/-- An almost-slice whose base is not a name still invokes hoist, and
preserves that callback's error instead of treating it as a view. -/
theorem malformed_slice_failure (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo) :
    abiDecodeWith C (rejectH C) (rejectM C) (rejectS C) (echoD C) abiDecodeName
      [.call sliceViewName [.num 0, .num 0, .num 64], .name "bytes", .num 1, .num 2]
      sc st m = .error "unused hoist" := by
  rfl

end Solidity.Examples.ElabTotal.AbiDecodeCongruence
