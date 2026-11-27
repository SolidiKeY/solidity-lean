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

private def memoryD (ty : String) (d : ByteSrc) (off n : Nat) : ElabM (SProg C × String) :=
  match d.off, d.len? with
  | none, none =>
    if ty == "bytes" && d.d == "input" && off == 32 && n == 2 then pure ([], "decoded")
    else throw "unexpected decoder arguments"
  | _, _ => throw "unexpected memory bounds"

/-- `abi.decode(view, bytes)` reaches the byte callback with the slice base
and original head position, without hoisting or allocating a memory copy. -/
theorem slice_bytes_success (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo) :
    abiDecodeWith C (rejectH C) (rejectM C) (rejectS C) (echoD C) abiDecodeName
      [.call sliceViewName [.name "input", .num 0, .num 64], .name "bytes", .num 1, .num 2]
      sc st m = .ok ((([], .name "decoded"), st), m) := by
  rfl

/-- A nonzero view offset reaches the callback unchanged, even when that
callback rejects it; losing the view metadata would instead succeed. -/
theorem slice_offset_boundary (sc : ElabScope) (st : ECtx × Nat) (m : CallMemo) :
    abiDecodeWith C (rejectH C) (rejectM C) (rejectS C) (echoD C) abiDecodeName
      [.call sliceViewName [.name "input", .num 7, .num 64], .name "bytes", .num 1, .num 2]
      sc st m = .error "unexpected slice bounds" := by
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

/-- Exact view congruence permits arbitrary differences in all bypassed
callbacks and in byte decoding away from this successful request. -/
theorem slice_instantiated (sc : ElabScope) :
    Agree sc
      (abiDecodeWith C (rejectH C) (rejectM C) (rejectS C) (echoD C) abiDecodeName
        [.call sliceViewName [.name "input", .num 0, .num 64], .name "bytes", .num 1, .num 2])
      (abiDecodeWith C (fun e => pure ([],e)) (fun _ => pure ([],"different"))
        (fun _ => pure []) (fun _ _ _ _ => pure ([],"decoded")) abiDecodeName
        [.call sliceViewName [.name "input", .num 0, .num 64], .name "bytes", .num 1, .num 2]) := by
  apply abiDecodeWith_slice_bytes_agree
  · decide
  · rfl
  · exact agree_refl _ _

/-- The same exact view boundary preserves a byte callback's error; the two
byte callbacks may disagree on every nonmatching request. -/
theorem slice_error_instantiated (sc : ElabScope) :
    Agree sc
      (abiDecodeWith C (rejectH C) (rejectM C) (rejectS C) (echoD C) abiDecodeName
        [.call sliceViewName [.name "input", .num 0, .num 64], .name "string", .num 1, .num 2])
      (abiDecodeWith C (fun e => pure ([],e)) (fun _ => pure ([],"different"))
        (fun _ => pure []) (fun _ _ _ _ => throw "unexpected decoder arguments") abiDecodeName
        [.call sliceViewName [.name "input", .num 0, .num 64], .name "string", .num 1, .num 2]) := by
  apply abiDecodeWith_slice_bytes_agree
  · decide
  · rfl
  · exact agree_refl _ _

/-- Ordinary bytes flow from hoist's rewritten expression through memory's
returned name. Byte callbacks may disagree elsewhere; emitted prefixes remain
arbitrary complete programs. -/
theorem memory_instantiated (sc : ElabScope) (P Q R : SProg C) :
    Agree sc
      (abiDecodeWith C (fun _ => pure (P,.name "captured")) (fun _ => pure (Q,"input"))
        (rejectS C) (fun ty d off n => do let _ ← memoryD C ty d off n; pure (R,"decoded"))
        abiDecodeName [.name "payload", .name "bytes", .num 1, .num 2])
      (abiDecodeWith C (fun _ => pure (P,.name "captured")) (fun _ => pure (Q,"input"))
        (rejectS C) (fun _ _ _ _ => pure (R,"decoded"))
        abiDecodeName [.name "payload", .name "bytes", .num 1, .num 2]) := by
  apply abiDecodeWith_source_agree
  · intro _; exact agree_refl _ _
  · intro _ _ _ _; exact agree_refl _ _
  · intro _; exact agree_refl _ _
  · intro ty d ht _ hsrc
    cases ht
    cases hsrc with
    | view base o L h => cases h
    | memory p q b' data _ _ hq =>
      have he : data = "input" := congrArg Prod.snd hq.pure_value
      subst data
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
