import Solidity.Semantics.ExternalReturnDataV2

/-! Kernel checks of the H11226 producer and both consumer views. -/
namespace Solidity.Examples.Correctness.ExternalReturnDataV2
open Semantics Solidity.ExternalReturnDataV2

private def C : Contract := contract!{}
private def flag : Binders [.val .bool] := Binders.nil.snoc .bool (Var.ofName "b")
private def key : ExtKey := ⟨⟨1, rfl⟩, "f", []⟩

private def checkSuccess (data : List UInt8) (vs : List Word)
    (expected : TRes (TEnv C [] [.val .bool] × List Word)) : Prop :=
  (deliver [(key, .success data)] key).bind successBytes = some data ∧
  Compatible flag (.success data) (.ok vs) ∧
  observe (C := C) (H := []) flag (.success data) = .returned expected

/-- Check the read once, then use agreement to transport the expected result. -/
private theorem checkedSuccess {data vs expected}
    (compat : Compatible flag (.success data) (.ok vs))
    (decoded : intrinsic (C := C) (H := []) flag (.ok vs) = .returned expected) :
    checkSuccess data vs expected :=
  ⟨(delivered_success (key := key) rfl).1, compat,
    (observe_eq_intrinsic compat).trans decoded⟩

theorem empty : checkSuccess [] [] (.error .revert) :=
  checkedSuccess (.short rfl) rfl

theorem empty_no_binders :
    observe (C := C) (H := []) Binders.nil (.success []) = .returned (.ok ((), [])) := rfl

theorem short : checkSuccess (List.replicate 31 0) [] (.error .revert) :=
  checkedSuccess (.short rfl) rfl

theorem true_flag : checkSuccess (wordBytes 1) [⟨1, rfl⟩] (.ok ((true, ()), [])) :=
  checkedSuccess (.complete rfl) rfl

theorem false_flag : checkSuccess (wordBytes 0) [⟨0, rfl⟩] (.ok ((false, ()), [])) :=
  checkedSuccess (.complete rfl) rfl

theorem malformed : checkSuccess (wordBytes 2) [⟨2, rfl⟩] (.error .revert) :=
  checkedSuccess (.complete rfl) rfl

theorem trailing : checkSuccess (wordBytes 1 ++ wordBytes 2 ++ [255])
    [⟨1, rfl⟩] (.ok ((true, ()), [])) :=
  checkedSuccess (.complete rfl) rfl

private def checkFailure (data : List UInt8) (legacy : ExtResult)
    (expected : Observation C [] [.val .bool]) : Prop :=
  (deliver [(key, .failure data)] key).bind failureBytes = some data ∧
  successBytes (.failure data) = none ∧
  Compatible flag (.failure data) legacy ∧
  observe flag (.failure data) = expected

private theorem checkedFailure {data legacy}
    (compat : Compatible flag (.failure data) legacy) :
    checkFailure data legacy (intrinsic flag legacy) :=
  ⟨(delivered_failure (key := key) rfl).1, rfl, compat, observe_eq_intrinsic compat⟩

theorem empty_failure : checkFailure [] (.other []) (.other []) :=
  checkedFailure (.other rfl)

theorem opaque_failure : checkFailure (wordBytes 1) (.other (wordBytes 1))
    (.other (wordBytes 1)) :=
  checkedFailure (.other rfl)

theorem error_suffix : checkFailure (encodeError [42] ++ [255]) (.error [42]) (.error [42]) :=
  checkedFailure (.error rfl)

theorem panic_suffix : checkFailure (encodePanic 17 ++ [255]) (.panic ⟨17, rfl⟩)
    (.panic ⟨17, rfl⟩) :=
  checkedFailure (.panic rfl)

/-- A success with the true word is not a failure with the same bytes. -/
theorem success_not_failure : Response.success (wordBytes 1) ≠ .failure (wordBytes 1) :=
  success_ne_failure _ _

/-- The trailing success reaches the decoder with every supplied byte. -/
theorem trailing_decoded :
    observe (C := C) (H := []) flag (.success (wordBytes 1 ++ wordBytes 2 ++ [255])) =
      .returned (ExternalReturnBytes.decode flag (wordBytes 1 ++ wordBytes 2 ++ [255])) :=
  observe_success flag _

/-- A failure cannot be paired with a legacy word result. -/
theorem failure_not_words : ¬ Compatible flag (.failure (wordBytes 1)) (.ok [⟨1, rfl⟩]) := nofun

/-- A success cannot be paired with a legacy error. -/
theorem success_not_error : ¬ Compatible flag (.success (wordBytes 1)) (.error [42]) := nofun

/-- Error bytes cannot be paired with an opaque legacy failure. -/
theorem error_not_other :
    ¬ Compatible flag (.failure (encodeError [42])) (.other (encodeError [42])) := by
  intro h
  cases h with
  | other view => cases view

/-- The same bytes as a failure never decode as the true flag. -/
theorem failure_not_true : observe (C := C) (H := []) flag (.failure (wordBytes 1)) ≠
    .returned (.ok ((true, ()), [])) :=
  observe_failure_ne_returned flag _ _

/-- A word-only table cannot justify arbitrary supplied success bytes. -/
theorem mismatched_word :
    ¬ Compatible flag (.success (wordBytes 1)) (.ok [⟨0, rfl⟩]) := by
  intro h
  have eq := true_flag.2.2.symm.trans (observe_eq_intrinsic h)
  change Observation.returned (C := C) (H := []) (ρ := [.val .bool])
    (.ok ((true, ()), [])) = .returned (.ok ((false, ()), [])) at eq
  cases eq

/-- The same trailing payload agrees at the frame's transaction lookup. -/
theorem trailing_context {K : Type} {contracts : K → Contract}
    (w : ContractWorld.World contracts) (self : ContractWorld.Address) :
    let ctx : ContractWorld.Context := { sender := self, ext := [(key, .ok [⟨1, rfl⟩])] }
    let producer : Producer := [(key, .success (wordBytes 1 ++ wordBytes 2 ++ [255]))]
    (deliver producer key).map (observe (C := C) (H := []) flag) =
      (lookupBy key (ctx.tx w self).ext).map (intrinsic flag) := by
  intro ctx producer
  exact context_agreement ctx w self producer key
    (raw := .success (wordBytes 1 ++ wordBytes 2 ++ [255]))
    (legacy := .ok [⟨1, rfl⟩]) rfl rfl trailing.2.1

end Solidity.Examples.Correctness.ExternalReturnDataV2
