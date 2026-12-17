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

theorem empty : checkSuccess [] [] (.error .revert) :=
  ⟨rfl, .short rfl, rfl⟩

theorem empty_no_binders :
    observe (C := C) (H := []) Binders.nil (.success []) = .returned (.ok ((), [])) := rfl

theorem short : checkSuccess (List.replicate 31 0) [] (.error .revert) :=
  ⟨rfl, .short rfl, rfl⟩

theorem true_flag : checkSuccess (wordBytes 1) [⟨1, rfl⟩] (.ok ((true, ()), [])) :=
  ⟨rfl, .complete rfl, rfl⟩

theorem false_flag : checkSuccess (wordBytes 0) [⟨0, rfl⟩] (.ok ((false, ()), [])) :=
  ⟨rfl, .complete rfl, rfl⟩

theorem malformed : checkSuccess (wordBytes 2) [⟨2, rfl⟩] (.error .revert) :=
  ⟨rfl, .complete rfl, rfl⟩

theorem trailing : checkSuccess (wordBytes 1 ++ wordBytes 2 ++ [255])
    [⟨1, rfl⟩] (.ok ((true, ()), [])) :=
  ⟨rfl, .complete rfl, rfl⟩

private def checkFailure (data : List UInt8) (legacy : ExtResult)
    (expected : Observation C [] [.val .bool]) : Prop :=
  (deliver [(key, .failure data)] key).bind failureBytes = some data ∧
  successBytes (.failure data) = none ∧
  Compatible flag (.failure data) legacy ∧
  observe flag (.failure data) = expected

theorem empty_failure : checkFailure [] (.other []) (.other []) :=
  ⟨rfl, rfl, .other rfl, rfl⟩

theorem opaque_failure : checkFailure (wordBytes 1) (.other (wordBytes 1))
    (.other (wordBytes 1)) :=
  ⟨rfl, rfl, .other rfl, rfl⟩

theorem error_suffix : checkFailure (encodeError [42] ++ [255]) (.error [42]) (.error [42]) :=
  ⟨rfl, rfl, .error rfl, rfl⟩

theorem panic_suffix : checkFailure (encodePanic 17 ++ [255]) (.panic ⟨17, rfl⟩)
    (.panic ⟨17, rfl⟩) :=
  ⟨rfl, rfl, .panic rfl, rfl⟩

/-- A word-only table cannot justify arbitrary supplied success bytes. -/
theorem mismatched_word :
    ¬ Compatible flag (.success (wordBytes 1)) (.ok [⟨0, rfl⟩]) := by
  intro h
  have eq := observe_eq_intrinsic (C := C) (H := []) h
  change Observation.returned (C := C) (H := []) (ρ := [.val .bool])
    (.ok ((true, ()), [])) = .returned (.ok ((false, ()), [])) at eq
  cases eq

/-- info: 'Solidity.ExternalReturnDataV2.context_agreement' depends on axioms: [propext] -/
#guard_msgs in
#print axioms context_agreement

end Solidity.Examples.Correctness.ExternalReturnDataV2
