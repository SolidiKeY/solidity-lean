import Solidity.Tools.GoalPins.EncodeTerms

namespace Solidity.Examples.GoalPins.EncodeTerms

open Lean Solidity.Goals.GoalPinSpec Solidity.Goals Solidity.GoalPins.Encode

-- These executable checks exercise the concrete observations; the examples below
-- use the kernel-checked theorem under those observation equations.
#guard match GoalPinSpecV2.raw [] 0 (.lit (.natVal 7)) with
  | .ok (.natLit 7) => true
  | _ => false

#guard match GoalPinSpecV2.raw [] 1 (.bvar 0) with
  | .ok (.bvar 0) => true
  | _ => false

example (h : GoalPinSpecV2.raw [] 0 (.lit (.natVal 7)) = .ok (.natLit 7)) :
    ∃ bytes, Encoding.term 0 (.natLit 7) = some bytes :=
  raw_encodable [] 0 0 _ _ (by omega) h

example (h : GoalPinSpecV2.raw [] 1 (.bvar 0) = .ok (.bvar 0)) :
    ∃ bytes, Encoding.term 2 (.bvar 0) = some bytes :=
  raw_encodable [] 1 2 _ _ (by omega) h

example : ∃ bytes, GoalPinSpecV2.EncodingV2.encode
    (.node ⟨0, [], [], []⟩ []) = some bytes := by
  apply encode_from_labels
  intro lab children subtree
  cases subtree with
  | root => exact label_encodable _ (by simp)
  | descend member _ => simp at member

example : ∃ bytes, GoalPinSpecV2.EncodingV2.encode
    (.node ⟨0, [], [], []⟩ [.node ⟨1, [], [], []⟩ []]) = some bytes := by
  apply encode_from_labels
  intro lab children subtree
  cases subtree with
  | root => exact label_encodable _ (by simp)
  | descend member sub =>
    simp only [List.mem_singleton] at member
    subst_vars
    cases sub with
    | root => exact label_encodable _ (by simp)
    | descend member _ => simp at member

-- A nonempty syntax payload connects canonical terms, label bytes, and trees.
example : ∃ bytes, GoalPinSpecV2.EncodingV2.encode
    (.node ⟨2, [], [0, 0], [.natLit 7]⟩ []) = some bytes := by
  apply encode_from_labels
  intro lab children subtree
  cases subtree with
  | root =>
    apply label_encodable
    intro term member
    simp only [List.mem_singleton] at member
    subst term
    exact term_encodable [] _ _ rfl
  | descend member _ => simp at member

end Solidity.Examples.GoalPins.EncodeTerms
