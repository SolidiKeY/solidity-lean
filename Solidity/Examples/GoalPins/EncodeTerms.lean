import Solidity.Tools.GoalPins.EncodeTerms

namespace Solidity.Examples.GoalPins.EncodeTerms

open Lean Solidity.Goals.GoalPinSpec Solidity.Goals Solidity.GoalPins.Encode

example : ∃ bytes, Encoding.term 0 (.natLit 7) = some bytes := by
  apply raw_encodable [] 0 0 (.lit (.natVal 7)) (.natLit 7) (by omega)
  rfl

example : ∃ bytes, Encoding.term 2 (.bvar 0) = some bytes := by
  apply raw_encodable [] 1 2 (.bvar 0) (.bvar 0) (by omega)
  rfl

example : ∃ bytes, GoalPinSpecV2.EncodingV2.encode
    (.node ⟨0, [], [], []⟩ []) = some bytes := by
  apply encode_from_labels
  intro lab children subtree
  cases subtree with
  | root => exact label_encodable _ (by simp)
  | descend member _ => simp at member

end Solidity.Examples.GoalPins.EncodeTerms
