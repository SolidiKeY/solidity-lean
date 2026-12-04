import Solidity.Automation.LeafSpine

/-! Generic consumption and regression controls for the structural leaf helper.
Acceptance proves validity; refusal makes no claim of invalidity. -/
namespace Solidity.Examples.Automation.LeafSpineKernel
open Solidity.Automation Decide
variable {C : Contract}

/-- An accepted consequent holds under every premise, in every typed state and
valuation. The premise is not evaluated by the structural checker. -/
theorem acceptedConsequent (P Q : LFml C) (h : Leaf.spine Q = true) :
    (LFml.imp P Q).Valid :=
  Leaf.spine_valid (φ := .imp P Q) h

example : Leaf.spine (C := C) (.eq .tt .tt) = true := rfl
example : Leaf.spine (C := C) (.eq (.lit (p := .bool) false) .tt) = false := rfl
example : Leaf.spine (C := C) (.eq (p := .uint) (.var 0) (.var 0)) = false := rfl
example : Leaf.spine (C := C) (.not .tt) = false := rfl
example : Leaf.spine (C := C) (.and .tt (.not .tt)) = false := rfl
example : Leaf.spine (C := C) (.imp (.not .tt) (.not .tt)) = false := rfl

end Solidity.Examples.Automation.LeafSpineKernel
