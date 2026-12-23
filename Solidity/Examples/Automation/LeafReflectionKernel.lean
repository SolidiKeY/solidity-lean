import Solidity.Automation.LeafReflection

/-! Checked leaf acceptance and preservation of the original fallback. -/
namespace Solidity.Examples.Automation.LeafReflectionKernel
open Solidity.Automation Decide
variable {C : Contract}

/-- A consumer can use every accepted leaf as a validity proof. -/
theorem accepted_consumer {P : Prop} {drop : LFml C → Bool} {ψ : Fml C []}
    (consume : Fml.Valid ψ → P) (h : Leaf.check drop ψ = some true) : P :=
  consume (Leaf.check_valid h)

/-- A consumer of selected acceptance retains the original closer's successes. -/
theorem fallback_consumer {P : Prop} {drop : LFml C → Bool} {ψ : Fml C []}
    (consume : Leaf.check drop ψ = some true → P)
    (h : Seq.checkCore ψ = some true) : P :=
  consume (Leaf.check_accepts h)

/-- Refusal preserves any property of the fallback result, including refusal. -/
theorem refused_consumer {P : Option Bool → Prop}
    {candidate : Option Bool} {fallback : Unit → Option Bool}
    (h : candidate ≠ some true) (fallback_ok : P (fallback ())) :
    P (Leaf.prefer candidate fallback) :=
  Eq.mpr (congrArg P (Leaf.prefer_refusal h)) fallback_ok

example : Leaf.prefer (some false) (fun _ => some true) = some true := rfl
example : Leaf.prefer none (fun _ => some true) = some true :=
  Leaf.prefer_refusal (by decide)
example : Leaf.prefer (some true) (fun _ => none) = some true := rfl

/-- The premise-free checker closes a literal terminal leaf. -/
example : Leaf.check (C := C) Leaf.dropAll .tt = some true := rfl

example : Leaf.check (C := C) Leaf.dropTrue .tt = some true := rfl

/-! ## Leaves that fold -/

/-- A consumer can use every accepted goal as a validity proof. -/
theorem walked_consumer {P : Prop} {steps : Nat} {φ : Fml C []}
    (consume : Fml.Valid φ → P) (h : Leaf.walked steps φ = true) : P :=
  consume (Leaf.walked_valid h)

/-- `1 = n`, on `uint` literals. -/
private def oneEq (n : Nat) : Fml C [] :=
  .eq (p := .uint) (.app0 (.lit (uintOfNat 1))) (.app0 (.lit (uintOfNat n)))

/-- Equal literals fold, whatever the premise in front of them. -/
example : Leaf.folded (C := C) (.imp (oneEq 2) (oneEq 1)) = true := rfl
/-- Different literals do not. -/
example : Leaf.folded (C := C) (.imp (oneEq 1) (oneEq 2)) = false := rfl
/-- A branch is refuted by its false condition, not by a true one. -/
example : Leaf.folded (C := C) (.imp (oneEq 2) .ff) = true := rfl
example : Leaf.folded (C := C) (.imp (oneEq 1) .ff) = false := rfl
/-- A goal with a true conclusion is closed, a false one refused. -/
example : Leaf.walked (C := C) 8 (.imp (oneEq 2) (oneEq 1)) = true := rfl
example : Leaf.walked (C := C) 8 (oneEq 2) = false := rfl
example : Leaf.walked (C := C) 8 .ff = false := rfl

end Solidity.Examples.Automation.LeafReflectionKernel
