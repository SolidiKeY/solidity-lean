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

end Solidity.Examples.Automation.LeafReflectionKernel
