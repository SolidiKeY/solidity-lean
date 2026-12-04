import Solidity.Automation.LeafReflection

/-! Checked leaf acceptance and preservation of the original fallback. -/
namespace Solidity.Examples.Automation.LeafReflectionKernel
open Solidity.Automation Decide
variable {C : Contract}

/-- Any accepted selected leaf is valid in every typed state. -/
theorem accepted_valid {drop : LFml C → Bool} {ψ : Fml C []}
    (h : Leaf.check drop ψ = some true) : Fml.Valid ψ :=
  Leaf.check_valid h

/-- Every acceptance of the original closer survives premise selection. -/
theorem fallback_accepts {drop : LFml C → Bool} {ψ : Fml C []}
    (h : Seq.checkCore ψ = some true) : Leaf.check drop ψ = some true :=
  Leaf.check_accepts h

/-- A refused candidate preserves the fallback result, including refusal. -/
theorem refused_preserves {candidate : Option Bool} {fallback : Unit → Option Bool}
    (h : candidate ≠ some true) : Leaf.prefer candidate fallback = fallback () :=
  Leaf.prefer_refusal h

example : Leaf.prefer (some false) (fun _ => some true) = some true := rfl
example : Leaf.prefer none (fun _ => some true) = some true :=
  Leaf.prefer_refusal (by decide)
example : Leaf.prefer (some true) (fun _ => none) = some true := rfl

/-- The premise-free checker closes a literal terminal leaf. -/
example : Leaf.check (C := C) Leaf.dropAll .tt = some true := rfl

example : Leaf.check (C := C) Leaf.dropTrue .tt = some true := rfl

end Solidity.Examples.Automation.LeafReflectionKernel
