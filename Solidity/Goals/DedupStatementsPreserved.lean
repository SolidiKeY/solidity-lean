import Solidity.Tools.Goal
import Solidity.Backend.PrimitivePackets.CheckedAdd.Source
import Solidity.Backend.PrimitivePackets.CheckedSub.Source
import Solidity.Backend.PrimitivePackets.CheckedMul.Source
import Solidity.Backend.PrimitivePackets.SignedCheckedAdd.Source
import Solidity.Backend.PrimitivePackets.SignedCheckedSub.Source
import Solidity.Backend.PrimitivePackets.SignedCheckedMul.Source

namespace Solidity.Goals

open Solidity.Backend.PrimitivePackets

/-- The explicit twelve source arithmetic cases approved for this contract.
Each homogeneous equality requires the specialized generic proof at the complete
existing per-case theorem type, including every binder and premise. -/
@[goal Solidity.Dedup.statements_preserved "t3-dedup-rollout"]
def dedupStatementsPreserved : Prop :=
  (@CheckedAdd.source_success =
    (fun {E Γ} G F fuel s a b x y hx hy ha hb fits =>
      CheckedBinary.source_success (E := E) (Γ := Γ) G F fuel s
        CheckedAdd.U .add (·+·) (by decide) (by decide)
        a b x y hx hy ha hb rfl fits)) ∧
  (@CheckedAdd.source_overflow =
    (fun {E Γ} G F fuel s a b x y hx hy ha hb overflow =>
      CheckedBinary.source_overflow (E := E) (Γ := Γ) G F fuel s
        CheckedAdd.U .add (·+·) (by decide) (by decide)
        a b x y hx hy ha hb rfl overflow)) ∧
  (@CheckedSub.source_success =
    (fun {E Γ} G F fuel s a b x y hx hy ha hb fits =>
      CheckedBinary.source_success (E := E) (Γ := Γ) G F fuel s
        CheckedSub.U .sub (·-·) (by decide) (by decide)
        a b x y hx hy ha hb rfl fits)) ∧
  (@CheckedSub.source_underflow =
    (fun {E Γ} G F fuel s a b x y hx hy ha hb overflow =>
      CheckedBinary.source_overflow (E := E) (Γ := Γ) G F fuel s
        CheckedSub.U .sub (·-·) (by decide) (by decide)
        a b x y hx hy ha hb rfl overflow)) ∧
  (@CheckedMul.source_success =
    (fun {E Γ} G F fuel s a b x y hx hy ha hb fits =>
      CheckedBinary.source_success (E := E) (Γ := Γ) G F fuel s
        CheckedMul.U .mul (·*·) (by decide) (by decide)
        a b x y hx hy ha hb rfl fits)) ∧
  (@CheckedMul.source_overflow =
    (fun {E Γ} G F fuel s a b x y hx hy ha hb overflow =>
      CheckedBinary.source_overflow (E := E) (Γ := Γ) G F fuel s
        CheckedMul.U .mul (·*·) (by decide) (by decide)
        a b x y hx hy ha hb rfl overflow)) ∧
  (@SignedCheckedAdd.source_success =
    (fun {E Γ} G F fuel s a b x y hx hy ha hb fits =>
      CheckedBinary.source_success (E := E) (Γ := Γ) G F fuel s
        SignedCheckedAdd.U .add (·+·) (by decide) (by decide)
        a b x y hx hy ha hb rfl fits)) ∧
  (@SignedCheckedAdd.source_overflow =
    (fun {E Γ} G F fuel s a b x y hx hy ha hb overflow =>
      CheckedBinary.source_overflow (E := E) (Γ := Γ) G F fuel s
        SignedCheckedAdd.U .add (·+·) (by decide) (by decide)
        a b x y hx hy ha hb rfl overflow)) ∧
  (@SignedCheckedSub.source_success =
    (fun {E Γ} G F fuel s a b x y hx hy ha hb fits =>
      CheckedBinary.source_success (E := E) (Γ := Γ) G F fuel s
        SignedCheckedSub.U .sub (·-·) (by decide) (by decide)
        a b x y hx hy ha hb rfl fits)) ∧
  (@SignedCheckedSub.source_overflow =
    (fun {E Γ} G F fuel s a b x y hx hy ha hb overflow =>
      CheckedBinary.source_overflow (E := E) (Γ := Γ) G F fuel s
        SignedCheckedSub.U .sub (·-·) (by decide) (by decide)
        a b x y hx hy ha hb rfl overflow)) ∧
  (@SignedCheckedMul.source_success =
    (fun {E Γ} G F fuel s a b x y hx hy ha hb fits =>
      CheckedBinary.source_success (E := E) (Γ := Γ) G F fuel s
        SignedCheckedMul.U .mul (·*·) (by decide) (by decide)
        a b x y hx hy ha hb rfl fits)) ∧
  (@SignedCheckedMul.source_overflow =
    (fun {E Γ} G F fuel s a b x y hx hy ha hb overflow =>
      CheckedBinary.source_overflow (E := E) (Γ := Γ) G F fuel s
        SignedCheckedMul.U .mul (·*·) (by decide) (by decide)
        a b x y hx hy ha hb rfl overflow))

end Solidity.Goals
