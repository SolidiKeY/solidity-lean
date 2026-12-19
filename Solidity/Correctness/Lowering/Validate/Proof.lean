import Solidity.Goals.LowerLoopsValidated
import Solidity.Correctness.Lowering.Validate.Loops

/-! Proof of `Solidity.Goals.lowerLoopsValidated` by the loop validator `loops`. -/
namespace Solidity.Correctness.Lowering.Validate

/-- `loops` accepts the seven actual producer samples (kernel reduction). -/
theorem loops_accepts_samples (E : Source.Env) : Samples.Accepted loops E := by
  intro s hs
  simp only [Samples.all, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem lowerLoopsValidated_proof : Solidity.Goals.lowerLoopsValidated :=
  ⟨loops, loops.sound, validated_sound loops, validated_of_rejected loops, loops_accepts_samples⟩

end Solidity.Correctness.Lowering.Validate
