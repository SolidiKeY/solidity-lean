import Solidity.Goals.VerifierPackageIndependent

/-! The plan goal `verifierPackageIndependent`: the snapshot reports no crossing, so the
boundary theorem `closed` and `compiler_outside_or_reported` give the goal. -/

namespace Solidity.Controls.VerifierPackage

/-- The snapshot reports no crossing (kernel-checked). -/
theorem crossings_nil : crossings = [] := by decide

theorem independent : Solidity.Goals.verifierPackageIndependent :=
  ⟨closed, fun name classified isMember => by
    obtain ⟨_, _, listed⟩ := compiler_outside_or_reported name classified isMember
    rw [crossings_nil] at listed
    exact List.not_mem_nil listed⟩

#record_axioms independent

end Solidity.Controls.VerifierPackage
