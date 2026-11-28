import Solidity.Goals.StructuralTotalWide
import Solidity.Backend.CompilerTotalWideReferenceRecognition
import Solidity.Backend.CompilerTotalWideReferenceArrays

/-! Structural reference-array branch totality with exact candidate and selected refusal bounds. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Goals Solidity.Evm
variable {C : Contract} {Γ Δ : Ctx}

theorem referenceArrays_domain_iff (b : Nat) (P : Prog C Γ Δ) :
    StructuralCoverage.BranchDomain .referenceArrays b P ↔
      ∃ r, AcceptedCoverage.candidate .referenceArrays b P = some r := by
  constructor
  · rintro ⟨L, hs⟩
    simp only [AcceptedCoverage.candidate]
    rw [← AliasEnv.toFrag_initial]
    obtain ⟨out, ho, _⟩ := hs.accepts
    exact ⟨.referenceArrays out, by rw [ho]; rfl⟩
  · rintro ⟨r, hr⟩
    simp only [AcceptedCoverage.candidate] at hr
    cases hm : Memory.ReferenceArrays.compileProg b (Frag.init Γ) P with
    | none => simp only [hm, Option.map_none, reduceCtorEq] at hr
    | some out =>
      refine ⟨AliasEnv.ofFrag out.frag, ?_⟩
      have h := referenceProgSyntax_of_cert out.cert
      simpa only [← AliasEnv.toFrag_initial, AliasEnv.ofFrag_toFrag] using h

/-- Full independent reference-array language admission and both H1658 refusal characterizations. -/
theorem referenceArrays_total : StructuralCoverage.BranchTotal .referenceArrays := by
  intro C Γ Δ b P
  refine ⟨referenceArrays_domain_iff b P, ?_⟩
  intro h
  exact CompilerTotalWide.branch_total .referenceArrays C Γ Δ b P
    (Option.isSome_iff_exists.mpr ((referenceArrays_domain_iff b P).mp h))

end Solidity.Backend.CompilerTotalWide.Structural
