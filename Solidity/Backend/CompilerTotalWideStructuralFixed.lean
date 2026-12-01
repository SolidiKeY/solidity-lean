import Solidity.Backend.CompilerTotalWideStructuralFixedRecognition

/-! Fixed-copy certificates retain exactly the independent syntax guards. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Evm Solidity.Evm.Memory.Fixed Solidity.Goals
variable {C : Contract} {b : Nat}

private theorem fixedAliases_after {Γ : Ctx} (F : Frag Γ) :
    AliasEnv.ofFrag F.dropFragile = (AliasEnv.ofFrag F).after true := by
  have h := congrArg AliasEnv.ofFrag (AliasEnv.toFrag_after Γ (AliasEnv.ofFrag F) true)
  simpa only [AliasEnv.ofFrag_toFrag, AliasEnv.toFrag_ofFrag, if_true] using h.symm

private theorem fixedAliases_restrict {Γ Δ : Ctx} (F : Frag Δ) :
    AliasEnv.ofFrag (F.restrict Γ) = AliasEnv.restrict Γ Δ (AliasEnv.ofFrag F) := by
  have h := congrArg AliasEnv.ofFrag (AliasEnv.toFrag_restrict Γ Δ (AliasEnv.ofFrag F))
  simpa only [AliasEnv.ofFrag_toFrag, AliasEnv.toFrag_ofFrag] using h.symm

private theorem fixedAliases_meet {Γ : Ctx} (F G : Frag Γ) :
    AliasEnv.ofFrag (F.meet G) = (AliasEnv.ofFrag F).meet (AliasEnv.ofFrag G) := by
  have h := congrArg AliasEnv.ofFrag (AliasEnv.toFrag_meet Γ (AliasEnv.ofFrag F) (AliasEnv.ofFrag G))
  simpa only [AliasEnv.ofFrag_toFrag, AliasEnv.toFrag_ofFrag] using h.symm

mutual
theorem fixedMemoryStmtSyntax_of_cert : {Γ Δ : Ctx} → {F : Frag Γ} → {G : Frag Δ} →
    {s : Stmt C Γ Δ} → {code : List Instr} → StmtFrag b F G s code →
      FixedMemoryStmtSyntax (AliasEnv.ofFrag F) s (AliasEnv.ofFrag G)
  | _, _, _, _, _, _, .copy F dst src pointer hp hl hn =>
    .fixed (coreLocSyntax_of dst (by simpa only [AliasEnv.toFrag_ofFrag] using hl)) (pointerSyntax_of_cert hp) hn
  | _, _, _, _, _, _, .copyMem F dst src pointer hp hl hn =>
    .copy (coreLocSyntax_of dst (by simpa only [AliasEnv.toFrag_ofFrag] using hl)) (pointerSyntax_of_cert hp) hn
  | _, _, _, _, _, _, .arrayCopy F dst src pointer hp hl => by
    rw [fixedAliases_after]
    exact .array (coreLocSyntax_of dst (by simpa only [AliasEnv.toFrag_ofFrag] using hl)) (pointerSyntax_of_cert hp)
  | _, _, _, _, _, _, .structCopy F dst src pointer hp hl hf hst hfit =>
    .struct (coreLocSyntax_of dst (by simpa only [AliasEnv.toFrag_ofFrag] using hl)) (pointerSyntax_of_cert hp)
      ((primitiveFieldsSyntax_iff _).mpr hf) hst hfit
  | _, _, _, _, _, _, .dynamic F dst src pointer hp hl hn => by
    rw [fixedAliases_after]
    exact .dynamic hn (coreLocSyntax_of dst (by simpa only [AliasEnv.toFrag_ofFrag] using hl)) (pointerSyntax_of_cert hp)
  | _, _, _, _, _, _, .pad F dst src pointer hp hl hfit hk =>
    .pad hfit (coreLocSyntax_of dst (by simpa only [AliasEnv.toFrag_ofFrag] using hl)) (pointerSyntax_of_cert hp) hk
  | _, _, _, _, _, _, .require F c code hc =>
    .require (memoryValSyntax_of_cert (by simpa only [AliasEnv.toFrag_ofFrag] using hc))
  | _, _, _, _, _, _, .revert F => .revert _
  | _, _, _, _, _, _, .block body code hp => by
    rw [fixedAliases_restrict]
    exact .block (fixedMemoryProgSyntax_of_cert hp)
  | _, _, _, _, _, _, .ite c thn els cond left right hc ht he => by
    rw [fixedAliases_meet, fixedAliases_restrict, fixedAliases_restrict]
    exact .ite (memoryValSyntax_of_cert (by simpa only [AliasEnv.toFrag_ofFrag] using hc))
      (fixedMemoryProgSyntax_of_cert ht) (fixedMemoryProgSyntax_of_cert he)

theorem fixedMemoryProgSyntax_of_cert : {Γ Δ : Ctx} → {F : Frag Γ} → {G : Frag Δ} →
    {P : Prog C Γ Δ} → {code : List Instr} → ProgFrag b F G P code →
      FixedMemoryProgSyntax (AliasEnv.ofFrag F) P (AliasEnv.ofFrag G)
  | _, _, _, _, _, _, .nil F => .nil _
  | _, _, _, _, _, _, .cons hs hp =>
    .cons (fixedMemoryStmtSyntax_of_cert hs) (fixedMemoryProgSyntax_of_cert hp)
end

theorem fixedMemory_domain_iff (b : Nat) {Γ Δ : Ctx} (P : Prog C Γ Δ) :
    StructuralCoverage.BranchDomain .fixedMemory b P ↔
      ∃ r, AcceptedCoverage.candidate .fixedMemory b P = some r := by
  constructor
  · rintro ⟨L, hs⟩
    have h := hs.accepts (b := b)
    rw [AliasEnv.toFrag_initial] at h
    obtain ⟨out, ho, _⟩ := h
    exact ⟨.fixedMemory out, by simp only [AcceptedCoverage.candidate, ho, Option.map_some]⟩
  · rintro ⟨r, hr⟩
    obtain ⟨out, _, _⟩ := Option.map_eq_some_iff.mp hr
    have hs := fixedMemoryProgSyntax_of_cert out.cert
    have hi : AliasEnv.ofFrag (Frag.init Γ) = AliasEnv.initial Γ := by
      rw [← AliasEnv.toFrag_initial, AliasEnv.ofFrag_toFrag]
    rw [hi] at hs
    exact ⟨_, hs⟩

theorem fixedMemory_total : StructuralCoverage.BranchTotal .fixedMemory := by
  intro C Γ Δ b P
  refine ⟨fixedMemory_domain_iff b P, ?_⟩
  intro hs
  exact CompilerTotalWide.branch_total .fixedMemory C Γ Δ b P
    (Option.isSome_iff_exists.mpr ((fixedMemory_domain_iff b P).mp hs))

end Solidity.Backend.CompilerTotalWide.Structural
