import Solidity.Backend.CompilerTotalWideStructuralConstructionRecognition

/-! Construction syntax is exactly the branch language, with public acceptance and resource bounds. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Evm Solidity.Evm.Memory.Construction Solidity.Goals
variable {C : Contract} {b : Nat}

theorem ConstructionProgSyntax.accepts : {Γ Δ : Ctx} → {K L : AliasEnv} →
    {P : Prog C Γ Δ} → ConstructionProgSyntax b K P L → ∃ out,
      compileProg b (AliasEnv.toFrag Γ K) P = some out ∧ out.frag = AliasEnv.toFrag Δ L
  | _, _, _, _, _, .nil K => ⟨_, rfl, rfl⟩
  | _, _, _, _, _, .cons hs hp => by
    obtain ⟨⟨F, code, cert⟩, eh, hF⟩ := hs.accepts
    dsimp only [CompiledStmt.frag] at hF
    subst F
    obtain ⟨tail, et, hG⟩ := hp.accepts
    dsimp only [Memory.Construction.compileProg]
    rw [eh]; simp only [Option.bind_eq_bind, Option.bind_some]; rw [et]
    exact ⟨_, rfl, hG⟩

theorem constructionProgSyntax_of : {Γ Δ : Ctx} → (P : Prog C Γ Δ) →
    ∀ K (out : CompiledProg b (AliasEnv.toFrag Γ K) P),
      compileProg b (AliasEnv.toFrag Γ K) P = some out →
      ConstructionProgSyntax b K P (AliasEnv.ofFrag out.frag)
  | _, _, .nil, K, out, he => by
    cases he
    simpa only [AliasEnv.ofFrag_toFrag] using ConstructionProgSyntax.nil (C := C) (b := b) K
  | _, _, .cons s P, K, out, he => by
    dsimp only [Memory.Construction.compileProg] at he
    cases hs : compileStmt b (AliasEnv.toFrag _ K) s with
    | none => simp only [hs, Option.bind_eq_bind, Option.bind_none, reduceCtorEq] at he
    | some head =>
      cases hp : compileProg b head.frag P with
      | none => simp only [hs, hp, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at he
      | some tail =>
        simp only [hs, hp, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at he
        cases he
        have ht := constructionProgSyntax_of P (AliasEnv.ofFrag head.frag)
        rw [AliasEnv.toFrag_ofFrag] at ht
        exact .cons (constructionStmtSyntax_of head hs) (ht tail hp)

theorem construction_domain_iff (b : Nat) {Γ Δ : Ctx} (P : Prog C Γ Δ) :
    StructuralCoverage.BranchDomain .construction b P ↔
      ∃ r, AcceptedCoverage.candidate .construction b P = some r := by
  constructor
  · rintro ⟨L, hs⟩
    have h := hs.accepts
    rw [AliasEnv.toFrag_initial] at h
    obtain ⟨out, ho, _⟩ := h
    exact ⟨.construction out, by simp only [AcceptedCoverage.candidate, ho, Option.map_some]⟩
  · rintro ⟨r, hr⟩
    obtain ⟨out, ho, _⟩ := Option.map_eq_some_iff.mp hr
    have hs := constructionProgSyntax_of (b := b) P (AliasEnv.initial Γ)
    rw [AliasEnv.toFrag_initial] at hs
    exact ⟨_, hs out ho⟩

theorem construction_total : StructuralCoverage.BranchTotal .construction := by
  intro C Γ Δ b P
  refine ⟨construction_domain_iff b P, ?_⟩
  intro hs
  exact CompilerTotalWide.branch_total .construction C Γ Δ b P
    (Option.isSome_iff_exists.mpr ((construction_domain_iff b P).mp hs))

end Solidity.Backend.CompilerTotalWide.Structural
