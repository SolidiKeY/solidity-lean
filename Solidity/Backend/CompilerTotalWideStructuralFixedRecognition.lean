import Solidity.Backend.CompilerTotalWideStructuralConstruction
import Solidity.Backend.CompilerTotalWideStructuralMemoryValues

/-! Fixed-memory syntax recognizes the exact copy forms and alias transitions. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Evm Solidity.Evm.Memory.Fixed
variable {C : Contract} {b : Nat}

mutual
theorem FixedMemoryStmtSyntax.accepts : {Γ Δ : Ctx} → {K L : AliasEnv} →
    {s : Stmt C Γ Δ} → FixedMemoryStmtSyntax K s L → ∃ out,
      compileStmt b (AliasEnv.toFrag Γ K) s = some out ∧ out.frag = AliasEnv.toFrag Δ L
  | _, _, _, _, _, .array hl hp => by
    obtain ⟨ptr, ep⟩ := hp.accepts b
    have el := hl.accepts
    change ∃ out, Option.bind (Memory.compilePtr b _) _ = some out ∧ _
    rw [ep]; simp only [Option.bind_some]; rw [dif_pos el]
    exact ⟨_, rfl, (AliasEnv.toFrag_after _ _ true).symm⟩
  | _, _, _, _, _, .struct hl hp hf hst hfit => by
    obtain ⟨ptr, ep⟩ := hp.accepts b
    have el := hl.accepts
    have ef := (primitiveFieldsSyntax_iff _).mp hf
    change ∃ out, (if _ : locIn _ false _ = true then _ else none) = some out ∧ _
    rw [dif_pos el]
    change ∃ out, (if _ : Memory.primitiveMembers _ = true then _ else none) = some out ∧ _
    rw [dif_pos ef]
    change ∃ out, (if _ : static _ = true then _ else none) = some out ∧ _
    rw [dif_pos hst]
    change ∃ out, (if _ : _ < W then _ else none) = some out ∧ _
    rw [dif_pos hfit]
    change ∃ out, Option.bind (Memory.compilePtr b _) _ = some out ∧ _
    rw [ep]; exact ⟨_, rfl, rfl⟩
  | _, _, _, _, _, .fixed hl hp hn => by
    obtain ⟨ptr, ep⟩ := hp.accepts b
    have el := hl.accepts
    change ∃ out, (if _ : _ < W then _ else none) = some out ∧ _
    rw [dif_pos hn]
    change ∃ out, Option.bind (Memory.compilePtr b _) _ = some out ∧ _
    rw [ep]; simp only [Option.bind_some]; rw [dif_pos el]
    exact ⟨_, rfl, rfl⟩
  | _, _, _, _, _, .copy hl hp hn => by
    obtain ⟨ptr, ep⟩ := hp.accepts b
    have el := hl.accepts
    change ∃ out, (if _ : _ < W then _ else none) = some out ∧ _
    rw [dif_pos hn]
    change ∃ out, Option.bind (Memory.compilePtr b _) _ = some out ∧ _
    rw [ep]; simp only [Option.bind_some]; rw [dif_pos el]
    exact ⟨_, rfl, rfl⟩
  | _, _, _, _, _, .dynamic hn hl hp => by
    obtain ⟨ptr, ep⟩ := hp.accepts b
    have el := hl.accepts
    change ∃ out, Option.bind (Memory.compilePtr b _) _ = some out ∧ _
    rw [ep]; simp only [Option.bind_some]; rw [dif_pos el]
    exact ⟨_, rfl, (AliasEnv.toFrag_after _ _ true).symm⟩
  | _, _, _, _, _, .pad hfit hl hp hk => by
    obtain ⟨ptr, ep⟩ := hp.accepts b
    have el := hl.accepts
    change ∃ out, (if _ : _ < W then _ else none) = some out ∧ _
    rw [dif_pos hk]
    change ∃ out, Option.bind (Memory.compilePtr b _) _ = some out ∧ _
    rw [ep]; simp only [Option.bind_some]; rw [dif_pos el]
    exact ⟨_, rfl, rfl⟩
  | _, _, _, _, _, .require hc => by
    obtain ⟨out, ho⟩ := hc.accepts b
    dsimp only [Memory.Fixed.compileStmt]
    rw [ho]; exact ⟨_, rfl, rfl⟩
  | _, _, _, _, _, .revert K => ⟨_, rfl, rfl⟩
  | _, _, _, _, _, .block hb => by
    obtain ⟨body, eb, hF⟩ := hb.accepts
    dsimp only [Memory.Fixed.compileStmt]
    rw [eb]; refine ⟨_, rfl, ?_⟩
    simpa only [hF] using (AliasEnv.toFrag_restrict _ _ _).symm
  | _, _, _, _, _, .ite hc ht he => by
    obtain ⟨cond, ec⟩ := hc.accepts b
    obtain ⟨left, et, hL⟩ := ht.accepts
    obtain ⟨right, ee, hR⟩ := he.accepts
    dsimp only [Memory.Fixed.compileStmt]
    rw [ec]; rw [et]; rw [ee]
    refine ⟨_, rfl, ?_⟩
    simp only [hL, hR, AliasEnv.toFrag_meet, AliasEnv.toFrag_restrict]

theorem FixedMemoryProgSyntax.accepts : {Γ Δ : Ctx} → {K L : AliasEnv} →
    {P : Prog C Γ Δ} → FixedMemoryProgSyntax K P L → ∃ out,
      compileProg b (AliasEnv.toFrag Γ K) P = some out ∧ out.frag = AliasEnv.toFrag Δ L
  | _, _, _, _, _, .nil K => ⟨_, rfl, rfl⟩
  | _, _, _, _, _, .cons hs hp => by
    obtain ⟨⟨F, code, cert⟩, eh, hF⟩ := hs.accepts
    dsimp only [CompiledStmt.frag] at hF
    subst F
    obtain ⟨tail, et, hG⟩ := hp.accepts
    dsimp only [Memory.Fixed.compileProg]
    rw [eh]; simp only [Option.bind_eq_bind, Option.bind_some]; rw [et]
    exact ⟨_, rfl, hG⟩
end

end Solidity.Backend.CompilerTotalWide.Structural
