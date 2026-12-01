import Solidity.Backend.CompilerTotalWideStructuralReferencePointers
import Solidity.Goals.StructuralTotalWide
import Solidity.Backend.CompilerTotalWideCommon

/-! Independent reference-array statement/program recognition and exact public boundary. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Evm Solidity.Evm.Memory.ReferenceArrays
open Solidity.Evm.Memory (compileRefPtr)
open Solidity.Goals
variable {C : Contract} {b : Nat}

theorem ReferenceArrayStmtSyntax.accepts {Γ Δ : Ctx} {K L : AliasEnv} {s : Stmt C Γ Δ}
    (h : ReferenceArrayStmtSyntax K s L) : ∃ out,
    compileStmt b (AliasEnv.toFrag Γ K) s = some out ∧ out.frag = AliasEnv.toFrag Δ L := by
  cases h with
  | rebind i hp =>
    obtain ⟨out, ho⟩ := (referencePointerSyntax_iff b _).mp hp
    change ∃ result, Option.bind (compileRefPtr b (AliasEnv.toFrag _ K) _) _ = some result ∧ _
    rw [ho]
    exact ⟨_, rfl, rfl⟩
  | reference hp hv hi =>
    obtain ⟨parent, ep⟩ := (referencePointerSyntax_iff b _).mp hp
    obtain ⟨value, ev⟩ := (referencePointerSyntax_iff b _).mp hv
    change ∃ result, Option.bind (compileRefPtr b (AliasEnv.toFrag _ K) _) _ = some result ∧ _
    rw [ep]
    simp only [Option.bind_some]
    rw [ev]
    simp only [hi.accepts, dif_pos]
    exact ⟨_, rfl, rfl⟩
  | primitive hp hv hi =>
    obtain ⟨parent, ep⟩ := (referencePointerSyntax_iff b _).mp hp
    change ∃ result, Option.bind (compileRefPtr b (AliasEnv.toFrag _ K) _) _ = some result ∧ _
    rw [ep]
    simp only [Option.bind_some, hv.accepts, hi.accepts, dif_pos]
    exact ⟨_, rfl, rfl⟩

theorem referenceArrayStmtSyntax_of_cert {Γ Δ : Ctx} {K : AliasEnv} {G : Frag Δ}
    {s : Stmt C Γ Δ} {code : List Instr}
    (h : StmtFrag b (AliasEnv.toFrag Γ K) G s code) :
    ReferenceArrayStmtSyntax K s (AliasEnv.ofFrag G) := by
  cases h with
  | rebind F dst src code hs =>
    simpa only [AliasEnv.ofFrag_toFrag] using
      ReferenceArrayStmtSyntax.rebind dst (referencePointerSyntax_of_cert hs)
  | reference F dst src pointer value hd hs i hi =>
    simpa only [AliasEnv.ofFrag_toFrag] using
      ReferenceArrayStmtSyntax.reference (referencePointerSyntax_of_cert hd)
        (referencePointerSyntax_of_cert hs) (coreValSyntax_of i hi)
  | primitive F dst pointer hd v hv i hi =>
    simpa only [AliasEnv.ofFrag_toFrag] using
      ReferenceArrayStmtSyntax.primitive (referencePointerSyntax_of_cert hd)
        (coreValSyntax_of v hv) (coreValSyntax_of i hi)

theorem ReferenceArrayProgSyntax.accepts : {Γ Δ : Ctx} → {K L : AliasEnv} →
    {P : Prog C Γ Δ} → ReferenceArrayProgSyntax K P L → ∃ out,
      compileProg b (AliasEnv.toFrag Γ K) P = some out ∧ out.frag = AliasEnv.toFrag Δ L
  | _, _, _, _, _, .nil K => ⟨_, rfl, rfl⟩
  | _, _, _, _, _, .cons hs hp => by
    obtain ⟨⟨F, code, cert⟩, eh, hF⟩ := hs.accepts (b := b)
    dsimp only [CompiledStmt.frag] at hF
    subst F
    obtain ⟨tail, et, hG⟩ := hp.accepts
    dsimp only [Memory.ReferenceArrays.compileProg]
    rw [eh]; simp only [Option.bind_eq_bind, Option.bind_some]; rw [et]
    exact ⟨_, rfl, hG⟩

theorem referenceArrayProgSyntax_of_cert {Γ Δ : Ctx} {F : Frag Γ} {G : Frag Δ}
    {P : Prog C Γ Δ} {code : List Instr} (h : ProgFrag b F G P code) :
    ReferenceArrayProgSyntax (AliasEnv.ofFrag F) P (AliasEnv.ofFrag G) := by
  induction h with
  | nil F => exact .nil _
  | cons hs hp ih =>
    exact .cons (referenceArrayStmtSyntax_of_cert (by
      simpa only [AliasEnv.toFrag_ofFrag] using hs)) ih

theorem referenceArrays_domain_iff (b : Nat) {Γ Δ : Ctx} (P : Prog C Γ Δ) :
    StructuralCoverage.BranchDomain .referenceArrays b P ↔
      ∃ r, AcceptedCoverage.candidate .referenceArrays b P = some r := by
  constructor
  · rintro ⟨L, hs⟩
    have h := hs.accepts (b := b)
    rw [AliasEnv.toFrag_initial] at h
    obtain ⟨out, ho, _⟩ := h
    exact ⟨.referenceArrays out, by simp only [AcceptedCoverage.candidate, ho, Option.map_some]⟩
  · rintro ⟨r, hr⟩
    obtain ⟨out, _, _⟩ := Option.map_eq_some_iff.mp hr
    have hs := referenceArrayProgSyntax_of_cert out.cert
    have hi : AliasEnv.ofFrag (Frag.init Γ) = AliasEnv.initial Γ := by
      rw [← AliasEnv.toFrag_initial, AliasEnv.ofFrag_toFrag]
    rw [hi] at hs
    exact ⟨_, hs⟩

theorem referenceArrays_total : StructuralCoverage.BranchTotal .referenceArrays := by
  intro C Γ Δ b P
  refine ⟨referenceArrays_domain_iff b P, ?_⟩
  intro hs
  exact CompilerTotalWide.branch_total .referenceArrays C Γ Δ b P
    (Option.isSome_iff_exists.mpr ((referenceArrays_domain_iff b P).mp hs))

end Solidity.Backend.CompilerTotalWide.Structural
