import Solidity.Backend.CompilerTotalWideReferencePointers
import Solidity.Evm.MemoryRefArrayCompile

/-! Exact reference-array statement and program graphs under arbitrary alias knowledge. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Evm.Memory.ReferenceArrays
variable {C : Contract} {b : Nat}

theorem ReferenceArrayStmtSyntax.accepts {Γ Δ : Ctx} {K L : AliasEnv} {s : Stmt C Γ Δ}
    (h : ReferenceArrayStmtSyntax K s L) : ∃ out,
    compileStmt b (AliasEnv.toFrag Γ K) s = some out ∧ out.frag = AliasEnv.toFrag Δ L := by
  cases h with
  | rebind i hq =>
    obtain ⟨out, ho⟩ := hq.accepts b
    dsimp only [compileStmt]
    rw [ho]
    exact ⟨_, rfl, rfl⟩
  | reference hq hv hi =>
    obtain ⟨parent, hp⟩ := hq.accepts b
    obtain ⟨value, hv'⟩ := hv.accepts b
    dsimp only [compileStmt]
    rw [hp]
    dsimp only [bind, Option.bind]
    rw [hv']
    dsimp only [bind, Option.bind]
    rw [dif_pos hi.accepts]
    exact ⟨_, rfl, rfl⟩
  | primitive hq hv hi =>
    obtain ⟨parent, hp⟩ := hq.accepts b
    dsimp only [compileStmt]
    rw [hp]
    dsimp only [bind, Option.bind]
    rw [dif_pos hv.accepts, dif_pos hi.accepts]
    exact ⟨_, rfl, rfl⟩

theorem ReferenceArrayProgSyntax.accepts : {Γ Δ : Ctx} → {K L : AliasEnv} → {P : Prog C Γ Δ} →
    ReferenceArrayProgSyntax K P L → ∃ out,
      compileProg b (AliasEnv.toFrag Γ K) P = some out ∧ out.frag = AliasEnv.toFrag Δ L
  | _, _, _, _, _, .nil _ => ⟨_, rfl, rfl⟩
  | _, _, _, _, _, .cons hs hp => by
    obtain ⟨⟨F, head, cert⟩, es, hs⟩ := hs.accepts (b := b)
    dsimp only at hs
    subst F
    obtain ⟨tail, ep, hp⟩ := hp.accepts
    dsimp only [compileProg]
    rw [es]
    dsimp only [bind, Option.bind]
    rw [ep]
    exact ⟨_, rfl, hp⟩

theorem referenceStmtSyntax_of_cert {Γ Δ : Ctx} {F : Evm.Frag Γ} {G : Evm.Frag Δ}
    {s : Stmt C Γ Δ} {code : List Evm.Instr} (h : StmtFrag b F G s code) :
    ReferenceArrayStmtSyntax (AliasEnv.ofFrag F) s (AliasEnv.ofFrag G) := by
  cases h with
  | rebind F dst src code hs =>
    exact .rebind dst (referencePointerSyntax_of_cert (by simpa only [AliasEnv.toFrag_ofFrag] using hs))
  | reference F dst src pointer value hd hs i hi =>
    exact .reference
      (referencePointerSyntax_of_cert (by simpa only [AliasEnv.toFrag_ofFrag] using hd))
      (referencePointerSyntax_of_cert (by simpa only [AliasEnv.toFrag_ofFrag] using hs))
      (coreValSyntax_of i (by simpa only [AliasEnv.toFrag_ofFrag] using hi))
  | primitive F dst pointer hd v hv i hi =>
    exact .primitive
      (referencePointerSyntax_of_cert (by simpa only [AliasEnv.toFrag_ofFrag] using hd))
      (coreValSyntax_of v (by simpa only [AliasEnv.toFrag_ofFrag] using hv))
      (coreValSyntax_of i (by simpa only [AliasEnv.toFrag_ofFrag] using hi))

theorem referenceProgSyntax_of_cert {Γ Δ : Ctx} {F : Evm.Frag Γ} {G : Evm.Frag Δ}
    {P : Prog C Γ Δ} {code : List Evm.Instr} (h : ProgFrag b F G P code) :
    ReferenceArrayProgSyntax (AliasEnv.ofFrag F) P (AliasEnv.ofFrag G) := by
  induction h with
  | nil F => exact .nil _
  | cons hs hp ih => exact .cons (referenceStmtSyntax_of_cert hs) ih

theorem referenceStmtSyntax_iff {Γ Δ : Ctx} (K L : AliasEnv) (s : Stmt C Γ Δ) :
    ReferenceArrayStmtSyntax K s L ↔ ∃ out,
      compileStmt b (AliasEnv.toFrag Γ K) s = some out ∧ out.frag = AliasEnv.toFrag Δ L := by
  constructor
  · exact ReferenceArrayStmtSyntax.accepts
  · rintro ⟨out, _, ho⟩
    have h := referenceStmtSyntax_of_cert out.cert
    simpa only [ho, AliasEnv.ofFrag_toFrag] using h

theorem referenceProgSyntax_iff {Γ Δ : Ctx} (K L : AliasEnv) (P : Prog C Γ Δ) :
    ReferenceArrayProgSyntax K P L ↔ ∃ out,
      compileProg b (AliasEnv.toFrag Γ K) P = some out ∧ out.frag = AliasEnv.toFrag Δ L := by
  constructor
  · exact ReferenceArrayProgSyntax.accepts
  · rintro ⟨out, _, ho⟩
    have h := referenceProgSyntax_of_cert out.cert
    simpa only [ho, AliasEnv.ofFrag_toFrag] using h

end Solidity.Backend.CompilerTotalWide.Structural
