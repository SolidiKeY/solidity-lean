import Solidity.Backend.CompilerTotalWideStructuralConstruction
import Solidity.Backend.CompilerTotalWideStructuralFixed
import Solidity.Evm.MemoryStorageConstructionCompile

/-! Independent construction/copy union with exact priority and alias transitions. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Evm Solidity.Evm.Memory
variable {C : Contract} {b : Nat}

private theorem fixed_excludes_construction {Γ Δ : Ctx} {K L : AliasEnv} {s : Stmt C Γ Δ}
    (hs : FixedMemoryStmtSyntax K s L) (F : Frag Γ) : Construction.compileStmt b F s = none := by
  cases hc : Construction.compileStmt b F s with
  | none => rfl
  | some out =>
    rcases out with ⟨G, code, cert⟩
    cases hs <;> cases cert with | old ho => cases ho

theorem CopyConstructionStmtSyntax.accepts {Γ Δ : Ctx} {K L : AliasEnv} {s : Stmt C Γ Δ}
    (hs : CopyConstructionStmtSyntax b K s L) : ∃ out,
      CopyConstruction.compileStmt b (AliasEnv.toFrag Γ K) s = some out ∧
      out.frag = AliasEnv.toFrag Δ L := by
  cases hs with
  | construction hs =>
    obtain ⟨out, ho, hf⟩ := hs.accepts
    dsimp only [CopyConstruction.compileStmt]; rw [ho]; exact ⟨_, rfl, hf⟩
  | fixed hs =>
    obtain ⟨out, ho, hf⟩ := hs.accepts (b := b)
    dsimp only [CopyConstruction.compileStmt]
    rw [fixed_excludes_construction hs, ho]; exact ⟨_, rfl, hf⟩

theorem copyConstructionStmtSyntax_of {Γ Δ : Ctx} {K : AliasEnv} {s : Stmt C Γ Δ}
    (out : CopyConstruction.CompiledStmt b (AliasEnv.toFrag Γ K) s)
    (he : CopyConstruction.compileStmt b (AliasEnv.toFrag Γ K) s = some out) :
    CopyConstructionStmtSyntax b K s (AliasEnv.ofFrag out.frag) := by
  dsimp only [CopyConstruction.compileStmt] at he
  cases hc : Construction.compileStmt b (AliasEnv.toFrag Γ K) s with
  | some child =>
    rw [hc] at he; cases he
    exact .construction (constructionStmtSyntax_of child hc)
  | none =>
    rw [hc] at he
    obtain ⟨child, _, he⟩ := Option.map_eq_some_iff.mp he
    cases he
    exact .fixed (by simpa only [AliasEnv.ofFrag_toFrag] using fixedMemoryStmtSyntax_of_cert child.cert)

theorem CopyConstructionProgSyntax.accepts {Γ Δ : Ctx} {K L : AliasEnv} {P : Prog C Γ Δ}
    (hs : CopyConstructionProgSyntax b K P L) : ∃ out,
      CopyConstruction.compileProg b (AliasEnv.toFrag Γ K) P = some out ∧
      out.frag = AliasEnv.toFrag Δ L := by
  induction hs with
  | nil K => exact ⟨_, rfl, rfl⟩
  | cons hs hp ih =>
    obtain ⟨⟨F, code, cert⟩, eh, hF⟩ := hs.accepts
    dsimp only [CopyConstruction.CompiledStmt.frag] at hF
    subst F
    obtain ⟨tail, et, hG⟩ := ih
    dsimp only [CopyConstruction.compileProg]
    rw [eh]; simp only [Option.bind_eq_bind, Option.bind_some]; rw [et]
    exact ⟨_, rfl, hG⟩

theorem copyConstructionProgSyntax_of {Γ Δ : Ctx} (P : Prog C Γ Δ) :
    ∀ K (out : CopyConstruction.CompiledProg b (AliasEnv.toFrag Γ K) P),
      CopyConstruction.compileProg b (AliasEnv.toFrag Γ K) P = some out →
      CopyConstructionProgSyntax b K P (AliasEnv.ofFrag out.frag) := by
  induction P using Solidity.Prog.rec (motive_1 := fun _ _ _ => True) <;> try trivial
  case nil =>
    intro K out h
    cases h
    simpa only [AliasEnv.ofFrag_toFrag] using CopyConstructionProgSyntax.nil (C := C) (b := b) K
  case cons s P hs ih =>
    intro K out h
    dsimp only [CopyConstruction.compileProg] at h
    cases es : CopyConstruction.compileStmt b (AliasEnv.toFrag _ K) s with
    | none => simp only [es, Option.bind_eq_bind, Option.bind_none, reduceCtorEq] at h
    | some head =>
      cases ep : CopyConstruction.compileProg b head.frag P with
      | none => simp only [es, ep, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at h
      | some tail =>
        simp only [es, ep, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h
        cases h
        have ht := ih (AliasEnv.ofFrag head.frag)
        rw [AliasEnv.toFrag_ofFrag] at ht
        exact .cons (copyConstructionStmtSyntax_of head es) (ht tail ep)

theorem copyConstruction_domain_iff {Γ Δ : Ctx} (b : Nat) (P : Prog C Γ Δ) :
    Goals.StructuralCoverage.BranchDomain .copyConstruction b P ↔
      ∃ r, Goals.AcceptedCoverage.candidate .copyConstruction b P = some r := by
  constructor
  · rintro ⟨L, hs⟩
    have h := hs.accepts
    rw [AliasEnv.toFrag_initial] at h
    obtain ⟨out, ho, _⟩ := h
    exact ⟨.copyConstruction out, by simp only [Goals.AcceptedCoverage.candidate, ho, Option.map_some]⟩
  · rintro ⟨r, hr⟩
    obtain ⟨out, ho, _⟩ := Option.map_eq_some_iff.mp hr
    have h := copyConstructionProgSyntax_of (b := b) P (AliasEnv.initial Γ)
    rw [AliasEnv.toFrag_initial] at h
    exact ⟨_, h out ho⟩

theorem copyConstruction_total : Goals.StructuralCoverage.BranchTotal .copyConstruction := by
  intro C Γ Δ b P
  refine ⟨copyConstruction_domain_iff b P, ?_⟩
  intro hs
  exact CompilerTotalWide.branch_total .copyConstruction C Γ Δ b P
    (Option.isSome_iff_exists.mpr ((copyConstruction_domain_iff b P).mp hs))

end Solidity.Backend.CompilerTotalWide.Structural
