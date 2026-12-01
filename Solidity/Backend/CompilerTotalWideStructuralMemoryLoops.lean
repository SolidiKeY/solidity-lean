import Solidity.Backend.CompilerTotalWideStructuralMemoryLoopsRecognition

/-! Independent memory-loop program equivalence and exact public resource boundary. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Evm Solidity.Evm.Memory
variable {C : Contract} {b : Nat}

theorem MemoryLoopProgSyntax.accepts {Γ Δ : Ctx} {K L : AliasEnv} {P : Prog C Γ Δ}
    (hs : MemoryLoopProgSyntax b K P L) : ∃ out,
      Loops.compileProg b (AliasEnv.toFrag Γ K) P = some out ∧
      out.frag = AliasEnv.toFrag Δ L := by
  induction hs with
  | nil K => exact ⟨_, rfl, rfl⟩
  | cons hs hp ih =>
    obtain ⟨⟨F, code, cert⟩, eh, hF⟩ := hs.accepts
    dsimp only [Loops.CompiledStmt.frag] at hF
    subst F
    obtain ⟨tail, et, hG⟩ := ih
    dsimp only [Loops.compileProg]
    rw [eh]; simp only [Option.bind_eq_bind, Option.bind_some]; rw [et]
    exact ⟨_, rfl, hG⟩

theorem memoryLoopProgSyntax_of {Γ Δ : Ctx} (P : Prog C Γ Δ) :
    ∀ K (out : Loops.CompiledProg b (AliasEnv.toFrag Γ K) P),
      Loops.compileProg b (AliasEnv.toFrag Γ K) P = some out →
      MemoryLoopProgSyntax b K P (AliasEnv.ofFrag out.frag) := by
  induction P using Solidity.Prog.rec (motive_1 := fun _ _ _ => True) <;> try trivial
  case nil =>
    intro K out h
    cases h
    simpa only [AliasEnv.ofFrag_toFrag] using MemoryLoopProgSyntax.nil (C := C) (b := b) K
  case cons s P hs ih =>
    intro K out h
    dsimp only [Loops.compileProg] at h
    cases es : Loops.compileStmt b (AliasEnv.toFrag _ K) s with
    | none => simp only [es, Option.bind_eq_bind, Option.bind_none, reduceCtorEq] at h
    | some head =>
      cases ep : Loops.compileProg b head.frag P with
      | none => simp only [es, ep, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at h
      | some tail =>
        simp only [es, ep, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h
        cases h
        have ht := ih (AliasEnv.ofFrag head.frag)
        rw [AliasEnv.toFrag_ofFrag] at ht
        exact .cons (memoryLoopStmtSyntax_of _ _ head es) (ht tail ep)

theorem memoryLoops_domain_iff {Γ Δ : Ctx} (b : Nat) (P : Prog C Γ Δ) :
    Goals.StructuralCoverage.BranchDomain .memoryLoops b P ↔
      ∃ r, Goals.AcceptedCoverage.candidate .memoryLoops b P = some r := by
  constructor
  · rintro ⟨L, hs⟩
    have h := hs.accepts
    rw [AliasEnv.toFrag_initial] at h
    obtain ⟨out, ho, _⟩ := h
    exact ⟨.memoryLoops out, by simp only [Goals.AcceptedCoverage.candidate, ho, Option.map_some]⟩
  · rintro ⟨r, hr⟩
    obtain ⟨out, ho, _⟩ := Option.map_eq_some_iff.mp hr
    have h := memoryLoopProgSyntax_of (b := b) P (AliasEnv.initial Γ)
    rw [AliasEnv.toFrag_initial] at h
    exact ⟨_, h out ho⟩

theorem memoryLoops_total : Goals.StructuralCoverage.BranchTotal .memoryLoops := by
  intro C Γ Δ b P
  refine ⟨memoryLoops_domain_iff b P, ?_⟩
  intro hs
  exact CompilerTotalWide.branch_total .memoryLoops C Γ Δ b P
    (Option.isSome_iff_exists.mpr ((memoryLoops_domain_iff b P).mp hs))

end Solidity.Backend.CompilerTotalWide.Structural
