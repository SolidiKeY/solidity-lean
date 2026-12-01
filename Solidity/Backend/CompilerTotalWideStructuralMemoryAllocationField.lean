import Solidity.Backend.CompilerTotalWideStructuralMemoryProgramSyntax
import Solidity.Backend.CompilerTotalWideStructuralMemoryValues

/-! Exact primitive-array field allocation, retaining the positive-base guard. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Evm.Memory
variable {C : Contract} {Γ : Ctx} {K L : AliasEnv}

theorem finiteMemoryNewArrayFieldSyntax_iff (b : Nat) {s : Name} {p : PrimTy}
    (q : MPath C Γ (.ref (.struct s))) (f : Name)
    (hf : C.fieldType s f = some (.array (.prim p))) (n : Simple C Γ .uint)
    (hn : (RefTy.array (.prim p)).newArrOk = true) :
    FiniteMemoryStmtSyntax b K (.assignNew (.mem (.field q f hf)) n hn) L ↔ ∃ out,
      compileStmt b (AliasEnv.toFrag Γ K) (.assignNew (.mem (.field q f hf)) n hn) = some out ∧
      out.frag = AliasEnv.toFrag Γ L := by
  constructor
  · intro h
    cases h with | newArrayField _ _ _ hb hq hs =>
      obtain ⟨ptr, ep⟩ := hq.accepts b
      dsimp only [compileStmt]
      rw [dif_pos hb, dif_pos ((simpleSyntax_iff n).mp hs), ep]
      exact ⟨_, rfl, rfl⟩
  · rintro ⟨⟨F, code, cert⟩, _, hF⟩
    cases cert with | allocateArrayField _ _ _ _ _ hq hb hs =>
      have h := congrArg AliasEnv.ofFrag hF
      simp only [AliasEnv.ofFrag_toFrag] at h
      subst L
      exact .newArrayField f hf hn hb (pointerSyntax_of_cert hq) ((simpleSyntax_iff n).mpr hs)

end Solidity.Backend.CompilerTotalWide.Structural
