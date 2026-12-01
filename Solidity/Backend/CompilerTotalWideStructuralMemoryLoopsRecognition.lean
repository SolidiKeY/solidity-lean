import Solidity.Backend.CompilerTotalWideStructuralMemory

/-! Memory-loop recognition preserves the body's exact stable alias boundary. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Evm Solidity.Evm.Memory
variable {C : Contract} {b : Nat}

theorem MemoryLoopStmtSyntax.accepts {Γ Δ : Ctx} {K L : AliasEnv} {s : Stmt C Γ Δ}
    (hs : MemoryLoopStmtSyntax b K s L) : ∃ out,
      Loops.compileStmt b (AliasEnv.toFrag Γ K) s = some out ∧ out.frag = AliasEnv.toFrag Δ L := by
  cases hs with
  | finite hs =>
    obtain ⟨out, ho, hf⟩ := hs.accepts
    have he : Loops.compileStmt b (AliasEnv.toFrag Γ K) s =
        (Memory.compileStmt b (AliasEnv.toFrag Γ K) s).bind (fun x =>
          some ⟨x.frag, x.code, .finite x.cert⟩) := by cases hs <;> rfl
    rw [he, ho]; exact ⟨_, rfl, hf⟩
  | loop ann hc hb hstable =>
    obtain ⟨cond, ec⟩ := hc.accepts b
    obtain ⟨child, eb, hf⟩ := hb.accepts
    have he : child.frag.restrict Γ = AliasEnv.toFrag Γ K := by
      rw [hf, ← AliasEnv.toFrag_restrict, hstable]
    dsimp only [Loops.compileStmt]
    rw [ec]; simp only [Option.bind_eq_bind, Option.bind_some]; rw [eb]
    simp only [Option.bind_eq_bind, Option.bind_some, dif_pos he]
    exact ⟨_, rfl, rfl⟩

private theorem loopFinite_of {Γ Δ : Ctx} {K : AliasEnv} (s : Stmt C Γ Δ)
    (out : Loops.CompiledStmt b (AliasEnv.toFrag Γ K) s)
    (he : (Memory.compileStmt b (AliasEnv.toFrag Γ K) s).bind (fun x =>
      some (⟨x.frag, x.code, .finite x.cert⟩ : Loops.CompiledStmt b (AliasEnv.toFrag Γ K) s)) = some out) :
    MemoryLoopStmtSyntax b K s (AliasEnv.ofFrag out.frag) := by
  cases hc : Memory.compileStmt b (AliasEnv.toFrag Γ K) s with
  | none => rw [hc] at he; cases he
  | some child =>
    rw [hc] at he; cases he
    exact .finite (finiteMemoryStmtSyntax_of s K child hc)

theorem memoryLoopStmtSyntax_of {Γ Δ : Ctx} (s : Stmt C Γ Δ) :
    ∀ K (out : Loops.CompiledStmt b (AliasEnv.toFrag Γ K) s),
      Loops.compileStmt b (AliasEnv.toFrag Γ K) s = some out →
      MemoryLoopStmtSyntax b K s (AliasEnv.ofFrag out.frag) := by
  cases s
  case loop ann c body =>
    intro K out h
    dsimp only [Loops.compileStmt] at h
    cases ec : Memory.compileVal b (AliasEnv.toFrag Γ K) c with
    | none => rw [ec] at h; cases h
    | some cond =>
      rw [ec] at h
      cases eb : Memory.compileProg b (AliasEnv.toFrag Γ K) body with
      | none => rw [eb] at h; cases h
      | some child =>
        simp only [Option.bind_eq_bind, Option.bind_some, eb] at h
        split at h
        · rename_i hstable
          cases h
          have hs := congrArg AliasEnv.ofFrag hstable
          rw [← AliasEnv.toFrag_ofFrag child.frag, ← AliasEnv.toFrag_restrict,
            AliasEnv.ofFrag_toFrag, AliasEnv.ofFrag_toFrag] at hs
          simpa only [AliasEnv.ofFrag_toFrag] using
            MemoryLoopStmtSyntax.loop ann (memoryValSyntax_of_cert cond.cert)
              (finiteMemoryProgSyntax_of body K child eb) hs
        · cases h
  all_goals intro K out h; exact loopFinite_of _ out h

end Solidity.Backend.CompilerTotalWide.Structural
