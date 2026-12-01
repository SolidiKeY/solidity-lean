import Solidity.Backend.CompilerTotalWideStructuralMemoryLoopScopesRecognition

/-! Scoped actual-selector converse; arbitrary finite/loop certificates are not premises. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Evm Solidity.Evm.Memory
variable {C : Contract} {b : Nat}

private theorem scopeBase_of {Γ Δ : Ctx} {K : AliasEnv} (s : Stmt C Γ Δ)
    (out : LoopScopes.CompiledStmt b (AliasEnv.toFrag Γ K) s)
    (he : (Loops.compileStmt b (AliasEnv.toFrag Γ K) s).bind (fun x =>
      some (⟨x.frag, x.code, .base x.cert⟩ : LoopScopes.CompiledStmt b (AliasEnv.toFrag Γ K) s)) = some out) :
    MemoryLoopScopeStmtSyntax b K s (AliasEnv.ofFrag out.frag) := by
  cases hc : Loops.compileStmt b (AliasEnv.toFrag Γ K) s with
  | none => rw [hc] at he; cases he
  | some child =>
    rw [hc] at he; cases he
    exact .base (memoryLoopStmtSyntax_of s K child hc)

theorem memoryLoopScopeStmtSyntax_of {Γ Δ : Ctx} (s : Stmt C Γ Δ) :
    ∀ K (out : LoopScopes.CompiledStmt b (AliasEnv.toFrag Γ K) s),
      LoopScopes.compileStmt b s (AliasEnv.toFrag Γ K) = some out →
      MemoryLoopScopeStmtSyntax b K s (AliasEnv.ofFrag out.frag) := by
  induction s using Solidity.Stmt.rec
    (motive_2 := fun Γ Δ P => ∀ K (out : LoopScopes.CompiledProg b (AliasEnv.toFrag Γ K) P),
      LoopScopes.compileProg b P (AliasEnv.toFrag Γ K) = some out →
      MemoryLoopScopeProgSyntax b K P (AliasEnv.ofFrag out.frag))
  case block body ih =>
    intro K out h
    rw [LoopScopes.compileStmt_block] at h
    cases hb : LoopScopes.compileProg b body (AliasEnv.toFrag _ K) with
    | none => simp only [hb, Option.bind_eq_bind, Option.bind_none, reduceCtorEq] at h
    | some result =>
      simp only [hb, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h
      cases h
      dsimp only [LoopScopes.CompiledStmt.frag]
      rw [← AliasEnv.toFrag_ofFrag result.frag, ← AliasEnv.toFrag_restrict, AliasEnv.ofFrag_toFrag]
      exact .block (ih K result hb)
  case ite c t e iht ihe =>
    intro K out h
    rw [LoopScopes.compileStmt_ite] at h
    cases hc : compileVal b (AliasEnv.toFrag _ K) c with
    | none => simp only [hc, Option.bind_eq_bind, Option.bind_none, reduceCtorEq] at h
    | some cond =>
      cases ht : LoopScopes.compileProg b t (AliasEnv.toFrag _ K) with
      | none => simp only [hc, ht, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at h
      | some left =>
        cases he : LoopScopes.compileProg b e (AliasEnv.toFrag _ K) with
        | none => simp only [hc, ht, he, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at h
        | some right =>
          simp only [hc, ht, he, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h
          cases h
          dsimp only [LoopScopes.CompiledStmt.frag]
          rw [← AliasEnv.toFrag_ofFrag left.frag, ← AliasEnv.toFrag_ofFrag right.frag,
            ← AliasEnv.toFrag_restrict, ← AliasEnv.toFrag_restrict,
            ← AliasEnv.toFrag_meet, AliasEnv.ofFrag_toFrag]
          exact .ite (memoryValSyntax_of_cert cond.cert) (iht K left ht) (ihe K right he)
  case nil =>
    rename_i K out h
    cases h
    simpa only [AliasEnv.ofFrag_toFrag] using MemoryLoopScopeProgSyntax.nil (C := C) (b := b) K
  case cons =>
    rename_i s P ihs ihp K out h
    rw [LoopScopes.compileProg_cons] at h
    cases hs : LoopScopes.compileStmt b s (AliasEnv.toFrag _ K) with
    | none => simp only [hs, Option.bind_eq_bind, Option.bind_none, reduceCtorEq] at h
    | some head =>
      cases hp : LoopScopes.compileProg b P head.frag with
      | none => simp only [hs, hp, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at h
      | some tail =>
        simp only [hs, hp, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h
        cases h
        have ht := ihp (AliasEnv.ofFrag head.frag)
        rw [AliasEnv.toFrag_ofFrag] at ht
        exact .cons (ihs K head hs) (ht tail hp)
  all_goals intro K out h; exact scopeBase_of _ out h

theorem memoryLoopScopeProgSyntax_of {Γ Δ : Ctx} (P : Prog C Γ Δ) :
    ∀ K (out : LoopScopes.CompiledProg b (AliasEnv.toFrag Γ K) P),
      LoopScopes.compileProg b P (AliasEnv.toFrag Γ K) = some out →
      MemoryLoopScopeProgSyntax b K P (AliasEnv.ofFrag out.frag) := by
  induction P using Solidity.Prog.rec (motive_1 := fun _ _ _ => True) <;> try trivial
  case nil =>
    intro K out h
    cases h
    simpa only [AliasEnv.ofFrag_toFrag] using MemoryLoopScopeProgSyntax.nil (C := C) (b := b) K
  case cons s P hs ih =>
    intro K out h
    rw [LoopScopes.compileProg_cons] at h
    cases es : LoopScopes.compileStmt b s (AliasEnv.toFrag _ K) with
    | none => simp only [es, Option.bind_eq_bind, Option.bind_none, reduceCtorEq] at h
    | some head =>
      cases ep : LoopScopes.compileProg b P head.frag with
      | none => simp only [es, ep, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at h
      | some tail =>
        simp only [es, ep, Option.bind_eq_bind, Option.bind_some, Option.some.injEq] at h
        cases h
        have ht := ih (AliasEnv.ofFrag head.frag)
        rw [AliasEnv.toFrag_ofFrag] at ht
        exact .cons (memoryLoopScopeStmtSyntax_of s K head es) (ht tail ep)

end Solidity.Backend.CompilerTotalWide.Structural
