import Solidity.Backend.CompilerTotalWideStructuralMemoryRecognition

/-! Actual finite-memory selector results reconstruct independent source syntax. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Evm.Memory
variable {C : Contract} {b : Nat}

theorem finiteMemoryStmtSyntax_of {Γ Δ : Ctx} (s : Stmt C Γ Δ) :
    ∀ K (out : CompiledStmt b (AliasEnv.toFrag Γ K) s),
      compileStmt b (AliasEnv.toFrag Γ K) s = some out →
      FiniteMemoryStmtSyntax b K s (AliasEnv.ofFrag out.frag) := by
  induction s using Solidity.Stmt.rec
    (motive_2 := fun Γ Δ P => ∀ K (out : CompiledProg b (AliasEnv.toFrag Γ K) P),
      compileProg b (AliasEnv.toFrag Γ K) P = some out →
      FiniteMemoryProgSyntax b K P (AliasEnv.ofFrag out.frag))
  case block body ih =>
    intro K out h
    dsimp only [compileStmt] at h
    cases hb : compileProg b (AliasEnv.toFrag _ K) body with
    | none => simp only [hb, Option.bind_eq_bind, Option.bind_none, reduceCtorEq] at h
    | some result =>
      simp only [hb, Option.bind_eq_bind, Option.bind_some] at h
      cases h
      dsimp only [CompiledStmt.frag]
      rw [← AliasEnv.toFrag_ofFrag result.frag, ← AliasEnv.toFrag_restrict, AliasEnv.ofFrag_toFrag]
      exact .block (ih K result hb)
  case ite c t e iht ihe =>
    intro K out h
    dsimp only [compileStmt] at h
    cases hc : compileVal b (AliasEnv.toFrag _ K) c with
    | none => simp only [hc, Option.bind_eq_bind, Option.bind_none, reduceCtorEq] at h
    | some cond =>
      cases ht : compileProg b (AliasEnv.toFrag _ K) t with
      | none => simp only [hc, ht, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at h
      | some left =>
        cases he : compileProg b (AliasEnv.toFrag _ K) e with
        | none => simp only [hc, ht, he, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at h
        | some right =>
          simp only [hc, ht, he, Option.bind_eq_bind, Option.bind_some] at h
          cases h
          dsimp only [CompiledStmt.frag]
          rw [← AliasEnv.toFrag_ofFrag left.frag, ← AliasEnv.toFrag_ofFrag right.frag,
            ← AliasEnv.toFrag_restrict, ← AliasEnv.toFrag_restrict,
            ← AliasEnv.toFrag_meet, AliasEnv.ofFrag_toFrag]
          exact .ite (memoryValSyntax_of_cert cond.cert) (iht K left ht) (ihe K right he)
  case nil =>
    rename_i K out h
    cases h
    simpa only [AliasEnv.ofFrag_toFrag] using FiniteMemoryProgSyntax.nil (C := C) (b := b) K
  case cons =>
    rename_i s P ihs ihp K out h
    dsimp only [compileProg] at h
    cases hs : compileStmt b (AliasEnv.toFrag _ K) s with
    | none => simp only [hs, Option.bind_eq_bind, Option.bind_none, reduceCtorEq] at h
    | some head =>
      cases hp : compileProg b head.frag P with
      | none => simp only [hs, hp, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at h
      | some tail =>
        simp only [hs, hp, Option.bind_eq_bind, Option.bind_some] at h
        cases h
        have ht := ihp (AliasEnv.ofFrag head.frag)
        rw [AliasEnv.toFrag_ofFrag] at ht
        exact .cons (ihs K head hs) (ht tail hp)
  case assignLocal =>
    intro K out h
    exact (finiteMemoryAssignLocalSyntax_iff b _ _).mpr ⟨out, h, (AliasEnv.toFrag_ofFrag _).symm⟩
  case declLocal =>
    intro K out h
    exact (finiteMemoryDeclLocalSyntax_iff b _ _ _).mpr ⟨out, h, (AliasEnv.toFrag_ofFrag _).symm⟩
  case rebindMem =>
    intro K out h
    exact (finiteMemoryRebindSyntax_iff b _ _).mpr ⟨out, h, (AliasEnv.toFrag_ofFrag _).symm⟩
  case declMem =>
    intro K out h
    exact (finiteMemoryDeclSyntax_iff b _ _ _ _ _).mpr ⟨out, h, (AliasEnv.toFrag_ofFrag _).symm⟩
  case assignMem =>
    intro K out h
    exact (finiteMemoryWriteSyntax_iff b _ _).mpr ⟨out, h, (AliasEnv.toFrag_ofFrag _).symm⟩
  case deleteMem =>
    intro K out h
    exact (finiteMemoryDeleteSyntax_iff b _ _).mpr ⟨out, h, (AliasEnv.toFrag_ofFrag _).symm⟩
  case opAssign =>
    intro K out h
    exact (finiteMemoryOpAssignSyntax_iff b _ _ _ _ _).mpr ⟨out, h, (AliasEnv.toFrag_ofFrag _).symm⟩
  case incDec =>
    intro K out h
    exact (finiteMemoryIncDecSyntax_iff b _ _ _).mpr ⟨out, h, (AliasEnv.toFrag_ofFrag _).symm⟩
  case assignIncDec =>
    intro K out h
    exact (finiteMemoryAssignIncDecSyntax_iff b _ _ _ _ _).mpr ⟨out, h, (AliasEnv.toFrag_ofFrag _).symm⟩
  case require =>
    intro K out h
    exact (finiteMemoryRequireSyntax_iff b _).mpr ⟨out, h, (AliasEnv.toFrag_ofFrag _).symm⟩
  case revert =>
    intro K out h
    exact (finiteMemoryRevertSyntax_iff b ).mpr ⟨out, h, (AliasEnv.toFrag_ofFrag _).symm⟩
  case assign r =>
    intro K out h
    cases r with
    | val v => exact (finiteMemoryStorageWriteSyntax_iff b _ _).mpr ⟨out, h, (AliasEnv.toFrag_ofFrag _).symm⟩
    | _ => cases h
  case assignNew R l n hn =>
    cases R with
    | array E => cases E with
      | prim p => cases l with
        | mem l => cases l with
          | field q f hf =>
            intro K out h
            exact (finiteMemoryNewArrayFieldSyntax_iff b q f hf n hn).mpr ⟨out, h, (AliasEnv.toFrag_ofFrag _).symm⟩
          | index => intro K out h; cases h
        | store => intro K out h; cases h
      | ref => intro K out h; cases h
    | _ => intro K out h; cases h
  all_goals
    intro K out h
    cases h

theorem finiteMemoryProgSyntax_of {Γ Δ : Ctx} (P : Prog C Γ Δ) :
    ∀ K (out : CompiledProg b (AliasEnv.toFrag Γ K) P),
      compileProg b (AliasEnv.toFrag Γ K) P = some out →
      FiniteMemoryProgSyntax b K P (AliasEnv.ofFrag out.frag) := by
  induction P using Solidity.Prog.rec (motive_1 := fun _ _ _ => True) <;> try trivial
  case nil =>
    intro K out h
    cases h
    simpa only [AliasEnv.ofFrag_toFrag] using FiniteMemoryProgSyntax.nil (C := C) (b := b) K
  case cons s P hs ih =>
    intro K out h
    dsimp only [compileProg] at h
    cases es : compileStmt b (AliasEnv.toFrag _ K) s with
    | none => simp only [es, Option.bind_eq_bind, Option.bind_none, reduceCtorEq] at h
    | some head =>
      cases ep : compileProg b head.frag P with
      | none => simp only [es, ep, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at h
      | some tail =>
        simp only [es, ep, Option.bind_eq_bind, Option.bind_some] at h
        cases h
        have ht := ih (AliasEnv.ofFrag head.frag)
        rw [AliasEnv.toFrag_ofFrag] at ht
        exact .cons (finiteMemoryStmtSyntax_of s K head es) (ht tail ep)

end Solidity.Backend.CompilerTotalWide.Structural
