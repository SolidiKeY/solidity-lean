import Solidity.Backend.CompilerTotalWideMemoryRecognition
import Solidity.Backend.CompilerTotalWideMemoryCertificates

/-! Memory certificates reconstruct the independent source language and complete alias state. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Evm.Memory
variable {C : Contract} {b : Nat}

mutual
theorem memoryStmtSyntax_of_cert : {Γ Δ : Ctx} → {F : Evm.Frag Γ} → {G : Evm.Frag Δ} →
    {s : Stmt C Γ Δ} → {code : List Evm.Instr} → StmtFrag b F G s code →
    FiniteMemoryStmtSyntax b (AliasEnv.ofFrag F) s (AliasEnv.ofFrag G)
  | _, _, F, _, _, _, .assign _ dst v code hv =>
    .assignLocal dst (memoryValSyntax_of_cert (by simpa only [AliasEnv.toFrag_ofFrag] using hv))
  | _, _, F, _, _, _, .declare _ x v code hv =>
    .declLocal _ x (some v) (by
      intro e he; cases he
      exact memoryValSyntax_of_cert (by simpa only [AliasEnv.toFrag_ofFrag] using hv))
  | _, _, F, _, _, _, .declareDefault _ p x => .declLocal p x none (by intro e he; cases he)
  | _, _, F, _, _, _, h@(.rebind ..) => .rebindMem _ (memoryRebindSyntax_of_cert h)
  | _, _, F, _, _, _, h@(.rebindPath ..) => .rebindMem _ (memoryRebindSyntax_of_cert h)
  | _, _, F, _, _, _, h@(.reallocate ..) => .rebindMem _ (memoryRebindSyntax_of_cert h)
  | _, _, F, _, _, _, h@(.rebindCopyStruct ..) => .rebindMem _ (memoryRebindSyntax_of_cert h)
  | _, _, F, _, _, _, h@(.declareAlias ..) => .declMem _ _ _ _ _ (memoryDeclareSyntax_of_cert h)
  | _, _, F, _, _, _, h@(.declarePathAlias ..) => .declMem _ _ _ _ _ (memoryDeclareSyntax_of_cert h)
  | _, _, F, _, _, _, h@(.allocate ..) => .declMem _ _ _ _ _ (memoryDeclareSyntax_of_cert h)
  | _, _, F, _, _, _, h@(.defaultArray ..) => .declMem _ _ _ _ _ (memoryDeclareSyntax_of_cert h)
  | _, _, F, _, _, _, h@(.allocateStruct ..) => .declMem _ _ _ _ _ (memoryDeclareSyntax_of_cert h)
  | _, _, F, _, _, _, h@(.copyStruct ..) => .declMem _ _ _ _ _ (memoryDeclareSyntax_of_cert h)
  | _, _, F, _, _, _, .allocateArrayField _ src hf n ptr hp hb hn =>
    .newArrayField _ hf _ hb (pointerSyntax_of_cert hp) ((simpleSyntax_iff n).mpr hn)
  | _, _, F, _, _, _, h@(.write ..) =>
    .write (memoryWriteSyntax_of_cert (by simpa only [AliasEnv.toFrag_ofFrag] using h))
  | _, _, F, _, _, _, h@(.writeField ..) =>
    .write (memoryWriteSyntax_of_cert (by simpa only [AliasEnv.toFrag_ofFrag] using h))
  | _, _, F, _, _, _, h@(.writePathArray ..) =>
    .write (memoryWriteSyntax_of_cert (by simpa only [AliasEnv.toFrag_ofFrag] using h))
  | _, _, F, _, _, _, h@(.writePathField ..) =>
    .write (memoryWriteSyntax_of_cert (by simpa only [AliasEnv.toFrag_ofFrag] using h))
  | _, _, F, _, _, _, h@(.writeReference ..) =>
    .write (memoryWriteSyntax_of_cert (by simpa only [AliasEnv.toFrag_ofFrag] using h))
  | _, _, F, _, _, _, h@(.deleteElement ..) =>
    .deleteMem _ (memoryDeleteSyntax_of_cert (by simpa only [AliasEnv.toFrag_ofFrag] using h))
  | _, _, F, _, _, _, h@(.deletePathElement ..) =>
    .deleteMem _ (memoryDeleteSyntax_of_cert (by simpa only [AliasEnv.toFrag_ofFrag] using h))
  | _, _, F, _, _, _, h@(.deleteArray ..) =>
    .deleteMem _ (memoryDeleteSyntax_of_cert (by simpa only [AliasEnv.toFrag_ofFrag] using h))
  | _, _, F, _, _, _, h@(.deleteStruct ..) =>
    .deleteMem _ (memoryDeleteSyntax_of_cert (by simpa only [AliasEnv.toFrag_ofFrag] using h))
  | _, _, F, _, _, _, h@(.deleteArrayField ..) =>
    .deleteMem _ (memoryDeleteSyntax_of_cert (by simpa only [AliasEnv.toFrag_ofFrag] using h))
  | _, _, F, _, _, _, h@(.deleteStructField ..) =>
    .deleteMem _ (memoryDeleteSyntax_of_cert (by simpa only [AliasEnv.toFrag_ofFrag] using h))
  | _, _, F, _, _, _, h@(.deleteField ..) =>
    .deleteMem _ (memoryDeleteSyntax_of_cert (by simpa only [AliasEnv.toFrag_ofFrag] using h))
  | Γ, _, F, _, _, _, h@(.compoundMemory ..) => by
    obtain ⟨hl, hv⟩ := memoryCompoundSyntax_of_cert (Γ := Γ) (b := b) (K := AliasEnv.ofFrag F) _ _ _
      (by simpa only [AliasEnv.toFrag_ofFrag] using h)
    exact .opAssign _ _ _ hl hv
  | Γ, _, F, _, _, _, h@(.compoundLocal ..) => by
    obtain ⟨hl, hv⟩ := memoryCompoundSyntax_of_cert (Γ := Γ) (b := b) (K := AliasEnv.ofFrag F) _ _ _
      (by simpa only [AliasEnv.toFrag_ofFrag] using h)
    exact .opAssign _ _ _ hl hv
  | Γ, _, F, _, _, _, h@(.compoundField ..) => by
    obtain ⟨hl, hv⟩ := memoryCompoundSyntax_of_cert (Γ := Γ) (b := b) (K := AliasEnv.ofFrag F) _ _ _
      (by simpa only [AliasEnv.toFrag_ofFrag] using h)
    exact .opAssign _ _ _ hl hv
  | Γ, _, F, _, _, _, h@(.incrementMemory ..) =>
    .incDec _ _ (memoryIncrementSyntax_of_cert (Γ := Γ) (b := b) (K := AliasEnv.ofFrag F) _ _ (by simpa only [AliasEnv.toFrag_ofFrag] using h))
  | Γ, _, F, _, _, _, h@(.incrementLocal ..) =>
    .incDec _ _ (memoryIncrementSyntax_of_cert (Γ := Γ) (b := b) (K := AliasEnv.ofFrag F) _ _ (by simpa only [AliasEnv.toFrag_ofFrag] using h))
  | Γ, _, F, _, _, _, h@(.incrementField ..) =>
    .incDec _ _ (memoryIncrementSyntax_of_cert (Γ := Γ) (b := b) (K := AliasEnv.ofFrag F) _ _ (by simpa only [AliasEnv.toFrag_ofFrag] using h))
  | Γ, _, F, _, _, _, h@(.captureMemory ..) =>
    .assignIncDec _ _ _ _ (memoryCaptureSyntax_of_cert (Γ := Γ) (b := b) (K := AliasEnv.ofFrag F) (by simpa only [AliasEnv.toFrag_ofFrag] using h))
  | Γ, _, F, _, _, _, h@(.captureLocal ..) =>
    .assignIncDec _ _ _ _ (memoryCaptureSyntax_of_cert (Γ := Γ) (b := b) (K := AliasEnv.ofFrag F) (by simpa only [AliasEnv.toFrag_ofFrag] using h))
  | Γ, _, F, _, _, _, h@(.captureField ..) =>
    .assignIncDec _ _ _ _ (memoryCaptureSyntax_of_cert (Γ := Γ) (b := b) (K := AliasEnv.ofFrag F) (by simpa only [AliasEnv.toFrag_ofFrag] using h))
  | _, _, F, _, _, _, .storageWrite _ l v code hl hv =>
    .storageWrite (coreLocSyntax_of l (by simpa only [AliasEnv.toFrag_ofFrag] using hl))
      (memoryValSyntax_of_cert (by simpa only [AliasEnv.toFrag_ofFrag] using hv))
  | _, _, F, _, _, _, .require _ c code hc =>
    .require (memoryValSyntax_of_cert (by simpa only [AliasEnv.toFrag_ofFrag] using hc))
  | _, _, F, _, _, _, .revert _ => .revert _
  | _, _, F, _, _, _, .block body code hp => by
    rw [AliasEnv.ofFrag_restrict]
    exact .block (memoryProgSyntax_of_cert hp)
  | _, _, F, _, _, _, .ite c t e cond left right hc ht he => by
    rw [AliasEnv.ofFrag_meet, AliasEnv.ofFrag_restrict, AliasEnv.ofFrag_restrict]
    exact .ite (memoryValSyntax_of_cert (by simpa only [AliasEnv.toFrag_ofFrag] using hc))
      (memoryProgSyntax_of_cert ht) (memoryProgSyntax_of_cert he)

theorem memoryProgSyntax_of_cert : {Γ Δ : Ctx} → {F : Evm.Frag Γ} → {G : Evm.Frag Δ} →
    {P : Prog C Γ Δ} → {code : List Evm.Instr} → ProgFrag b F G P code →
    FiniteMemoryProgSyntax b (AliasEnv.ofFrag F) P (AliasEnv.ofFrag G)
  | _, _, _, _, _, _, .nil F => .nil _
  | _, _, _, _, _, _, .cons hs hp => .cons (memoryStmtSyntax_of_cert hs) (memoryProgSyntax_of_cert hp)
end

/-- Exact statement graph, including all alias entries and context extension. -/
theorem finiteMemoryStmtSyntax_iff {Γ Δ : Ctx} (K L : AliasEnv) (s : Stmt C Γ Δ) :
    FiniteMemoryStmtSyntax b K s L ↔ ∃ out,
      compileStmt b (AliasEnv.toFrag Γ K) s = some out ∧ out.frag = AliasEnv.toFrag Δ L := by
  constructor
  · exact FiniteMemoryStmtSyntax.accepts
  · rintro ⟨out, _, ho⟩
    have h := memoryStmtSyntax_of_cert out.cert
    simpa only [ho, AliasEnv.ofFrag_toFrag] using h

/-- Exact program graph; composition introduces no additional knowledge invariant. -/
theorem finiteMemoryProgSyntax_iff {Γ Δ : Ctx} (K L : AliasEnv) (P : Prog C Γ Δ) :
    FiniteMemoryProgSyntax b K P L ↔ ∃ out,
      compileProg b (AliasEnv.toFrag Γ K) P = some out ∧ out.frag = AliasEnv.toFrag Δ L := by
  constructor
  · exact FiniteMemoryProgSyntax.accepts
  · rintro ⟨out, _, ho⟩
    have h := memoryProgSyntax_of_cert out.cert
    simpa only [ho, AliasEnv.ofFrag_toFrag] using h

end Solidity.Backend.CompilerTotalWide.Structural
