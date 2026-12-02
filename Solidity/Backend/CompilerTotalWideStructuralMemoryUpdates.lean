import Solidity.Backend.CompilerTotalWideStructuralMemoryCaptures
import Solidity.Backend.CompilerTotalWideStructuralMemoryProgramSyntax

/-! Exact compound, increment and capture statement grammars, including output alias knowledge. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Evm.Memory
variable {C : Contract} {Γ : Ctx} {K L : AliasEnv}

/-- Increment recognition uses the actual bump selector, not unrestricted certificates. -/
theorem finiteMemoryIncDecSyntax_iff (b : Nat) {p : PrimTy}
    (op : IncDec) (hp : p.isNumeric = true) (l : OpLoc C Γ p) :
    FiniteMemoryStmtSyntax b K (.incDec op hp l) L ↔ ∃ out,
      compileStmt b (AliasEnv.toFrag Γ K) (.incDec op hp l) = some out ∧
      out.frag = AliasEnv.toFrag Γ L := by
  constructor
  · intro h
    cases h with | incDec _ _ ht =>
      obtain ⟨bump, eb⟩ := ht.accepts (K := K) b op hp
      dsimp only [compileStmt]
      rw [eb]
      exact ⟨_, rfl, rfl⟩
  · rintro ⟨out, ho, hF⟩
    dsimp only [compileStmt] at ho
    cases eb : compileBump b (AliasEnv.toFrag Γ K) op hp l with
    | none => rw [eb] at ho; cases ho
    | some bump =>
      rw [eb] at ho
      cases ho
      have h := congrArg AliasEnv.ofFrag hF
      simp only [AliasEnv.ofFrag_toFrag] at h
      subst L
      exact .incDec op hp (memoryTargetSyntax_of l b op hp bump eb)

/-- Captured increments retain the supported receiver guard and the complete alias list. -/
theorem finiteMemoryAssignIncDecSyntax_iff (b : Nat) {p : PrimTy}
    (dst : Idx Γ (.val p)) (op : IncDec) (hp : p.isNumeric = true)
    (l : OpLoc C Γ p) (hs : l.recvSimple = true) :
    FiniteMemoryStmtSyntax b K (.assignIncDec dst op hp l hs) L ↔ ∃ out,
      compileStmt b (AliasEnv.toFrag Γ K) (.assignIncDec dst op hp l hs) = some out ∧
      out.frag = AliasEnv.toFrag Γ L := by
  constructor
  · intro h
    cases h with | assignIncDec _ _ _ _ ht =>
      exact (finiteMemoryCaptureSyntax_iff l b dst op hp hs).mp ht
  · rintro ⟨out, ho, hF⟩
    have he := (memoryCapture_frag dst op hp l hs out).symm.trans hF
    have h := congrArg AliasEnv.ofFrag he
    simp only [AliasEnv.ofFrag_toFrag] at h
    subst L
    exact .assignIncDec dst op hp hs (memoryCaptureSyntax_of l b dst op hp hs out ho)

/-- Recover both operands from the independent grammar of the compound value. -/
theorem memoryCompoundOperands {p : PrimTy} (op : BinOp)
    (hop : op.hasCompoundAssign = true) (hp : p.isNumeric = true) {x y : Val C Γ p}
    (h : FiniteMemoryValSyntax K (compoundValue op hop hp x y)) :
    FiniteMemoryValSyntax K x ∧ FiniteMemoryValSyntax K y := by
  cases h with
  | core h => cases h with | binop _ _ _ hx hy => exact ⟨.core hx, .core hy⟩
  | binop _ _ _ hx hy => exact ⟨hx, hy⟩

/-- Compound assignment admits exactly the supported target and value grammars. -/
theorem finiteMemoryOpAssignSyntax_iff (b : Nat) {p : PrimTy}
    (op : BinOp) (hop : op.hasCompoundAssign = true) (hp : p.isNumeric = true)
    (l : OpLoc C Γ p) (v : Val C Γ p) :
    FiniteMemoryStmtSyntax b K (.opAssign op hop hp l v) L ↔ ∃ out,
      compileStmt b (AliasEnv.toFrag Γ K) (.opAssign op hop hp l v) = some out ∧
      out.frag = AliasEnv.toFrag Γ L := by
  constructor
  · intro h
    cases h with | opAssign _ _ _ ht hv =>
      cases ht with
      | «local» i =>
        obtain ⟨value, ev⟩ := (memoryCompoundSyntax op hop hp
          (.core (.simple (.local i))) hv).accepts b
        dsimp only [compileStmt]
        rw [ev]
        exact ⟨_, rfl, rfl⟩
      | array hptr hi =>
        obtain ⟨ptr, ep⟩ := hptr.accepts b
        obtain ⟨index, ei⟩ := (FiniteMemoryValSyntax.core (.simple hi)).accepts (K := K) b
        obtain ⟨value, ev⟩ := (memoryCompoundSyntax op hop hp
          (.readArray hptr (.core (.simple hi))) hv).accepts b
        cases hptr <;> dsimp only [compileStmt] <;> simp only [ep, ei, ev] <;> exact ⟨_, rfl, rfl⟩
      | field f hf hptr =>
        obtain ⟨ptr, ep⟩ := hptr.accepts b
        obtain ⟨value, ev⟩ := (memoryCompoundSyntax op hop hp (.field f hf hptr) hv).accepts b
        cases hptr <;> dsimp only [compileStmt] <;> simp only [ep, ev] <;> exact ⟨_, rfl, rfl⟩
  · rintro ⟨⟨F, code, cert⟩, _, hF⟩
    cases cert with
    | compoundLocal _ _ _ _ dst _ _ hc =>
      have h := congrArg AliasEnv.ofFrag hF
      simp only [AliasEnv.ofFrag_toFrag] at h
      subst L
      obtain ⟨G, hc⟩ : ∃ G, StmtFrag b (AliasEnv.toFrag Γ K) G _ code := ⟨_, hc⟩
      cases hc with | assign _ _ _ _ hv =>
        exact .opAssign op hop hp (.local dst)
          (memoryCompoundOperands op hop hp (memoryValSyntax_of_cert hv)).2
    | compoundMemory _ _ _ _ a src i _ _ hc =>
      have h := congrArg AliasEnv.ofFrag hF
      simp only [AliasEnv.ofFrag_toFrag] at h
      subst L
      obtain ⟨G, hc⟩ : ∃ G, StmtFrag b (AliasEnv.toFrag Γ K) G _ code := ⟨_, hc⟩
      cases hc with
      | write _ dst hm _ _ _ _ hi hv =>
        exact .opAssign op hop hp (.array (.local dst hm) (simpleSyntax_of_memory_cert hi))
          (memoryCompoundOperands op hop hp (memoryValSyntax_of_cert hv)).2
      | writePathArray _ _ _ hptr _ _ _ _ hi hv =>
        exact .opAssign op hop hp (.array (pointerSyntax_of_cert hptr) (simpleSyntax_of_memory_cert hi))
          (memoryCompoundOperands op hop hp (memoryValSyntax_of_cert hv)).2
    | compoundField _ _ _ _ src f hf _ _ hc =>
      have h := congrArg AliasEnv.ofFrag hF
      simp only [AliasEnv.ofFrag_toFrag] at h
      subst L
      obtain ⟨G, hc⟩ : ∃ G, StmtFrag b (AliasEnv.toFrag Γ K) G _ code := ⟨_, hc⟩
      cases hc with
      | writeField _ dst hm _ _ _ hv =>
        exact .opAssign op hop hp (.field f hf (.local dst hm))
          (memoryCompoundOperands op hop hp (memoryValSyntax_of_cert hv)).2
      | writePathField _ _ _ hptr _ _ _ hv =>
        exact .opAssign op hop hp (.field f hf (pointerSyntax_of_cert hptr))
          (memoryCompoundOperands op hop hp (memoryValSyntax_of_cert hv)).2

end Solidity.Backend.CompilerTotalWide.Structural
