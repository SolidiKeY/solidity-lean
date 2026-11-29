import Solidity.Backend.CompilerTotalWideMemoryWrites
import Solidity.Backend.CompilerTotalWideMemoryTargets

/-! Exact compound-assignment and discarded-increment recognition. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Evm.Memory
variable {C : Contract} {Γ : Ctx} {b : Nat} {K : AliasEnv} {p : PrimTy}

theorem memoryCompoundRightSyntax (op : BinOp) (hop : op.hasCompoundAssign = true)
    (hp : p.isNumeric = true) {x y : Val C Γ p}
    (h : FiniteMemoryValSyntax K (compoundValue op hop hp x y)) : FiniteMemoryValSyntax K y := by
  cases h with
  | core hc => cases hc with | binop _ _ _ _ hy => exact .core hy
  | binop _ _ _ _ hy => exact hy

theorem FiniteMemoryTargetSyntax.compoundAccepts {l : OpLoc C Γ p}
    (h : FiniteMemoryTargetSyntax l) (op : BinOp) (hop : op.hasCompoundAssign = true)
    (hp : p.isNumeric = true) {v : Val C Γ p} (hv : FiniteMemoryValSyntax K v) :
    ∃ out, compileStmt b (AliasEnv.toFrag Γ K) (.opAssign op hop hp l v) = some out := by
  cases h with
  | «local» dst =>
    obtain ⟨val, ev⟩ := (memoryCompoundSyntax op hop hp (.core (.simple (.local dst))) hv).accepts b
    dsimp only [compileStmt]
    rw [ev]; exact ⟨_, rfl⟩
  | array hq hi =>
    rename_i i q
    obtain ⟨ptr, ep⟩ := hq.accepts b
    obtain ⟨ix, ei⟩ := (FiniteMemoryValSyntax.core (.simple hi)).accepts (K := K) b
    obtain ⟨val, ev⟩ := (memoryCompoundSyntax op hop hp (.readArray hq (.core (.simple hi))) hv).accepts b
    cases q <;> dsimp only [compileStmt]
    · rw [ei, ev]; exact ⟨_, rfl⟩
    · rw [ep, ei, ev]; exact ⟨_, rfl⟩
  | field f hf hq =>
    rename_i s q
    obtain ⟨ptr, ep⟩ := hq.accepts b
    obtain ⟨val, ev⟩ := (memoryCompoundSyntax op hop hp (.field f hf hq) hv).accepts b
    cases q <;> dsimp only [compileStmt]
    · rw [ev]; exact ⟨_, rfl⟩
    · rw [ep, ev]; exact ⟨_, rfl⟩

theorem memoryAssignValSyntax_of_cert {dst : Idx Γ (.val p)} {v : Val C Γ p}
    {G : Evm.Frag Γ} {code : List Evm.Instr}
    (h : StmtFrag b (AliasEnv.toFrag Γ K) G (.assignLocal dst v) code) : FiniteMemoryValSyntax K v := by
  cases h with | assign F dst e code he => exact memoryValSyntax_of_cert he

theorem memoryCompoundSyntax_of_cert (op : BinOp) (hop : op.hasCompoundAssign = true)
    (hp : p.isNumeric = true) {l : OpLoc C Γ p} {v : Val C Γ p} {G : Evm.Frag Γ}
    {code : List Evm.Instr} (h : StmtFrag b (AliasEnv.toFrag Γ K) G (.opAssign op hop hp l v) code) :
    FiniteMemoryTargetSyntax l ∧ FiniteMemoryValSyntax K v := by
  cases h with
  | compoundLocal F op hop hp dst r code hs =>
    exact ⟨.local dst, memoryCompoundRightSyntax op hop hp (memoryAssignValSyntax_of_cert hs)⟩
  | compoundMemory F op hop hp a src i r code hs =>
    have hw := memoryWriteSyntax_of_cert hs
    cases hw with | array hq hi hv =>
      cases hi with | core hc => cases hc with | simple hi =>
        exact ⟨.array hq hi, memoryCompoundRightSyntax op hop hp hv⟩
  | compoundField F op hop hp src f hf r code hs =>
    have hw := memoryWriteSyntax_of_cert hs
    cases hw with | field f hf hq hv =>
      exact ⟨.field _ hf hq, memoryCompoundRightSyntax op hop hp hv⟩

theorem memoryCompound_frag (op : BinOp) (hop : op.hasCompoundAssign = true)
    (hp : p.isNumeric = true) {l : OpLoc C Γ p} {v : Val C Γ p} {F : Evm.Frag Γ}
    (out : CompiledStmt b F (.opAssign op hop hp l v)) : out.frag = F := by
  cases out with | mk G code cert => cases cert <;> rfl

theorem finiteMemoryCompoundSyntax_iff (op : BinOp) (hop : op.hasCompoundAssign = true)
    (hp : p.isNumeric = true) (l : OpLoc C Γ p) (v : Val C Γ p) :
    (FiniteMemoryTargetSyntax l ∧ FiniteMemoryValSyntax K v) ↔ ∃ out,
      compileStmt b (AliasEnv.toFrag Γ K) (.opAssign op hop hp l v) = some out ∧
      out.frag = AliasEnv.toFrag Γ K := by
  constructor
  · rintro ⟨hl, hv⟩
    obtain ⟨out, ho⟩ := hl.compoundAccepts op hop hp hv (b := b)
    exact ⟨out, ho, memoryCompound_frag op hop hp out⟩
  · rintro ⟨out, _, _⟩
    exact memoryCompoundSyntax_of_cert op hop hp out.cert

theorem memoryIncrementSyntax_of_cert (op : IncDec) (hp : p.isNumeric = true)
    {l : OpLoc C Γ p} {G : Evm.Frag Γ} {code : List Evm.Instr}
    (h : StmtFrag b (AliasEnv.toFrag Γ K) G (.incDec op hp l) code) : FiniteMemoryTargetSyntax l := by
  cases h with
  | incrementMemory F op hp a src i code hs =>
    exact (memoryCompoundSyntax_of_cert _ _ _ hs).1
  | incrementLocal F op hp dst code hs => exact (memoryCompoundSyntax_of_cert _ _ _ hs).1
  | incrementField F op hp src f hf code hs => exact (memoryCompoundSyntax_of_cert _ _ _ hs).1

theorem memoryIncrement_frag (op : IncDec) (hp : p.isNumeric = true)
    {l : OpLoc C Γ p} {F : Evm.Frag Γ} (out : CompiledStmt b F (.incDec op hp l)) : out.frag = F := by
  cases out with | mk G code cert => cases cert <;> rfl

theorem finiteMemoryIncrementSyntax_iff (op : IncDec) (hp : p.isNumeric = true) (l : OpLoc C Γ p) :
    FiniteMemoryTargetSyntax l ↔ ∃ out,
      compileStmt b (AliasEnv.toFrag Γ K) (.incDec op hp l) = some out ∧
      out.frag = AliasEnv.toFrag Γ K := by
  constructor
  · intro h
    obtain ⟨bump, eb⟩ := h.accepts (K := K) b op hp
    dsimp only [compileStmt]
    rw [eb]
    exact ⟨_, rfl, rfl⟩
  · rintro ⟨out, _, _⟩
    exact memoryIncrementSyntax_of_cert op hp out.cert

end Solidity.Backend.CompilerTotalWide.Structural
