import Solidity.Backend.CompilerTotalWideStructuralMemoryTargets
import Solidity.Backend.CompilerTotalWideStructuralMemoryCopyScalars

/-! Actual storage-copy bump selection, with no broadened certificate premise. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Evm.Memory
variable {C : Contract} {Γ : Ctx} {K : AliasEnv}

theorem FiniteMemoryTargetSyntax.acceptsStorageCopy {p : PrimTy} {l : OpLoc C Γ p}
    (h : FiniteMemoryTargetSyntax l) (b : Nat) (op : IncDec) (hp : p.isNumeric = true) :
    ∃ out, StorageCopy.compileBump b (AliasEnv.toFrag Γ K) op hp l = some out := by
  cases h with
  | «local» i =>
    obtain ⟨out, hout⟩ := (memoryCompoundSyntax op.binOp (increment_compound op) hp
      (.core (.simple (.local i))) (memoryIncrementSyntax hp)).accepts (K := K) b
    dsimp only [StorageCopy.compileBump]
    rw [hout]
    exact ⟨_, rfl⟩
  | array hptr hi =>
    obtain ⟨ptr, ep⟩ := hptr.accepts b
    obtain ⟨index, ei⟩ := (FiniteMemoryValSyntax.core (.simple hi)).accepts (K := K) b
    obtain ⟨value, ev⟩ := (memoryCompoundSyntax op.binOp (increment_compound op) hp
      (.readArray hptr (.core (.simple hi))) (memoryIncrementSyntax hp)).accepts (K := K) b
    cases hptr <;> dsimp only [StorageCopy.compileBump] <;> simp only [ep, ei, ev] <;> exact ⟨_, rfl⟩
  | field f hf hptr =>
    obtain ⟨ptr, ep⟩ := hptr.accepts b
    obtain ⟨value, ev⟩ := (memoryCompoundSyntax op.binOp (increment_compound op) hp
      (.field f hf hptr) (memoryIncrementSyntax hp)).accepts (K := K) b
    cases hptr <;> dsimp only [StorageCopy.compileBump] <;> simp only [ep, ev] <;> exact ⟨_, rfl⟩

theorem memoryCopyTargetSyntax_of {p : PrimTy} (l : OpLoc C Γ p) (b : Nat) (op : IncDec)
    (hp : p.isNumeric = true) (out) (h : StorageCopy.compileBump b (AliasEnv.toFrag Γ K) op hp l = some out) :
    FiniteMemoryTargetSyntax l := by
  cases l with
  | «local» i => exact .local i
  | root r hr => cases h
  | field src f hf => cases h
  | index it src i => cases h
  | mfield src f hf =>
    cases src with
    | var i hm => exact .field f hf (.local i hm)
    | loc l =>
      dsimp only [StorageCopy.compileBump] at h
      cases ep : compilePtr b (.loc l) with
      | none => rw [ep] at h; cases h
      | some ptr => exact .field f hf (pointerSyntax_of_cert ptr.cert)
  | mindex a src i =>
    cases a with
    | fixed => cases h
    | dyn =>
      cases src with
      | var j hm =>
        dsimp only [StorageCopy.compileBump] at h
        cases ei : compileVal b (AliasEnv.toFrag Γ K) (.simple i) with
        | none => rw [ei] at h; cases h
        | some index => exact .array (.local j hm) (simpleSyntax_of_memory_cert index.cert)
      | loc l =>
        dsimp only [StorageCopy.compileBump] at h
        cases ep : compilePtr b (.loc l) with
        | none => rw [ep] at h; cases h
        | some ptr =>
          rw [ep] at h
          cases ei : compileVal b (AliasEnv.toFrag Γ K) (.simple i) with
          | none => rw [ei] at h; cases h
          | some index => exact .array (pointerSyntax_of_cert ptr.cert) (simpleSyntax_of_memory_cert index.cert)

end Solidity.Backend.CompilerTotalWide.Structural
