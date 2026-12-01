import Solidity.Backend.CompilerTotalWideStructuralMemoryValues

/-! Bidirectional finite-memory increment target recognition. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
variable {C : Contract} {Γ : Ctx} {K : AliasEnv}
open Solidity.Evm.Memory

theorem memoryIncrementSyntax {p : PrimTy} (hp : p.isNumeric = true) :
    FiniteMemoryValSyntax (C := C) (Γ := Γ) K (incrementOne hp) :=
  .core (.simple (.lit 1 _))

theorem memoryCompoundSyntax {p : PrimTy} (op : BinOp) (hop : op.hasCompoundAssign = true)
    (hp : p.isNumeric = true) {x y : Val C Γ p}
    (hx : FiniteMemoryValSyntax K x) (hy : FiniteMemoryValSyntax K y) :
    FiniteMemoryValSyntax K (compoundValue op hop hp x y) :=
  .binop op (BinOp.compound_accepts hop hp) (BinOp.compound_ret hop p) hx hy

theorem simpleSyntax_of_memory_cert {b : Nat} {p : PrimTy} {s : Simple C Γ p}
    {code : List Evm.Instr} (h : ValFrag b (AliasEnv.toFrag Γ K) (.simple s) code) :
    SimpleSyntax s := by
  cases h with | core _ hs => exact (simpleSyntax_iff s).mpr hs

theorem FiniteMemoryTargetSyntax.accepts {p : PrimTy} {l : OpLoc C Γ p}
    (h : FiniteMemoryTargetSyntax l) (b : Nat) (op : IncDec) (hp : p.isNumeric = true) :
    ∃ out, compileBump b (AliasEnv.toFrag Γ K) op hp l = some out := by
  cases h with
  | «local» i =>
    obtain ⟨out, hout⟩ := (memoryCompoundSyntax op.binOp (increment_compound op) hp
      (.core (.simple (.local i))) (memoryIncrementSyntax hp)).accepts (K := K) b
    dsimp only [compileBump]
    rw [hout]
    exact ⟨_, rfl⟩
  | array hptr hi =>
    obtain ⟨ptr, ep⟩ := hptr.accepts b
    obtain ⟨index, ei⟩ := (FiniteMemoryValSyntax.core (.simple hi)).accepts (K := K) b
    obtain ⟨value, ev⟩ := (memoryCompoundSyntax op.binOp (increment_compound op) hp
      (.readArray hptr (.core (.simple hi))) (memoryIncrementSyntax hp)).accepts (K := K) b
    cases hptr <;> dsimp only [compileBump] <;> simp only [ep, ei, ev] <;> exact ⟨_, rfl⟩
  | field f hf hptr =>
    obtain ⟨ptr, ep⟩ := hptr.accepts b
    obtain ⟨value, ev⟩ := (memoryCompoundSyntax op.binOp (increment_compound op) hp
      (.field f hf hptr) (memoryIncrementSyntax hp)).accepts (K := K) b
    cases hptr <;> dsimp only [compileBump] <;> simp only [ep, ev] <;> exact ⟨_, rfl⟩

theorem memoryTargetSyntax_of {p : PrimTy} (l : OpLoc C Γ p) (b : Nat) (op : IncDec)
    (hp : p.isNumeric = true) (out) (h : compileBump b (AliasEnv.toFrag Γ K) op hp l = some out) :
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
      dsimp only [compileBump] at h
      cases ep : compilePtr b (.loc l) with
      | none => rw [ep] at h; cases h
      | some ptr => exact .field f hf (pointerSyntax_of_cert ptr.cert)
  | mindex a src i =>
    cases a with
    | fixed => cases h
    | dyn =>
      cases src with
      | var j hm =>
        dsimp only [compileBump] at h
        cases ei : compileVal b (AliasEnv.toFrag Γ K) (.simple i) with
        | none => rw [ei] at h; cases h
        | some index => exact .array (.local j hm) (simpleSyntax_of_memory_cert index.cert)
      | loc l =>
        dsimp only [compileBump] at h
        cases ep : compilePtr b (.loc l) with
        | none => rw [ep] at h; cases h
        | some ptr =>
          rw [ep] at h
          cases ei : compileVal b (AliasEnv.toFrag Γ K) (.simple i) with
          | none => rw [ei] at h; cases h
          | some index => exact .array (pointerSyntax_of_cert ptr.cert) (simpleSyntax_of_memory_cert index.cert)

theorem finiteMemoryTargetSyntax_iff {p : PrimTy} (l : OpLoc C Γ p)
    (b : Nat) (op : IncDec) (hp : p.isNumeric = true) :
    FiniteMemoryTargetSyntax l ↔ ∃ out, compileBump b (AliasEnv.toFrag Γ K) op hp l = some out :=
  ⟨fun h => h.accepts b op hp, fun ⟨out, h⟩ => memoryTargetSyntax_of l b op hp out h⟩

end Solidity.Backend.CompilerTotalWide.Structural
