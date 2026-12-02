import Solidity.Backend.CompilerTotalWideStructuralMemoryCopyCaptures
import Solidity.Backend.CompilerTotalWideStructuralMemoryCopySyntax

/-! Exact increment and capture statement grammars, including output alias knowledge. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Evm.Memory.StorageCopy
variable {C : Contract} {Γ : Ctx} {K L : AliasEnv}

/-- Increment recognition uses the actual bump selector, not unrestricted certificates. -/
theorem memoryCopyIncDecSyntax_iff (b : Nat) {p : PrimTy}
    (op : IncDec) (hp : p.isNumeric = true) (l : OpLoc C Γ p) :
    MemoryCopyStmtSyntax b K (.incDec op hp l) L ↔ ∃ out,
      compileStmt b (AliasEnv.toFrag Γ K) (.incDec op hp l) = some out ∧
      out.frag = AliasEnv.toFrag Γ L := by
  constructor
  · intro h
    cases h with | incDec _ _ ht =>
      obtain ⟨bump, eb⟩ := ht.acceptsStorageCopy (K := K) b op hp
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
      exact .incDec op hp (memoryCopyTargetSyntax_of l b op hp bump eb)

/-- Captured increments retain the supported receiver guard and the complete alias list. -/
theorem memoryCopyAssignIncDecSyntax_iff (b : Nat) {p : PrimTy}
    (dst : Idx Γ (.val p)) (op : IncDec) (hp : p.isNumeric = true)
    (l : OpLoc C Γ p) (hs : l.recvSimple = true) :
    MemoryCopyStmtSyntax b K (.assignIncDec dst op hp l hs) L ↔ ∃ out,
      compileStmt b (AliasEnv.toFrag Γ K) (.assignIncDec dst op hp l hs) = some out ∧
      out.frag = AliasEnv.toFrag Γ L := by
  constructor
  · intro h
    cases h with | assignIncDec _ _ _ _ ht =>
      exact (memoryCopyCaptureSyntax_iff l b dst op hp hs).mp ht
  · rintro ⟨out, ho, hF⟩
    have he := (memoryCopyCapture_frag dst op hp l hs out).symm.trans hF
    have h := congrArg AliasEnv.ofFrag he
    simp only [AliasEnv.ofFrag_toFrag] at h
    subst L
    exact .assignIncDec dst op hp hs (memoryCopyCaptureSyntax_of l b dst op hp hs out ho)

end Solidity.Backend.CompilerTotalWide.Structural
