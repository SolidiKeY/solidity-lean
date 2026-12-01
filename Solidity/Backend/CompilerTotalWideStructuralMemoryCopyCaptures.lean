import Solidity.Backend.CompilerTotalWideStructuralMemoryCaptures
import Solidity.Backend.CompilerTotalWideStructuralMemoryCopyTargets

/-! Storage-copy capture recognition retains the actual receiver guard. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Evm.Memory
variable {C : Contract} {Γ : Ctx} {K : AliasEnv}

/-- Capture certificates preserve the complete input fragment, not just its live entries. -/
theorem memoryCopyCapture_frag {b : Nat} {p : PrimTy} (dst : Idx Γ (.val p)) (op : IncDec)
    (hp : p.isNumeric = true) (l : OpLoc C Γ p) (hs : l.recvSimple = true)
    (out : StorageCopy.CompiledStmt b (AliasEnv.toFrag Γ K) (.assignIncDec dst op hp l hs)) :
    out.frag = AliasEnv.toFrag Γ K := by
  cases out with | mk F code cert => cases cert <;> rfl

theorem FiniteMemoryCaptureSyntax.acceptsStorageCopy {p : PrimTy} {l : OpLoc C Γ p}
    (h : FiniteMemoryCaptureSyntax l) (b : Nat) (dst : Idx Γ (.val p)) (op : IncDec)
    (hp : p.isNumeric = true) (hs : l.recvSimple = true) :
    ∃ out, StorageCopy.compileStmt b (AliasEnv.toFrag Γ K) (.assignIncDec dst op hp l hs) = some out := by
  cases h with
  | «local» src =>
    obtain ⟨value, ev⟩ := (memoryBumpResultSyntax op hp
      (.core (.simple (.local src)))).accepts (K := K) b
    obtain ⟨bump, eb⟩ := (FiniteMemoryTargetSyntax.local src).acceptsStorageCopy (K := K) b op hp
    dsimp only [StorageCopy.compileStmt]
    rw [ev, eb]
    exact ⟨_, rfl⟩
  | array src hm hi =>
    obtain ⟨value, ev⟩ := (memoryBumpResultSyntax op hp
      (.readArray (.local src hm) (.core (.simple hi)))).accepts (K := K) b
    obtain ⟨bump, eb⟩ := (FiniteMemoryTargetSyntax.array (.local src hm) hi).acceptsStorageCopy (K := K) b op hp
    dsimp only [StorageCopy.compileStmt]
    rw [ev, eb]
    exact ⟨_, rfl⟩
  | field src hm f hf =>
    obtain ⟨value, ev⟩ := (memoryBumpResultSyntax op hp
      (.field f hf (.local src hm))).accepts (K := K) b
    obtain ⟨bump, eb⟩ := (FiniteMemoryTargetSyntax.field f hf (.local src hm)).acceptsStorageCopy (K := K) b op hp
    dsimp only [StorageCopy.compileStmt]
    rw [ev, eb]
    exact ⟨_, rfl⟩

theorem memoryCopyCaptureSyntax_of {p : PrimTy} (l : OpLoc C Γ p) (b : Nat)
    (dst : Idx Γ (.val p)) (op : IncDec) (hp : p.isNumeric = true) (hs : l.recvSimple = true)
    (out) (h : StorageCopy.compileStmt b (AliasEnv.toFrag Γ K) (.assignIncDec dst op hp l hs) = some out) :
    FiniteMemoryCaptureSyntax l := by
  cases l with
  | «local» src => exact .local src
  | root r hr => cases h
  | field src f hf => cases h
  | index it src i => cases h
  | mfield src f hf =>
    cases src with
    | var src hm => exact .field src hm f hf
    | loc l => cases hs
  | mindex a src i =>
    cases a with
    | fixed => cases h
    | dyn =>
      cases src with
      | loc l => cases hs
      | var src hm =>
        dsimp only [StorageCopy.compileStmt] at h
        cases ev : compileVal b (AliasEnv.toFrag Γ K)
            (bumpResultValue op hp (.readMem (.index .dyn (.var src hm) (.simple i)))) with
        | none => rw [ev] at h; cases h
        | some value =>
          rw [ev] at h
          cases eb : StorageCopy.compileBump b (AliasEnv.toFrag Γ K) op hp (.mindex .dyn (.var src hm) i) with
          | none => rw [eb] at h; cases h
          | some bump =>
            have ht := memoryCopyTargetSyntax_of (.mindex .dyn (.var src hm) i) b op hp bump eb
            cases ht with | array _ hi => exact .array src hm hi

/-- Both recognition directions include the exact output-knowledge identity. -/
theorem memoryCopyCaptureSyntax_iff {p : PrimTy} (l : OpLoc C Γ p) (b : Nat)
    (dst : Idx Γ (.val p)) (op : IncDec) (hp : p.isNumeric = true) (hs : l.recvSimple = true) :
    FiniteMemoryCaptureSyntax l ↔ ∃ out,
      StorageCopy.compileStmt b (AliasEnv.toFrag Γ K) (.assignIncDec dst op hp l hs) = some out ∧
      out.frag = AliasEnv.toFrag Γ K := by
  constructor
  · intro h
    obtain ⟨out, ho⟩ := h.acceptsStorageCopy b dst op hp hs
    exact ⟨out, ho, memoryCopyCapture_frag dst op hp l hs out⟩
  · rintro ⟨out, ho, _⟩
    exact memoryCopyCaptureSyntax_of l b dst op hp hs out ho

end Solidity.Backend.CompilerTotalWide.Structural
