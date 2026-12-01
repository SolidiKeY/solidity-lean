import Solidity.Backend.CompilerTotalWideStructuralMemoryValues
import Solidity.Backend.CompilerTotalWideStructuralMemoryCopySyntax
import Solidity.Evm.MemoryStorageCopyCompile

/-! Exact scalar statement recognition and complete output alias knowledge. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Evm.Memory.StorageCopy
variable {C : Contract} {Γ : Ctx} {K L : AliasEnv}

/-- Scalar assignment preserves the entire alias environment. -/
theorem memoryCopyAssignLocalSyntax_iff (b : Nat) {p : PrimTy}
    (i : Idx Γ (.val p)) (v : Val C Γ p) :
    MemoryCopyStmtSyntax b K (.assignLocal i v) L ↔ ∃ out,
      compileStmt b (AliasEnv.toFrag Γ K) (.assignLocal i v) = some out ∧
      out.frag = AliasEnv.toFrag Γ L := by
  constructor
  · intro h
    cases h with | assignLocal _ hv =>
      obtain ⟨value, ev⟩ := hv.accepts b
      dsimp only [compileStmt]
      rw [ev]
      exact ⟨_, rfl, rfl⟩
  · rintro ⟨⟨F, code, cert⟩, _, hF⟩
    cases cert with | assign _ _ _ _ hv =>
      have h := congrArg AliasEnv.ofFrag hF
      simp only [AliasEnv.ofFrag_toFrag] at h
      subst L
      exact .assignLocal i (memoryValSyntax_of_cert hv)

/-- Default and initialized declarations prepend exactly one stable entry. -/
theorem memoryCopyDeclLocalSyntax_iff (b : Nat) (p : PrimTy) (x : Var)
    (init : Option (Val C Γ p)) :
    MemoryCopyStmtSyntax b K (.declLocal p x init) L ↔ ∃ out,
      compileStmt b (AliasEnv.toFrag Γ K) (.declLocal p x init) = some out ∧
      out.frag = AliasEnv.toFrag (.val p :: Γ) L := by
  constructor
  · intro h
    cases h with | declLocal _ _ _ hv =>
      cases init with
      | none => exact ⟨_, rfl, rfl⟩
      | some v =>
        obtain ⟨value, ev⟩ := (hv v rfl).accepts b
        dsimp only [compileStmt]
        rw [ev]
        exact ⟨_, rfl, rfl⟩
  · rintro ⟨⟨F, code, cert⟩, _, hF⟩
    cases cert with
    | declare _ _ e _ hv =>
      change AliasEnv.toFrag (.val p :: Γ) (.stable :: K) = AliasEnv.toFrag _ L at hF
      have h := congrArg AliasEnv.ofFrag hF
      simp only [AliasEnv.ofFrag_toFrag] at h
      subst L
      exact .declLocal p x (some e) (by intro v hv'; cases hv'; exact memoryValSyntax_of_cert hv)
    | declareDefault _ _ _ =>
      change AliasEnv.toFrag (.val p :: Γ) (.stable :: K) = AliasEnv.toFrag _ L at hF
      have h := congrArg AliasEnv.ofFrag hF
      simp only [AliasEnv.ofFrag_toFrag] at h
      subst L
      exact .declLocal p x none (by intro v hv; cases hv)

/-- Primitive storage writes may consume memory values while retaining core locations. -/
theorem memoryCopyStorageWriteSyntax_iff (b : Nat) {p : PrimTy}
    (l : Loc C Γ (.prim p)) (v : Val C Γ p) :
    MemoryCopyStmtSyntax b K (.assign l (.val v)) L ↔ ∃ out,
      compileStmt b (AliasEnv.toFrag Γ K) (.assign l (.val v)) = some out ∧
      out.frag = AliasEnv.toFrag Γ L := by
  constructor
  · intro h
    cases h with | storageWrite hl hv =>
      obtain ⟨value, ev⟩ := hv.accepts b
      dsimp only [compileStmt]
      rw [dif_pos hl.accepts, ev]
      exact ⟨_, rfl, rfl⟩
  · rintro ⟨⟨F, code, cert⟩, _, hF⟩
    cases cert with | storageWrite _ _ _ _ hl hv =>
      have h := congrArg AliasEnv.ofFrag hF
      simp only [AliasEnv.ofFrag_toFrag] at h
      subst L
      exact .storageWrite (coreLocSyntax_of l hl) (memoryValSyntax_of_cert hv)

/-- Require compiles exactly the independent memory-valued condition language. -/
theorem memoryCopyRequireSyntax_iff (b : Nat) (c : Val C Γ .bool) :
    MemoryCopyStmtSyntax b K (.require c) L ↔ ∃ out,
      compileStmt b (AliasEnv.toFrag Γ K) (.require c) = some out ∧
      out.frag = AliasEnv.toFrag Γ L := by
  constructor
  · intro h
    cases h with | require hc =>
      obtain ⟨cond, ec⟩ := hc.accepts b
      dsimp only [compileStmt]
      rw [ec]
      exact ⟨_, rfl, rfl⟩
  · rintro ⟨⟨F, code, cert⟩, _, hF⟩
    cases cert with | require _ _ _ hc =>
      have h := congrArg AliasEnv.ofFrag hF
      simp only [AliasEnv.ofFrag_toFrag] at h
      subst L
      exact .require (memoryValSyntax_of_cert hc)

/-- Revert preserves all alias knowledge in the compiler output fragment. -/
theorem memoryCopyRevertSyntax_iff (b : Nat) :
    MemoryCopyStmtSyntax b K (.revert : Stmt C Γ Γ) L ↔ ∃ out,
      compileStmt b (AliasEnv.toFrag Γ K) (.revert : Stmt C Γ Γ) = some out ∧
      out.frag = AliasEnv.toFrag Γ L := by
  constructor
  · intro h
    cases h
    exact ⟨_, rfl, rfl⟩
  · rintro ⟨⟨F, code, cert⟩, _, hF⟩
    cases cert
    have h := congrArg AliasEnv.ofFrag hF
    simp only [AliasEnv.ofFrag_toFrag] at h
    subst L
    exact .revert K

end Solidity.Backend.CompilerTotalWide.Structural
