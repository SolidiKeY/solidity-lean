import Solidity.Backend.CompilerTotalWideStructuralMemoryWrites
import Solidity.Backend.CompilerTotalWideStructuralMemoryDefaults

/-! Deletion recognition retains the allocator guards and exact alias state. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Evm.Memory
variable {C : Contract} {Γ : Ctx} {K L : AliasEnv}

private theorem defaultValueSyntax (p : PrimTy) :
    FiniteMemoryValSyntax (C := C) (Γ := Γ) K (deleteDefaultValue p) := by
  cases p with
  | uint => exact .core (.simple (.lit 0 rfl))
  | int => exact .core (.simple (.lit 0 rfl))
  | bool => exact .core (.simple (.bool false))

theorem finiteMemoryDeleteSyntax_iff (b : Nat) {T : Ty}
    (q : MPath C Γ T) (hd : T.defaultOkS = true) :
    FiniteMemoryStmtSyntax b K (.deleteMem q hd) L ↔ ∃ out,
      compileStmt b (AliasEnv.toFrag Γ K) (.deleteMem q hd) = some out ∧
      out.frag = AliasEnv.toFrag Γ L := by
  constructor
  · intro h
    cases h with | deleteMem _ hq =>
      cases hq with
      | @element p q i hp hi =>
        obtain ⟨ptr, ep⟩ := hp.accepts b
        obtain ⟨index, ei⟩ := hi.accepts b
        obtain ⟨value, ev⟩ := (defaultValueSyntax (C := C) (Γ := Γ) (K := K) p).accepts b
        cases hp <;> dsimp only [compileStmt] <;> simp only [ep, ei, ev] <;> exact ⟨_, rfl, rfl⟩
      | @field s p q f hf hp =>
        obtain ⟨ptr, ep⟩ := hp.accepts b
        obtain ⟨value, ev⟩ := (defaultValueSyntax (C := C) (Γ := Γ) (K := K) p).accepts b
        cases hp <;> dsimp only [compileStmt] <;> simp only [ep, ev] <;> exact ⟨_, rfl, rfl⟩
      | array hb hp =>
        cases hp with
        | «local» i hm =>
          dsimp only [compileStmt]; rw [dif_pos hb]
          exact ⟨_, rfl, rfl⟩
        | field parent hf hp =>
          obtain ⟨ptr, ep⟩ := hp.accepts b
          dsimp only [compileStmt]; rw [dif_pos hb, ep]
          exact ⟨_, rfl, rfl⟩
      | struct hb hs hp =>
        obtain ⟨data, ed⟩ := (finiteDefaultCode_iff _).mp hs
        cases hp with
        | «local» i hm =>
          dsimp only [compileStmt]; rw [dif_pos hb]
          split
          · rename_i hc; simp only [ed, reduceCtorEq] at hc
          · exact ⟨_, rfl, rfl⟩
        | field parent hf hp =>
          obtain ⟨ptr, ep⟩ := hp.accepts b
          dsimp only [compileStmt]; rw [dif_pos hb]
          split
          · rename_i hc; simp only [ed, reduceCtorEq] at hc
          · rw [ep]; exact ⟨_, rfl, rfl⟩
  · rintro ⟨⟨F, code, cert⟩, _, hF⟩
    cases cert with
    | deleteElement _ dst hm i index hi =>
      have h := congrArg AliasEnv.ofFrag hF
      simp only [AliasEnv.ofFrag_toFrag] at h
      subst L
      exact .deleteMem hd (.element (.local dst hm) (memoryValSyntax_of_cert hi))
    | deletePathElement _ src i code hc =>
      have h := congrArg AliasEnv.ofFrag hF
      simp only [AliasEnv.ofFrag_toFrag] at h
      subst L
      obtain ⟨G, hc⟩ : ∃ G, StmtFrag b (AliasEnv.toFrag Γ K) G _ code := ⟨_, hc⟩
      cases hc with
      | write _ dst hm _ _ _ _ hi hv =>
        exact .deleteMem hd (.element (.local dst hm) (memoryValSyntax_of_cert hi))
      | writePathArray _ _ _ hp _ _ _ _ hi hv =>
        exact .deleteMem hd (.element (pointerSyntax_of_cert hp) (memoryValSyntax_of_cert hi))
    | deleteField _ src hf code hc =>
      have h := congrArg AliasEnv.ofFrag hF
      simp only [AliasEnv.ofFrag_toFrag] at h
      subst L
      obtain ⟨G, hc⟩ : ∃ G, StmtFrag b (AliasEnv.toFrag Γ K) G _ code := ⟨_, hc⟩
      cases hc with
      | writeField _ dst hm _ _ _ hv =>
        exact .deleteMem hd (.field _ hf (.local dst hm))
      | writePathField _ _ _ hp _ _ _ hv =>
        exact .deleteMem hd (.field _ hf (pointerSyntax_of_cert hp))
    | deleteArray _ dst code hc =>
      have h := congrArg AliasEnv.ofFrag hF
      simp only [AliasEnv.ofFrag_toFrag] at h
      subst L
      obtain ⟨G, hc⟩ : ∃ G, StmtFrag b (AliasEnv.toFrag Γ K) G _ code := ⟨_, hc⟩
      cases hc with | reallocate _ _ _ _ hb hn =>
        exact .deleteMem hd (.array hb (.local dst rfl))
    | deleteArrayField _ src hf pointer hp hb =>
      have h := congrArg AliasEnv.ofFrag hF
      simp only [AliasEnv.ofFrag_toFrag] at h
      subst L
      exact .deleteMem hd (.array hb (.field src hf (pointerSyntax_of_cert hp)))
    | deleteStruct _ dst _ hm hb data hc =>
      have h := congrArg AliasEnv.ofFrag hF
      simp only [AliasEnv.ofFrag_toFrag] at h
      subst L
      exact .deleteMem hd (.struct hb ((finiteDefaultSyntax_iff _).mpr ⟨_, hc.1⟩) (.local dst hm))
    | deleteStructField _ src hf _ hm pointer hp hb data hc =>
      have h := congrArg AliasEnv.ofFrag hF
      simp only [AliasEnv.ofFrag_toFrag] at h
      subst L
      exact .deleteMem hd (.struct hb ((finiteDefaultSyntax_iff _).mpr ⟨_, hc.1⟩)
        (.field src hf (pointerSyntax_of_cert hp)))

end Solidity.Backend.CompilerTotalWide.Structural
