import Solidity.Backend.CompilerTotalWideMemoryWrites
import Solidity.Backend.CompilerTotalWideMemoryRebind
import Solidity.Backend.CompilerTotalWideMemoryDefaults

/-! Exact finite-memory deletion recognition, retaining allocation guards and alias knowledge. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Evm.Memory
variable {C : Contract} {Γ : Ctx} {b : Nat} {K : AliasEnv} {T : Ty}

theorem memoryDeleteDefaultSyntax (p : PrimTy) :
    FiniteMemoryValSyntax K (deleteDefaultValue (C := C) (Γ := Γ) p) := by
  cases p with
  | uint => exact .core (.simple (.lit 0 rfl))
  | int => exact .core (.simple (.lit 0 rfl))
  | bool => exact .core (.simple (.bool false))

theorem FiniteMemoryDeleteSyntax.accepts {q : MPath C Γ T}
    (h : FiniteMemoryDeleteSyntax b K q) (hd : T.defaultOkS = true) :
    ∃ out, compileStmt b (AliasEnv.toFrag Γ K) (.deleteMem q hd) = some out := by
  cases h with
  | element hp hi =>
    rename_i p q i
    obtain ⟨ptr, ep⟩ := hp.accepts b
    obtain ⟨ix, ei⟩ := hi.accepts b
    obtain ⟨val, ev⟩ := (memoryDeleteDefaultSyntax (K := K) (C := C) (Γ := Γ) p).accepts b
    cases q <;> dsimp only [compileStmt]
    · rw [ei]; exact ⟨_, rfl⟩
    · rw [ep, ei, ev]; exact ⟨_, rfl⟩
  | field f hf hp =>
    rename_i s p q
    obtain ⟨ptr, ep⟩ := hp.accepts b
    obtain ⟨val, ev⟩ := (memoryDeleteDefaultSyntax (K := K) (C := C) (Γ := Γ) p).accepts b
    cases q <;> dsimp only [compileStmt]
    · rw [ev]; exact ⟨_, rfl⟩
    · rw [ep, ev]; exact ⟨_, rfl⟩
  | array hb hp =>
    cases hp with
    | «local» dst hm =>
      dsimp only [compileStmt]
      rw [dif_pos hb]
      exact ⟨_, rfl⟩
    | field parent hf hp =>
      obtain ⟨ptr, ep⟩ := hp.accepts b
      dsimp only [compileStmt]
      rw [dif_pos hb, ep]
      exact ⟨_, rfl⟩
  | struct hb hs hp =>
    obtain ⟨data, he⟩ := (finiteDefaultCodeSyntax_iff _).mp hs
    cases hp with
    | «local» dst hm =>
      dsimp only [compileStmt]
      rw [dif_pos hb]
      split
      · rename_i hc; rw [he] at hc; cases hc
      · exact ⟨_, rfl⟩
    | field parent hf hp =>
      obtain ⟨ptr, ep⟩ := hp.accepts b
      dsimp only [compileStmt]
      rw [dif_pos hb]
      split
      · rename_i hc; rw [he] at hc; cases hc
      · rw [ep]; exact ⟨_, rfl⟩

theorem memoryDeleteSyntax_of_cert {q : MPath C Γ T} {G : Evm.Frag Γ}
    {hd : T.defaultOkS = true} {code : List Evm.Instr}
    (h : StmtFrag b (AliasEnv.toFrag Γ K) G (.deleteMem q hd) code) :
    FiniteMemoryDeleteSyntax b K q := by
  cases h with
  | deleteElement F dst hm i index hi => exact .element (.local dst hm) (memoryValSyntax_of_cert hi)
  | deletePathElement F src i code hs =>
    have hw := memoryWriteSyntax_of_cert hs
    cases hw with | array hp hi hv => exact .element hp hi
  | deleteArray F dst code hs =>
    have hr := memoryRebindSyntax_of_cert hs
    cases hr with | newArray p hn hb hi => exact .array hb (.local dst rfl)
  | deleteStruct F dst hd hm hb data cert =>
    exact .struct hb (finiteDefaultSyntax_of _ _ cert.1) (.local dst hm)
  | deleteArrayField F src hf pointer hp hb =>
    exact .array hb (.field src hf (pointerSyntax_of_cert hp))
  | deleteStructField F src hf hd hm pointer hp hb data cert =>
    exact .struct hb (finiteDefaultSyntax_of _ _ cert.1) (.field src hf (pointerSyntax_of_cert hp))
  | deleteField F src hf code hs =>
    have hw := memoryWriteSyntax_of_cert hs
    cases hw with | field f hf hp hv => exact .field _ hf hp

theorem memoryDelete_frag {q : MPath C Γ T} {F : Evm.Frag Γ} {hd : T.defaultOkS = true}
    (out : CompiledStmt b F (.deleteMem q hd)) : out.frag = F := by
  cases out with | mk G code cert => cases cert <;> rfl

theorem finiteMemoryDeleteSyntax_iff (q : MPath C Γ T) (hd : T.defaultOkS = true) :
    FiniteMemoryDeleteSyntax b K q ↔ ∃ out,
      compileStmt b (AliasEnv.toFrag Γ K) (.deleteMem q hd) = some out ∧
      out.frag = AliasEnv.toFrag Γ K := by
  constructor
  · intro h
    obtain ⟨out, ho⟩ := h.accepts hd
    exact ⟨out, ho, memoryDelete_frag out⟩
  · rintro ⟨out, _, _⟩
    exact memoryDeleteSyntax_of_cert out.cert

end Solidity.Backend.CompilerTotalWide.Structural
