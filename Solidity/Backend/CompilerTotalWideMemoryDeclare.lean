import Solidity.Backend.CompilerTotalWideMemoryRebind
import Solidity.Backend.CompilerTotalWideMemoryDefaults

/-! Exact memory-declaration admission and extended-fragment correspondence. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Evm.Memory
variable {C : Contract} {Γ : Ctx} {b : Nat} {R : RefTy}

theorem FiniteMemoryRhsSyntax.declareAccepts {r : MRhs C Γ R}
    (h : FiniteMemoryRhsSyntax b r) (F : Evm.Frag Γ) (x : Var)
    (hd : ((some r).isSome || (Ty.ref R).defaultOkS) = true)
    (hm : (Ty.ref R).mapFree = true) :
    ∃ out, compileStmt b F (.declMem R x (some r) hd hm) = some out := by
  cases h with
  | alias hp =>
    rename_i src
    obtain ⟨ptr, he⟩ := hp.accepts b
    cases R
    case array E =>
      cases E <;> cases src <;> dsimp only [compileStmt]
      all_goals first | exact ⟨_, rfl⟩ | rw [he]; exact ⟨_, rfl⟩
    all_goals cases src <;> dsimp only [compileStmt]
    all_goals first | exact ⟨_, rfl⟩ | rw [he]; exact ⟨_, rfl⟩
  | newArray p hn hb hi =>
    have he := (simpleSyntax_iff _).mp hi
    dsimp only [compileStmt]
    rw [dif_pos hb, dif_pos he]
    exact ⟨_, rfl⟩
  | copyStruct root hr hc hb hs =>
    obtain ⟨loads, he⟩ := hs.accepts b F root hr
    have hp := hs.primitive
    dsimp only [compileStmt]
    rw [dif_pos hb, dif_pos hp, he]
    exact ⟨_, rfl⟩

theorem FiniteMemoryInitSyntax.accepts {init : Option (MRhs C Γ R)}
    (h : FiniteMemoryInitSyntax b init) (F : Evm.Frag Γ) (x : Var)
    (hd : (init.isSome || (Ty.ref R).defaultOkS) = true) (hm : (Ty.ref R).mapFree = true) :
    ∃ out, compileStmt b F (.declMem R x init hd hm) = some out := by
  cases h with
  | explicit hr => exact hr.declareAccepts F x hd hm
  | array p hb =>
    dsimp only [compileStmt]
    rw [dif_pos hb]
    exact ⟨_, rfl⟩
  | struct s hb hs =>
    obtain ⟨data, he⟩ := (finiteDefaultCodeSyntax_iff _).mp hs
    dsimp only [compileStmt]
    rw [dif_pos hb]
    split
    · rename_i hc
      rw [he] at hc
      cases hc
    · exact ⟨_, rfl⟩

theorem memoryDeclareSyntax_of_cert {init : Option (MRhs C Γ R)} {F : Evm.Frag Γ}
    {G : Evm.Frag (.mem R :: Γ)} {x : Var}
    {hd : (init.isSome || (Ty.ref R).defaultOkS) = true} {hm : (Ty.ref R).mapFree = true}
    {code : List Evm.Instr} (h : StmtFrag b F G (.declMem R x init hd hm) code) :
    FiniteMemoryInitSyntax b init := by
  cases h with
  | declareAlias F x src hm => exact .explicit (.alias (.local src hm))
  | declarePathAlias F x src hm code hp => exact .explicit (.alias (pointerSyntax_of_cert hp))
  | allocate F p x n hb hn => exact .explicit (.newArray p _ hb ((simpleSyntax_iff n).mpr hn))
  | copyStruct F s x root hr hm hb hp loads plan =>
    exact .explicit (.copyStruct root hr hm hb (copyFieldsSyntax_of_cert plan))
  | allocateStruct F s x hd hm hb data cert => exact .struct s hb (finiteDefaultSyntax_of _ _ cert.1)
  | defaultArray F p x code hs =>
    cases hs with | allocate F p x n hb hn => exact .array p hb

theorem memoryDeclare_frag {init : Option (MRhs C Γ R)} {F : Evm.Frag Γ} {x : Var}
    {hd : (init.isSome || (Ty.ref R).defaultOkS) = true} {hm : (Ty.ref R).mapFree = true}
    (out : CompiledStmt b F (.declMem R x init hd hm)) : out.frag = F.push (.mem R) .ok := by
  cases out with | mk G code cert => cases cert <;> rfl

theorem finiteMemoryDeclareSyntax_iff (init : Option (MRhs C Γ R)) (F : Evm.Frag Γ)
    (x : Var) (hd : (init.isSome || (Ty.ref R).defaultOkS) = true) (hm : (Ty.ref R).mapFree = true) :
    FiniteMemoryInitSyntax b init ↔ ∃ out,
      compileStmt b F (.declMem R x init hd hm) = some out ∧ out.frag = F.push (.mem R) .ok := by
  constructor
  · intro h
    obtain ⟨out, ho⟩ := h.accepts F x hd hm
    exact ⟨out, ho, memoryDeclare_frag out⟩
  · rintro ⟨out, _, _⟩
    exact memoryDeclareSyntax_of_cert out.cert

end Solidity.Backend.CompilerTotalWide.Structural
