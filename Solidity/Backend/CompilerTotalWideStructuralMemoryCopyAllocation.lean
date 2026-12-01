import Solidity.Backend.CompilerTotalWideStructuralMemoryCopyFields
import Solidity.Backend.CompilerTotalWideStructuralMemoryScalars

/-! Root storage copies retain actual field lookups, offsets and allocation guards. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Evm.Memory
variable {C : Contract} {Γ : Ctx} {K L : AliasEnv}

theorem FiniteCopyFieldsSyntax.primitive {s : Name} {fs : List (Name × Ty)}
    (h : FiniteCopyFieldsSyntax C s fs) : primitiveMembers fs = true := by
  induction h with
  | nil => rfl
  | cons f p hf ho ht ih => exact ih

theorem finiteCopyFieldsSyntax_of_cert {b : Nat} {F : Evm.Frag Γ} {s : Name} {root : Name}
    {hr : C.rootType root = some (.ref (.struct s))} {fs : List (Name × Ty)} {code : List Evm.Instr}
    (h : CopyLoads b F root hr fs code) : FiniteCopyFieldsSyntax C s fs := by
  induction h with
  | nil => exact .nil
  | cons f p hf he ht ih =>
    exact .cons f p hf (by simpa only [copyMember, Evm.valIn, Evm.locIn,
      Evm.spathIn, Bool.and_true, decide_eq_true_eq] using he) ih

theorem finiteMemoryCopyRebindSyntax_iff (b : Nat) (s : Name) (dst : Idx Γ (.mem (.struct s)))
    (root : Name) (hr : C.rootType root = some (.ref (.struct s)))
    (hm : (Ty.ref (.struct s)).mapFree = true) :
    FiniteMemoryStmtSyntax b K (.rebindMem dst (.copy (.loc (.root root hr)) hm)) L ↔ ∃ out,
      compileStmt b (AliasEnv.toFrag Γ K) (.rebindMem dst (.copy (.loc (.root root hr)) hm)) = some out ∧
      out.frag = AliasEnv.toFrag Γ L := by
  constructor
  · intro h
    cases h with | rebindMem _ hi =>
      cases hi with | copyStruct _ _ _ hb hf =>
        obtain ⟨loads, el⟩ := (finiteCopyFieldsSyntax_iff b (AliasEnv.toFrag Γ K) root hr _).mp hf
        dsimp only [compileStmt]
        rw [dif_pos hb, dif_pos hf.primitive, el]
        exact ⟨_, rfl, rfl⟩
  · rintro ⟨⟨F, code, cert⟩, _, hF⟩
    cases cert with | rebindCopyStruct _ _ _ _ _ _ hb hp loads hc =>
      have h := congrArg AliasEnv.ofFrag hF
      simp only [AliasEnv.ofFrag_toFrag] at h
      subst L
      exact .rebindMem dst (.copyStruct root hr hm hb (finiteCopyFieldsSyntax_of_cert hc))

theorem finiteMemoryCopyDeclSyntax_iff (b : Nat) (s : Name) (x : Var)
    (root : Name) (hr : C.rootType root = some (.ref (.struct s)))
    (hm : (Ty.ref (.struct s)).mapFree = true) :
    FiniteMemoryStmtSyntax (Γ := Γ) b K
      (.declMem (.struct s) x (some (.copy (.loc (.root root hr)) hm)) rfl hm) L ↔ ∃ out,
      compileStmt b (AliasEnv.toFrag Γ K)
        (.declMem (.struct s) x (some (.copy (.loc (.root root hr)) hm)) rfl hm) = some out ∧
      out.frag = AliasEnv.toFrag (.mem (.struct s) :: Γ) L := by
  constructor
  · intro h
    cases h with | declMem _ _ _ _ _ hi =>
      cases hi with | explicit hi =>
        cases hi with | copyStruct _ _ _ hb hf =>
          obtain ⟨loads, el⟩ := (finiteCopyFieldsSyntax_iff b (AliasEnv.toFrag Γ K) root hr _).mp hf
          dsimp only [compileStmt]
          rw [dif_pos hb, dif_pos hf.primitive, el]
          exact ⟨_, rfl, rfl⟩
  · rintro ⟨⟨F, code, cert⟩, _, hF⟩
    cases cert with | copyStruct _ _ _ _ _ _ hb hp loads hc =>
      change AliasEnv.toFrag (.mem (.struct s) :: Γ) (.stable :: K) = AliasEnv.toFrag _ L at hF
      have h := congrArg AliasEnv.ofFrag hF
      simp only [AliasEnv.ofFrag_toFrag] at h
      subst L
      exact .declMem _ x _ rfl hm (.explicit (.copyStruct root hr hm hb (finiteCopyFieldsSyntax_of_cert hc)))

end Solidity.Backend.CompilerTotalWide.Structural
