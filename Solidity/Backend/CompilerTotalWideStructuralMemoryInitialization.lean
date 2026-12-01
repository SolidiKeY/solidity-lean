import Solidity.Backend.CompilerTotalWideStructuralMemoryAliasDecl
import Solidity.Backend.CompilerTotalWideStructuralMemoryNewArray
import Solidity.Backend.CompilerTotalWideStructuralMemoryCopyAllocation
import Solidity.Backend.CompilerTotalWideStructuralMemoryDefaultDecl

/-! Complete initialization dispatch, including converse exclusion of unsupported shapes. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Evm.Memory
variable {C : Contract} {Γ : Ctx} {K L : AliasEnv}

theorem finiteMemoryRebindSyntax_iff (b : Nat) {R : RefTy}
    (dst : Idx Γ (.mem R)) (r : MRhs C Γ R) :
    FiniteMemoryStmtSyntax b K (.rebindMem dst r) L ↔ ∃ out,
      compileStmt b (AliasEnv.toFrag Γ K) (.rebindMem dst r) = some out ∧
      out.frag = AliasEnv.toFrag Γ L := by
  constructor
  · intro h
    cases h with | rebindMem _ hr =>
      cases hr with
      | alias hp => exact (finiteMemoryAliasRebindSyntax_iff b dst _).mp (.rebindMem dst (.alias hp))
      | newArray p hn hb hs =>
        exact (finiteMemoryNewArrayRebindSyntax_iff b p dst _ hn).mp (.rebindMem dst (.newArray p hn hb hs))
      | copyStruct root hr hm hb hf =>
        exact (finiteMemoryCopyRebindSyntax_iff b _ dst root hr hm).mp (.rebindMem dst (.copyStruct root hr hm hb hf))
  · rintro ⟨⟨F, code, cert⟩, hc, hF⟩
    cases cert with
    | rebind _ dst src hm => exact (finiteMemoryAliasRebindSyntax_iff b dst _).mpr ⟨_, hc, hF⟩
    | rebindPath _ dst src code hp => exact (finiteMemoryAliasRebindSyntax_iff b dst _).mpr ⟨_, hc, hF⟩
    | reallocate _ p dst n hb hs => exact (finiteMemoryNewArrayRebindSyntax_iff b p dst n rfl).mpr ⟨_, hc, hF⟩
    | rebindCopyStruct _ s dst root hr hm hb hp loads cert =>
      exact (finiteMemoryCopyRebindSyntax_iff b s dst root hr hm).mpr ⟨_, hc, hF⟩

theorem finiteMemoryDeclSyntax_iff (b : Nat) (R : RefTy) (x : Var) (r : Option (MRhs C Γ R))
    (hd : (r.isSome || (Ty.ref R).defaultOkS) = true) (hm : (Ty.ref R).mapFree = true) :
    FiniteMemoryStmtSyntax b K (.declMem R x r hd hm) L ↔ ∃ out,
      compileStmt b (AliasEnv.toFrag Γ K) (.declMem R x r hd hm) = some out ∧
      out.frag = AliasEnv.toFrag (.mem R :: Γ) L := by
  constructor
  · intro h
    cases h with | declMem _ _ _ _ _ hi =>
      cases hi with
      | array p hb =>
        exact (finiteMemoryDefaultDeclSyntax_iff b _ x hd hm).mp (.declMem _ x _ hd hm (.array p hb))
      | struct s hb hs =>
        exact (finiteMemoryDefaultDeclSyntax_iff b _ x hd hm).mp (.declMem _ x _ hd hm (.struct s hb hs))
      | explicit hr =>
        cases hr with
        | alias hp => exact (finiteMemoryAliasDeclSyntax_iff b _ x _ hm).mp (.declMem _ x _ hd hm (.explicit (.alias hp)))
        | newArray p hn hb hs =>
          exact (finiteMemoryNewArrayDeclSyntax_iff b p x _ hn).mp (.declMem _ x _ hd hm (.explicit (.newArray p hn hb hs)))
        | copyStruct root hr hm hb hf =>
          exact (finiteMemoryCopyDeclSyntax_iff b _ x root hr hm).mp
            (.declMem _ x _ hd hm (.explicit (.copyStruct root hr hm hb hf)))
  · rintro ⟨⟨F, code, cert⟩, hc, hF⟩
    cases cert with
    | declareAlias _ _ src hm => exact (finiteMemoryAliasDeclSyntax_iff b _ x _ hm).mpr ⟨_, hc, hF⟩
    | declarePathAlias _ _ src hm code hp => exact (finiteMemoryAliasDeclSyntax_iff b _ x _ hm).mpr ⟨_, hc, hF⟩
    | allocate _ p _ n hb hs => exact (finiteMemoryNewArrayDeclSyntax_iff b p x n rfl).mpr ⟨_, hc, hF⟩
    | defaultArray _ p _ code cert => exact (finiteMemoryDefaultDeclSyntax_iff b _ x hd hm).mpr ⟨_, hc, hF⟩
    | allocateStruct _ s _ hd hm hb data cert => exact (finiteMemoryDefaultDeclSyntax_iff b _ x hd hm).mpr ⟨_, hc, hF⟩
    | copyStruct _ s _ root hr hm hb hp loads cert =>
      exact (finiteMemoryCopyDeclSyntax_iff b s x root hr hm).mpr ⟨_, hc, hF⟩

end Solidity.Backend.CompilerTotalWide.Structural
