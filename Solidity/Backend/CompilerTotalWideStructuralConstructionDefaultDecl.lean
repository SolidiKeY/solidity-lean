import Solidity.Backend.CompilerTotalWideStructuralConstructionDefaults
import Solidity.Backend.CompilerTotalWideStructuralObjects

/-! Default declarations recover their grammar from actual selector equations. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Evm Solidity.Evm.Memory
variable {C : Contract} {Γ : Ctx} {K : AliasEnv}

theorem constructionDefaultDecl_iff (b : Nat) (R : RefTy) (x : Var)
    (hd : (Ty.ref R).defaultOkS = true) (hm : (Ty.ref R).mapFree = true) :
    (0 < b ∧ ConstructionDefaultSyntax R) ↔ ∃ out,
      Construction.compileStmt (C := C) b (AliasEnv.toFrag Γ K) (.declMem R x none hd hm) = some out ∧
      out.frag = AliasEnv.toFrag (.mem R :: Γ) (.stable :: K) := by
  constructor
  · rintro ⟨hb, hs⟩
    obtain ⟨builder, he⟩ := (constructionDefaultSyntax_iff R hm).mp hs
    cases R with
    | array E =>
      cases E with
      | prim p =>
        dsimp only [Construction.compileStmt, Objects.compileStmt]
        rw [dif_pos hb]; exact ⟨_, rfl, rfl⟩
      | ref R =>
        cases R <;> dsimp only [Construction.compileStmt, Objects.compileStmt] <;>
          rw [dif_pos hb] <;> exact ⟨_, rfl, rfl⟩
    | struct s =>
      dsimp only [Construction.compileStmt, Objects.compileStmt]
      rw [dif_pos hb, he]; refine ⟨_, rfl, ?_⟩; rfl
    | fixed E n =>
      dsimp only [Construction.compileStmt, Objects.compileStmt]
      rw [dif_pos hb, he]; refine ⟨_, rfl, ?_⟩; rfl
    | mapping k E => cases hm
  · rintro ⟨out, he, _⟩
    cases R with
    | array E =>
      dsimp only [Construction.compileStmt, Objects.compileStmt] at he
      split at he
      · exact ⟨by assumption, .array E⟩
      · cases he
    | struct s =>
      dsimp only [Construction.compileStmt, Objects.compileStmt] at he
      split at he
      · refine ⟨by assumption, (constructionDefaultSyntax_iff _ hm).mpr ?_⟩
        cases hc : ReferenceDefaults.compileDefault (.struct s) hm with
        | none => simp only [hc, Option.bind_eq_bind, Option.bind_none, reduceCtorEq] at he
        | some builder => exact ⟨builder, rfl⟩
      · cases he
    | fixed E n =>
      dsimp only [Construction.compileStmt, Objects.compileStmt] at he
      split at he
      · refine ⟨by assumption, (constructionDefaultSyntax_iff _ hm).mpr ?_⟩
        cases hc : ReferenceDefaults.compileDefault (.fixed E n) hm with
        | none => simp only [hc, Option.bind_eq_bind, Option.bind_none, reduceCtorEq] at he
        | some builder => exact ⟨builder, rfl⟩
      · cases he
    | mapping k E => cases hm

end Solidity.Backend.CompilerTotalWide.Structural
