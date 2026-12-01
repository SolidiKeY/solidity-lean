import Solidity.Backend.CompilerTotalWideStructuralConstructionNewDecl

/-! Allocation converse uses actual default-selection success, not builder inhabitation. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Evm Solidity.Evm.Memory
variable {C : Contract} {Γ : Ctx} {K : AliasEnv}

theorem constructionReferenceDecl_of (b : Nat) (R : RefTy) (x : Var) (n : Simple C Γ .uint)
    (hn : (RefTy.array (.ref R)).newArrOk = true) (hm : (Ty.ref (.array (.ref R))).mapFree = true)
    (hb : 0 < b) (hs : simpleIn n = true)
    (out : Construction.CompiledStmt b (AliasEnv.toFrag Γ K)
      (.declMem (.array (.ref R)) x (some (.newArr n hn)) rfl hm))
    (he : Construction.compileStmt b (AliasEnv.toFrag Γ K) _ = some out) :
    ConstructionNewSyntax (E := .ref R) n := by
  cases R with
  | array E => exact .nested E ((simpleSyntax_iff n).mpr hs)
  | mapping k E => cases hm
  | struct s =>
    cases n
    case' lit v hv =>
      cases v
      case' ofNat k => cases k
    all_goals
      first | exact .empty _ | skip
    all_goals
      dsimp only [Construction.compileStmt, Objects.compileStmt] at he
      rw [dif_pos hb] at he
      try delta Construction.compileStmt.match_1 at he
      try dsimp only at he
      simp only [hs, dif_pos, Int.ofNat_eq_zero, Nat.succ_ne_zero, Int.negSucc_ne_zero, dif_neg] at he
      refine .reference _ ((simpleSyntax_iff _).mpr hs) ((constructionDefaultSyntax_iff (.struct s) hm).mpr ?_)
      cases hc : ReferenceDefaults.compileDefault (.struct s) hm with
      | none =>
        simp only [hc, Option.bind_eq_bind, Option.bind_none, reduceCtorEq] at he
        all_goals
          split at he
          · rename_i hz
            exfalso
            first | exact hz | exact Nat.noConfusion (Int.ofNat.inj hz)
          · cases he
      | some builder => exact ⟨builder, rfl⟩
  | fixed T count =>
    cases n
    case' lit v hv =>
      cases v
      case' ofNat k => cases k
    all_goals
      first | exact .empty _ | skip
    all_goals
      dsimp only [Construction.compileStmt, Objects.compileStmt] at he
      rw [dif_pos hb] at he
      try delta Construction.compileStmt.match_1 at he
      try dsimp only at he
      simp only [hs, dif_pos, Int.ofNat_eq_zero, Nat.succ_ne_zero, Int.negSucc_ne_zero, dif_neg] at he
      refine .reference _ ((simpleSyntax_iff _).mpr hs) ((constructionDefaultSyntax_iff (.fixed T count) hm).mpr ?_)
      cases hc : ReferenceDefaults.compileDefault (.fixed T count) hm with
      | none =>
        simp only [hc, Option.bind_eq_bind, Option.bind_none, reduceCtorEq] at he
        all_goals
          split at he
          · rename_i hz
            exfalso
            first | exact hz | exact Nat.noConfusion (Int.ofNat.inj hz)
          · cases he
      | some builder => exact ⟨builder, rfl⟩

theorem constructionNewDecl_of (b : Nat) (E : Ty) (x : Var) (n : Simple C Γ .uint)
    (hn : (RefTy.array E).newArrOk = true) (hm : (Ty.ref (.array E)).mapFree = true)
    (out : Construction.CompiledStmt b (AliasEnv.toFrag Γ K)
      (.declMem (.array E) x (some (.newArr n hn)) rfl hm))
    (he : Construction.compileStmt b (AliasEnv.toFrag Γ K) _ = some out) :
    0 < b ∧ ConstructionNewSyntax (E := E) n := by
  rcases out with ⟨F, code, cert⟩
  cases cert with
  | old hs => cases hs
  | primitive F p x n hb hs => exact ⟨hb, .primitive p ((simpleSyntax_iff n).mpr hs)⟩
  | nested F E x n hb hs hn hm => exact ⟨hb, .nested E ((simpleSyntax_iff n).mpr hs)⟩
  | newEmpty F E x hn hm hb => exact ⟨hb, .empty E⟩
  | reference F R x n hb hs hn hm builder =>
    exact ⟨hb, constructionReferenceDecl_of b R x n hn _ hb hs _ he⟩

theorem constructionNewDecl_iff (b : Nat) (E : Ty) (x : Var) (n : Simple C Γ .uint)
    (hn : (RefTy.array E).newArrOk = true) (hm : (Ty.ref (.array E)).mapFree = true) :
    (0 < b ∧ ConstructionNewSyntax (E := E) n) ↔ ∃ out,
      Construction.compileStmt b (AliasEnv.toFrag Γ K)
        (.declMem (.array E) x (some (.newArr n hn)) rfl hm) = some out ∧
        out.frag = AliasEnv.toFrag (.mem (.array E) :: Γ) (.stable :: K) :=
  ⟨fun ⟨hb, hs⟩ => constructionNewDecl_accepts b E x n hn hm hb hs,
    fun ⟨out, he, _⟩ => constructionNewDecl_of b E x n hn hm out he⟩

end Solidity.Backend.CompilerTotalWide.Structural
