import Solidity.Backend.CompilerTotalWideStructuralConstructionNewConverse

/-! Rebinding and declaration use the same allocation guards. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Evm Solidity.Evm.Memory
variable {C : Contract} {Γ : Ctx} {K : AliasEnv}

private theorem rebindPrimitive_isSome (p : PrimTy) (b : Nat) (x : Var)
    (dst : Idx Γ (.mem (.array (.prim p)))) (n : Simple C Γ .uint)
    (hn : (RefTy.array (.prim p)).newArrOk = true) (hm : (Ty.ref (.array (.prim p))).mapFree = true) :
    (Construction.compileStmt b (AliasEnv.toFrag Γ K) (.rebindMem dst (.newArr n hn))).isSome =
      (Construction.compileStmt b (AliasEnv.toFrag Γ K)
        (.declMem (.array (.prim p)) x (some (.newArr n hn)) rfl hm)).isSome := by
  cases n
  case' lit v hv =>
    cases v
    case' ofNat k => cases k
  all_goals
    dsimp only [Construction.compileStmt, Objects.compileStmt]
    by_cases hb : 0 < b
    · rw [dif_pos hb, dif_pos hb]
      try delta Construction.compileStmt.match_1
      try dsimp only
      try simp only [dif_neg (show Int.ofNat (_ + 1) ≠ 0 from fun h => Nat.noConfusion (Int.ofNat.inj h))]
      try simp only [dif_neg (Int.negSucc_ne_zero _)]
      try rfl
      all_goals split <;> first | rfl | simp only [Option.bind_eq_bind, Option.isSome_bind, Option.isSome_some] <;> rfl
    · rw [dif_neg hb, dif_neg hb]; rfl

private theorem rebindNested_isSome (T : Ty) (b : Nat) (x : Var)
    (dst : Idx Γ (.mem (.array (.array T)))) (n : Simple C Γ .uint)
    (hn : (RefTy.array (.array T)).newArrOk = true) (hm : (Ty.ref (.array (.array T))).mapFree = true) :
    (Construction.compileStmt b (AliasEnv.toFrag Γ K) (.rebindMem dst (.newArr n hn))).isSome =
      (Construction.compileStmt b (AliasEnv.toFrag Γ K)
        (.declMem (.array (.array T)) x (some (.newArr n hn)) rfl hm)).isSome := by
  cases n
  case' lit v hv =>
    cases v
    case' ofNat k => cases k
  all_goals
    dsimp only [Construction.compileStmt, Objects.compileStmt]
    by_cases hb : 0 < b
    · rw [dif_pos hb, dif_pos hb]
      try delta Construction.compileStmt.match_1
      try dsimp only
      try simp only [dif_neg (show Int.ofNat (_ + 1) ≠ 0 from fun h => Nat.noConfusion (Int.ofNat.inj h))]
      try simp only [dif_neg (Int.negSucc_ne_zero _)]
      try rfl
      all_goals split <;> first | rfl | simp only [Option.bind_eq_bind, Option.isSome_bind, Option.isSome_some] <;> rfl
    · rw [dif_neg hb, dif_neg hb]; rfl

private theorem rebindStruct_isSome (s : Name) (b : Nat) (x : Var)
    (dst : Idx Γ (.mem (.array (.ref (.struct s))))) (n : Simple C Γ .uint)
    (hn : (RefTy.array (.ref (.struct s))).newArrOk = true) (hm : (Ty.ref (.array (.ref (.struct s)))).mapFree = true) :
    (Construction.compileStmt b (AliasEnv.toFrag Γ K) (.rebindMem dst (.newArr n hn))).isSome =
      (Construction.compileStmt b (AliasEnv.toFrag Γ K)
        (.declMem (.array (.ref (.struct s))) x (some (.newArr n hn)) rfl hm)).isSome := by
  cases n
  case' lit v hv =>
    cases v
    case' ofNat k => cases k
  all_goals
    dsimp only [Construction.compileStmt, Objects.compileStmt]
    by_cases hb : 0 < b
    · rw [dif_pos hb, dif_pos hb]
      try delta Construction.compileStmt.match_1
      try dsimp only
      try simp only [dif_neg (show Int.ofNat (_ + 1) ≠ 0 from fun h => Nat.noConfusion (Int.ofNat.inj h))]
      try simp only [dif_neg (Int.negSucc_ne_zero _)]
      try rfl
      all_goals split <;> first | rfl | simp only [Option.bind_eq_bind, Option.isSome_bind, Option.isSome_some] <;> rfl
    · rw [dif_neg hb, dif_neg hb]; rfl

private theorem rebindFixed_isSome (T : Ty) (count : Nat) (b : Nat) (x : Var)
    (dst : Idx Γ (.mem (.array (.ref (.fixed T count))))) (n : Simple C Γ .uint)
    (hn : (RefTy.array (.ref (.fixed T count))).newArrOk = true) (hm : (Ty.ref (.array (.ref (.fixed T count)))).mapFree = true) :
    (Construction.compileStmt b (AliasEnv.toFrag Γ K) (.rebindMem dst (.newArr n hn))).isSome =
      (Construction.compileStmt b (AliasEnv.toFrag Γ K)
        (.declMem (.array (.ref (.fixed T count))) x (some (.newArr n hn)) rfl hm)).isSome := by
  cases n
  case' lit v hv =>
    cases v
    case' ofNat k => cases k
  all_goals
    dsimp only [Construction.compileStmt, Objects.compileStmt]
    by_cases hb : 0 < b
    · rw [dif_pos hb, dif_pos hb]
      try delta Construction.compileStmt.match_1
      try dsimp only
      try simp only [dif_neg (show Int.ofNat (_ + 1) ≠ 0 from fun h => Nat.noConfusion (Int.ofNat.inj h))]
      try simp only [dif_neg (Int.negSucc_ne_zero _)]
      try rfl
      all_goals split <;> first | rfl | simp only [Option.bind_eq_bind, Option.isSome_bind, Option.isSome_some] <;> rfl
    · rw [dif_neg hb, dif_neg hb]; rfl

theorem constructionRebind_iff (b : Nat) (E : Ty) (dst : Idx Γ (.mem (.array E)))
    (n : Simple C Γ .uint) (hn : (RefTy.array E).newArrOk = true) :
    (0 < b ∧ ConstructionNewSyntax (E := E) n) ↔ ∃ out,
      Construction.compileStmt b (AliasEnv.toFrag Γ K) (.rebindMem dst (.newArr n hn)) = some out ∧
      out.frag = AliasEnv.toFrag Γ K := by
  have hm := RefTy.mapFree_of_newArrOk hn
  have he : (Construction.compileStmt b (AliasEnv.toFrag Γ K) (.rebindMem dst (.newArr n hn))).isSome =
      (Construction.compileStmt b (AliasEnv.toFrag Γ K)
        (.declMem (.array E) (.user "") (some (.newArr n hn)) rfl hm)).isSome := by
    cases E with
    | prim p => exact rebindPrimitive_isSome p b (.user "") dst n hn hm
    | ref R => cases R with
      | array T => exact rebindNested_isSome T b (.user "") dst n hn hm
      | struct s => exact rebindStruct_isSome s b (.user "") dst n hn hm
      | fixed T count => exact rebindFixed_isSome T count b (.user "") dst n hn hm
      | mapping k T => cases hm
  constructor
  · intro hs
    obtain ⟨decl, hd, _⟩ := (constructionNewDecl_iff b E (.user "") n hn hm).mp hs
    obtain ⟨out, ho⟩ := Option.isSome_iff_exists.mp (he.trans (Option.isSome_iff_exists.mpr ⟨decl, hd⟩))
    rcases out with ⟨F, code, cert⟩
    refine ⟨_, ho, ?_⟩
    cases cert with | old hc => cases hc | _ => rfl
  · rintro ⟨out, ho, _⟩
    obtain ⟨decl, hd⟩ := Option.isSome_iff_exists.mp (he.symm.trans (Option.isSome_iff_exists.mpr ⟨out, ho⟩))
    exact constructionNewDecl_of b E (.user "") n hn hm decl hd

end Solidity.Backend.CompilerTotalWide.Structural
