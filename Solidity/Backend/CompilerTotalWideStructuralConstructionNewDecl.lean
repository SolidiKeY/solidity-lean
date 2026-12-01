import Solidity.Backend.CompilerTotalWideStructuralConstructionDefaultDecl

/-! Source new-array grammar preserves literal-zero priority and actual default selection. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Evm Solidity.Evm.Memory
variable {C : Contract} {Γ : Ctx} {K : AliasEnv}

theorem ConstructionNewSyntax.simple {E : Ty} {n : Simple C Γ .uint}
    (h : ConstructionNewSyntax (E := E) n) : SimpleSyntax n := by
  cases h with
  | primitive _ hs => exact hs
  | nested _ hs => exact hs
  | empty _ => exact .lit 0 rfl
  | reference _ hs _ => exact hs

theorem constructionNewReference_iff (R : RefTy) (n : Simple C Γ .uint) :
    ConstructionNewSyntax (E := .ref R) n ↔
      SimpleSyntax n ∧ (n = .lit 0 rfl ∨ ConstructionDefaultSyntax R) := by
  constructor
  · intro h
    refine ⟨h.simple, ?_⟩
    cases h with
    | nested E hs => exact .inr (.array E)
    | empty E => exact .inl rfl
    | reference R hs hd => exact .inr hd
  · rintro ⟨hs, hz | hd⟩
    · cases hz; exact .empty _
    · exact .reference R hs hd

theorem constructionPrimitiveDecl_accepts (p : PrimTy) (b : Nat) (x : Var) (n : Simple C Γ .uint)
    (hn : (RefTy.array (.prim p)).newArrOk = true) (hm : (Ty.ref (.array (.prim p))).mapFree = true)
    (hb : 0 < b) (hsimple : simpleIn n = true) : ∃ out,
    Construction.compileStmt b (AliasEnv.toFrag Γ K)
      (.declMem (.array (.prim p)) x (some (.newArr n hn)) rfl hm) = some out ∧
      out.frag = AliasEnv.toFrag (.mem (.array (.prim p)) :: Γ) (.stable :: K) := by
  cases n
  case' lit v hv =>
    cases v
    case' ofNat k => cases k
  all_goals
    dsimp only [Construction.compileStmt, Objects.compileStmt]
    rw [dif_pos hb]
    try delta Construction.compileStmt.match_1
    try dsimp only
    simp only [hsimple, dif_pos]
    exact ⟨_, rfl, rfl⟩

theorem constructionNestedDecl_accepts (T : Ty) (b : Nat) (x : Var) (n : Simple C Γ .uint)
    (hn : (RefTy.array (.array T)).newArrOk = true) (hm : (Ty.ref (.array (.array T))).mapFree = true)
    (hb : 0 < b) (hsimple : simpleIn n = true) : ∃ out,
    Construction.compileStmt b (AliasEnv.toFrag Γ K)
      (.declMem (.array (.array T)) x (some (.newArr n hn)) rfl hm) = some out ∧
      out.frag = AliasEnv.toFrag (.mem (.array (.array T)) :: Γ) (.stable :: K) := by
  cases n
  case' lit v hv =>
    cases v
    case' ofNat k => cases k
  all_goals
    dsimp only [Construction.compileStmt, Objects.compileStmt]
    rw [dif_pos hb]
    try delta Construction.compileStmt.match_1
    try dsimp only
    simp only [hsimple, dif_pos]
    exact ⟨_, rfl, rfl⟩

theorem constructionReferenceDecl_accepts (R : RefTy) (b : Nat) (x : Var) (n : Simple C Γ .uint)
    (hn : (RefTy.array (.ref R)).newArrOk = true) (hm : (Ty.ref (.array (.ref R))).mapFree = true)
    (hb : 0 < b) (hsimple : simpleIn n = true) (hd : ConstructionDefaultSyntax R) : ∃ out,
    Construction.compileStmt b (AliasEnv.toFrag Γ K)
      (.declMem (.array (.ref R)) x (some (.newArr n hn)) rfl hm) = some out ∧
      out.frag = AliasEnv.toFrag (.mem (.array (.ref R)) :: Γ) (.stable :: K) := by
  obtain ⟨builder, he⟩ := (constructionDefaultSyntax_iff R hm).mp hd
  cases R with
  | array E => exact constructionNestedDecl_accepts E b x n hn hm hb hsimple
  | mapping k E => cases hm
  | struct s =>
    cases n
    case' lit v hv =>
      cases v
      case' ofNat k => cases k
    all_goals
      dsimp only [Construction.compileStmt, Objects.compileStmt]
      rw [dif_pos hb]
      try delta Construction.compileStmt.match_1
      try dsimp only
      simp only [hsimple, dif_pos, he]
      exact ⟨_, rfl, rfl⟩
  | fixed T count =>
    cases n
    case' lit v hv =>
      cases v
      case' ofNat k => cases k
    all_goals
      dsimp only [Construction.compileStmt, Objects.compileStmt]
      rw [dif_pos hb]
      try delta Construction.compileStmt.match_1
      try dsimp only
      simp only [hsimple, dif_pos, he]
      exact ⟨_, rfl, rfl⟩

theorem constructionNewDecl_accepts (b : Nat) (E : Ty) (x : Var) (n : Simple C Γ .uint)
    (hn : (RefTy.array E).newArrOk = true) (hm : (Ty.ref (.array E)).mapFree = true)
    (hb : 0 < b) (hs : ConstructionNewSyntax (E := E) n) : ∃ out,
    Construction.compileStmt b (AliasEnv.toFrag Γ K)
      (.declMem (.array E) x (some (.newArr n hn)) rfl hm) = some out ∧
      out.frag = AliasEnv.toFrag (.mem (.array E) :: Γ) (.stable :: K) := by
  have hsimple := (simpleSyntax_iff n).mp hs.simple
  cases E with
  | prim p => exact constructionPrimitiveDecl_accepts p b x n hn hm hb hsimple
  | ref R =>
    obtain ⟨_, hz | hd⟩ := (constructionNewReference_iff R n).mp hs
    · cases hz
      cases R <;> dsimp only [Construction.compileStmt, Objects.compileStmt] <;>
        rw [dif_pos hb] <;> (try rw [dif_pos hsimple]) <;> exact ⟨_, rfl, rfl⟩
    · exact constructionReferenceDecl_accepts R b x n hn hm hb hsimple hd

end Solidity.Backend.CompilerTotalWide.Structural
