import Solidity.Backend.CompilerTotalWideStructuralConstructionRebind

/-! Construction recognition preserves the full source alias transition. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Evm Solidity.Evm.Memory.Construction
variable {C : Contract} {b : Nat}

theorem ConstructionStmtSyntax.accepts {Γ Δ : Ctx} {K L : AliasEnv} {s : Stmt C Γ Δ}
    (h : ConstructionStmtSyntax b K s L) : ∃ out,
      compileStmt b (AliasEnv.toFrag Γ K) s = some out ∧ out.frag = AliasEnv.toFrag Δ L := by
  cases h with
  | object hs =>
    obtain ⟨out, ho, hf⟩ := hs.accepts (b := b)
    dsimp only [Memory.Construction.compileStmt]; rw [ho]; exact ⟨_, rfl, hf⟩
  | emptyArray E x hd hm hb => exact (constructionDefaultDecl_iff b _ x hd hm).mp ⟨hb, .array E⟩
  | defaultRef R x hd hm hb hs => exact (constructionDefaultDecl_iff b R x hd hm).mp ⟨hb, hs⟩
  | declareArray E x hn hm hb hs => exact (constructionNewDecl_iff b E x _ hn hm).mp ⟨hb, hs⟩
  | rebindArray i hn hb hs => exact (constructionRebind_iff b _ i _ hn).mp ⟨hb, hs⟩

theorem constructionStmtSyntax_of {Γ Δ : Ctx} {K : AliasEnv} {s : Stmt C Γ Δ}
    (out : CompiledStmt b (AliasEnv.toFrag Γ K) s)
    (he : compileStmt b (AliasEnv.toFrag Γ K) s = some out) :
    ConstructionStmtSyntax b K s (AliasEnv.ofFrag out.frag) := by
  rcases out with ⟨F, code, cert⟩
  cases cert with
  | old hc => exact .object (objectStmtSyntax_of_cert hc)
  | empty F E x hd hm hb =>
    change ConstructionStmtSyntax b K _ (.stable :: AliasEnv.ofFrag (AliasEnv.toFrag Γ K))
    simpa only [AliasEnv.ofFrag_toFrag] using
      ConstructionStmtSyntax.emptyArray (C := C) (Γ := Γ) (K := K) E x hd hm hb
  | defaultRef F R x hd hm hb builder =>
    have h := (constructionDefaultDecl_iff b R x hd hm).mpr ⟨_, he, rfl⟩
    change ConstructionStmtSyntax b K _ (.stable :: AliasEnv.ofFrag (AliasEnv.toFrag Γ K))
    simpa only [AliasEnv.ofFrag_toFrag] using
      ConstructionStmtSyntax.defaultRef (K := K) R x hd hm h.1 h.2
  | primitive F p x n hb hs =>
    change ConstructionStmtSyntax b K _ (.stable :: AliasEnv.ofFrag (AliasEnv.toFrag Γ K))
    simpa only [AliasEnv.ofFrag_toFrag] using
      ConstructionStmtSyntax.declareArray (K := K) (.prim p) x rfl rfl hb (.primitive p ((simpleSyntax_iff n).mpr hs))
  | nested F E x n hb hs hn hm =>
    change ConstructionStmtSyntax b K _ (.stable :: AliasEnv.ofFrag (AliasEnv.toFrag Γ K))
    simpa only [AliasEnv.ofFrag_toFrag] using
      ConstructionStmtSyntax.declareArray (K := K) (.array E) x hn _ hb (.nested E ((simpleSyntax_iff n).mpr hs))
  | newEmpty F E x hn hm hb =>
    change ConstructionStmtSyntax b K _ (.stable :: AliasEnv.ofFrag (AliasEnv.toFrag Γ K))
    simpa only [AliasEnv.ofFrag_toFrag] using
      ConstructionStmtSyntax.declareArray (C := C) (Γ := Γ) (K := K) E x hn hm hb (.empty E)
  | reference F R x n hb hs hn hm builder =>
    have h := constructionNewDecl_of b _ x n hn _ _ he
    change ConstructionStmtSyntax b K _ (.stable :: AliasEnv.ofFrag (AliasEnv.toFrag Γ K))
    simpa only [AliasEnv.ofFrag_toFrag] using
      ConstructionStmtSyntax.declareArray (K := K) (.ref R) x hn _ h.1 h.2
  | reprimitive F p dst n hb hs =>
    simpa only [AliasEnv.ofFrag_toFrag] using
      ConstructionStmtSyntax.rebindArray (K := K) dst rfl hb (.primitive p ((simpleSyntax_iff n).mpr hs))
  | renested F E dst n hb hs hn hm =>
    simpa only [AliasEnv.ofFrag_toFrag] using
      ConstructionStmtSyntax.rebindArray (K := K) dst hn hb (.nested E ((simpleSyntax_iff n).mpr hs))
  | reEmpty F E dst hn hb =>
    simpa only [AliasEnv.ofFrag_toFrag] using ConstructionStmtSyntax.rebindArray (C := C) (K := K) dst hn hb (.empty E)
  | rereference F R dst n hb hs hn hm builder =>
    have h := (constructionRebind_iff b _ dst n hn).mpr ⟨_, he, rfl⟩
    simpa only [AliasEnv.ofFrag_toFrag] using ConstructionStmtSyntax.rebindArray (K := K) dst hn h.1 h.2

end Solidity.Backend.CompilerTotalWide.Structural
