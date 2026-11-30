import Solidity.Backend.CompilerTotalWideStructuralCoreEffects
import Solidity.Backend.CompilerTotalWideStructuralCoreSelectors
import Solidity.Backend.CompilerTotalWideStructuralCoreSources

/-! Forward core recognition preserves the complete source alias knowledge. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
variable {C : Contract}

mutual
theorem CoreStmtSyntax.accepts : {Γ Δ : Ctx} → {K L : AliasEnv} →
    {s : Stmt C Γ Δ} → {e : CoreEffects} → CoreStmtSyntax K s L e →
    Evm.inFrag (AliasEnv.toFrag Γ K) s = some (AliasEnv.toFrag Δ L)
  | _, _, _, _, _, _, .assign hl hv => by
    simp only [Evm.inFrag, Evm.Frag.guard, (coreAssignSyntax_iff _ _).mp ⟨hl, hv⟩, if_true]
  | _, _, _, _, _, _, .rebind i hq => by
    simp only [Evm.inFrag, hq.accepts, Option.map_some, AliasEnv.toFrag_set]
  | _, _, _, _, _, _, .assignLocal i hv => by
    simp only [Evm.inFrag, Evm.Frag.guard, hv.accepts, if_true]
  | Γ, _, K, _, _, _, .declLocal p x v hv => by
    have hi : v.all (Evm.valIn (AliasEnv.toFrag Γ K)) = true := by
      cases v with
      | none => rfl
      | some v => exact (hv v rfl).accepts
    simp only [Evm.inFrag, Evm.Frag.guard, hi, if_true, AliasEnv.toFrag_push, AliasLife.toFlag]
  | _, _, _, _, _, _, .unset R x => rfl
  | _, _, _, _, _, _, .bound R x hq => by
    simp only [Evm.inFrag, Evm.declStorageIn, hq.accepts, Option.map_some, AliasEnv.toFrag_push]
  | _, _, _, _, _, _, .opAssign op hop hp hl hv => by
    simp only [Evm.inFrag, Evm.Frag.guard, hl.accepts, hv.accepts, Bool.and_self, if_true]
  | _, _, _, _, _, _, .incDec op hp hl => by
    simp only [Evm.inFrag, Evm.Frag.guard, hl.accepts, if_true]
  | _, _, _, _, _, _, .assignIncDec i op hp hs hl => by
    simp only [Evm.inFrag, Evm.Frag.guard, hl.accepts, if_true]
  | _, _, _, _, _, _, .push hd hq hv => by
    simp only [Evm.inFrag, Evm.Frag.guard, (corePushSyntax_iff _ _).mp ⟨hq, hv⟩, if_true]
  | _, _, _, _, _, _, .pop hq => by
    simp only [Evm.inFrag, Evm.Frag.guard, hq.accepts, if_true, AliasEnv.toFrag_after]
  | _, _, _, _, _, _, .transfer hr ha => by
    simp only [Evm.inFrag, Evm.Frag.guard, hr.accepts, ha.accepts, Bool.and_self, if_true]
  | _, _, _, _, _, _, .delete fits hl => by
    have hf := List.all_eq_true.mpr (fun o ho => decide_eq_true (fits o ho))
    simp only [Evm.inFrag, Evm.Frag.guard, Evm.leavesFit, hf, hl.accepts, Bool.and_self, if_true, AliasEnv.toFrag_after]
  | _, _, _, _, _, _, .ite hc ht he => by
    simp only [Evm.inFrag, hc.accepts, if_true, ht.accepts, he.accepts,
      AliasEnv.toFrag_meet, AliasEnv.toFrag_restrict]
  | _, _, _, _, _, _, .block hb => by
    simp only [Evm.inFrag, hb.accepts, Option.map_some, AliasEnv.toFrag_restrict]
  | _, _, _, _, _, _, .require hc => by
    simp only [Evm.inFrag, Evm.Frag.guard, hc.accepts, if_true]
  | _, _, _, _, _, _, .assert hc => by
    simp only [Evm.inFrag, Evm.Frag.guard, hc.accepts, if_true]
  | _, _, _, _, _, _, .revert K => rfl
  | _, _, _, _, _, _, .call f ha hr hb => by
    simp only [Evm.inFrag, ha.accepts, if_true, ← AliasEnv.toFrag_initial, hb.accepts]
    rw [← hb.effects.2.2]
    simp only [Evm.Frag.after, ← AliasEnv.toFrag_after]
    exact (coreReturnSyntax_iff _ _).mpr ⟨hr, rfl⟩
  | _, _, _, _, _, _, .loop ann hc hb restored => by
    simp only [Evm.inFrag, hc.accepts, ← hb.effects.1, ← hb.effects.2.1, ← hb.effects.2.2,
      CoreEffects.zero, beq_self_eq_true, Bool.not_false, Bool.and_self, if_true, hb.accepts,
      ← AliasEnv.toFrag_restrict, restored]

theorem CoreProgSyntax.accepts : {Γ Δ : Ctx} → {K L : AliasEnv} →
    {P : Prog C Γ Δ} → {e : CoreEffects} → CoreProgSyntax K P L e →
    Evm.inFragP (AliasEnv.toFrag Γ K) P = some (AliasEnv.toFrag Δ L)
  | _, _, _, _, _, _, .nil K => rfl
  | _, _, _, _, _, _, .cons hs hp => by
    simp only [Evm.inFragP, hs.accepts, hp.accepts]
end

end Solidity.Backend.CompilerTotalWide.Structural
