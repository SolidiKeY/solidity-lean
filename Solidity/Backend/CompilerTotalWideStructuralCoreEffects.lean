import Solidity.Backend.CompilerTotalWideStructuralAliasState

/-! Exact source effects, independent of successful executable recognition. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
variable {C : Contract}

mutual
theorem CoreStmtSyntax.effects : {Γ Δ : Ctx} → {K L : AliasEnv} →
    {s : Stmt C Γ Δ} → {e : CoreEffects} → CoreStmtSyntax K s L e →
    e.pushes = Evm.Stmt.pushes s ∧ e.pays = Evm.Stmt.pays s ∧ e.shrinks = Evm.Stmt.shrinks s
  | _, _, _, _, _, _, .ite _ ht he => by
    obtain ⟨tp, ty, ts⟩ := CoreProgSyntax.effects ht
    obtain ⟨ep, ey, es⟩ := CoreProgSyntax.effects he
    exact ⟨congr (congrArg Nat.add tp) ep, congr (congrArg Bool.or ty) ey,
      congr (congrArg Bool.or ts) es⟩
  | _, _, _, _, _, _, .block hb => CoreProgSyntax.effects hb
  | _, _, _, _, _, _, .call _ _ _ hb => CoreProgSyntax.effects hb
  | _, _, _, _, _, _, .loop _ _ hb _ => by
    obtain ⟨_, hy, hs⟩ := CoreProgSyntax.effects hb
    exact ⟨rfl, hy, hs⟩
  | _, _, _, _, _, _, .assign .. => ⟨rfl, rfl, rfl⟩
  | _, _, _, _, _, _, .rebind .. => ⟨rfl, rfl, rfl⟩
  | _, _, _, _, _, _, .assignLocal .. => ⟨rfl, rfl, rfl⟩
  | _, _, _, _, _, _, .declLocal .. => ⟨rfl, rfl, rfl⟩
  | _, _, _, _, _, _, .unset .. => ⟨rfl, rfl, rfl⟩
  | _, _, _, _, _, _, .bound .. => ⟨rfl, rfl, rfl⟩
  | _, _, _, _, _, _, .opAssign .. => ⟨rfl, rfl, rfl⟩
  | _, _, _, _, _, _, .incDec .. => ⟨rfl, rfl, rfl⟩
  | _, _, _, _, _, _, .assignIncDec .. => ⟨rfl, rfl, rfl⟩
  | _, _, _, _, _, _, .push .. => ⟨rfl, rfl, rfl⟩
  | _, _, _, _, _, _, .pop .. => ⟨rfl, rfl, rfl⟩
  | _, _, _, _, _, _, .transfer .. => ⟨rfl, rfl, rfl⟩
  | _, _, _, _, _, _, .delete .. => ⟨rfl, rfl, rfl⟩
  | _, _, _, _, _, _, .require .. => ⟨rfl, rfl, rfl⟩
  | _, _, _, _, _, _, .assert .. => ⟨rfl, rfl, rfl⟩
  | _, _, _, _, _, _, .revert .. => ⟨rfl, rfl, rfl⟩

theorem CoreProgSyntax.effects : {Γ Δ : Ctx} → {K L : AliasEnv} →
    {P : Prog C Γ Δ} → {e : CoreEffects} → CoreProgSyntax K P L e →
    e.pushes = Evm.Prog.pushes P ∧ e.pays = Evm.Prog.pays P ∧ e.shrinks = Evm.Prog.shrinks P
  | _, _, _, _, _, _, .nil _ => ⟨rfl, rfl, rfl⟩
  | _, _, _, _, _, _, .cons hs hp => by
    obtain ⟨sp, sy, ss⟩ := CoreStmtSyntax.effects hs
    obtain ⟨pp, py, ps⟩ := CoreProgSyntax.effects hp
    exact ⟨congr (congrArg Nat.add sp) pp, congr (congrArg Bool.or sy) py,
      congr (congrArg Bool.or ss) ps⟩
end

end Solidity.Backend.CompilerTotalWide.Structural
