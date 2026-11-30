import Solidity.Backend.CompilerTotalWideStructuralCoreOperands

/-! Exact auxiliary core selectors under arbitrary source alias knowledge. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
variable {C : Contract} {Γ : Ctx} {K : AliasEnv}

theorem CoreTargetSyntax.accepts {p : PrimTy} {l : OpLoc C Γ p}
    (h : CoreTargetSyntax K l) : Evm.opLocIn (AliasEnv.toFrag Γ K) l = true := by
  cases h with
  | «local» => rfl
  | root => rfl
  | field f hf fits hp =>
    exact (CoreLocSyntax.field f hf fits hp).accepts
  | index h => exact h.accepts

theorem coreTargetSyntax_of {p : PrimTy} (l : OpLoc C Γ p)
    (h : Evm.opLocIn (AliasEnv.toFrag Γ K) l = true) : CoreTargetSyntax K l := by
  cases l with
  | «local» i => exact .local i
  | root r hr => exact .root r hr
  | field b f hf =>
    have hs := coreLocSyntax_of (.field b f hf) h
    cases hs with | field _ _ fits hp => exact .field f hf fits hp
  | index it b i => exact .index (coreLocSyntax_of (.index it b (.simple i)) h)
  | mfield => cases h
  | mindex => cases h

theorem coreTargetSyntax_iff {p : PrimTy} (l : OpLoc C Γ p) :
    CoreTargetSyntax K l ↔ Evm.opLocIn (AliasEnv.toFrag Γ K) l = true :=
  ⟨CoreTargetSyntax.accepts, coreTargetSyntax_of l⟩

theorem CoreArgsSyntax.accepts : {ps : Ctx} → {args : Args C Γ ps} →
    CoreArgsSyntax K args → Evm.argsIn (AliasEnv.toFrag Γ K) args = true
  | _, _, .nil => rfl
  | _, _, .snoc _ _ ha hv => by
    simp only [Evm.argsIn, ha.accepts, hv.accepts, Bool.and_self]

theorem coreArgsSyntax_of : {ps : Ctx} → (args : Args C Γ ps) →
    Evm.argsIn (AliasEnv.toFrag Γ K) args = true → CoreArgsSyntax K args
  | _, .nil, _ => .nil
  | _, .snoc args p x v, h => by
    simp only [Evm.argsIn, Bool.and_eq_true] at h
    exact .snoc p x (coreArgsSyntax_of args h.1) (coreValSyntax_of v h.2)
  | _, .snocStorage .., h => by cases h
  | _, .snocMemory .., h => by cases h

theorem coreArgsSyntax_iff {ps : Ctx} (args : Args C Γ ps) :
    CoreArgsSyntax K args ↔ Evm.argsIn (AliasEnv.toFrag Γ K) args = true :=
  ⟨CoreArgsSyntax.accepts, coreArgsSyntax_of args⟩

theorem CoreBindingSyntax.accepts {R : RefTy} {q : SPath C Γ (.ref R)} {a : AliasLife}
    (h : CoreBindingSyntax K q a) : Evm.bindFl (AliasEnv.toFrag Γ K) q = some a.toFlag := by
  cases h with
  | stable hp => simp only [Evm.bindFl, hp.accepts, if_true, AliasLife.toFlag]
  | indexed hp hn =>
    have hn' : Evm.spathIn (AliasEnv.toFrag Γ K) true q ≠ true :=
      fun h => hn (corePathSyntax_of q h)
    simp only [Evm.bindFl, hn', if_false, hp.accepts, if_true, AliasLife.toFlag, Bool.false_eq_true]

theorem coreBindingSyntax_of {R : RefTy} (q : SPath C Γ (.ref R)) (a : AliasLife)
    (h : Evm.bindFl (AliasEnv.toFrag Γ K) q = some a.toFlag) : CoreBindingSyntax K q a := by
  unfold Evm.bindFl at h
  split at h
  next hf =>
    cases a with
    | stable => exact .stable (corePathSyntax_of q hf)
    | indexed => cases h
    | unreadable => cases h
  next hf =>
    split at h
    next hp =>
      cases a with
      | stable => cases h
      | indexed => exact .indexed (corePathSyntax_of q hp) (fun h => hf h.accepts)
      | unreadable => cases h
    next => cases h

theorem coreBindingSyntax_iff {R : RefTy} (q : SPath C Γ (.ref R)) (a : AliasLife) :
    CoreBindingSyntax K q a ↔ Evm.bindFl (AliasEnv.toFrag Γ K) q = some a.toFlag :=
  ⟨CoreBindingSyntax.accepts, coreBindingSyntax_of q a⟩

/-- Supported return selection preserves the supplied caller knowledge, after any
body-effect invalidation, including surplus entries. -/
theorem coreReturnSyntax_iff {rs Δ : Ctx} (ret : CallRet Γ rs Δ) (L : AliasEnv) :
    Evm.CallRetIn (AliasEnv.toFrag Γ K) ret = some (AliasEnv.toFrag Δ L) ↔
      CoreReturnSyntax ret ∧ L = K := by
  cases ret with
  | none =>
    constructor
    · intro h
      have he := congrArg AliasEnv.ofFrag (Option.some.inj h)
      have hk : K = L := by simpa only [AliasEnv.ofFrag_toFrag] using he
      exact ⟨.none, hk.symm⟩
    · rintro ⟨_, rfl⟩; rfl
  | val p r dst =>
    constructor
    · intro h
      have he := congrArg AliasEnv.ofFrag (Option.some.inj h)
      have hk : K = L := by simpa only [AliasEnv.ofFrag_toFrag] using he
      exact ⟨.val p r dst, hk.symm⟩
    · rintro ⟨_, rfl⟩; rfl
  | rets => constructor; (intro h; cases h); (rintro ⟨h, _⟩; cases h)
  | mem => constructor; (intro h; cases h); (rintro ⟨h, _⟩; cases h)
  | storage => constructor; (intro h; cases h); (rintro ⟨h, _⟩; cases h)

end Solidity.Backend.CompilerTotalWide.Structural
