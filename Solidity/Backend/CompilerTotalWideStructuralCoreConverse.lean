import Solidity.Backend.CompilerTotalWideStructuralCoreRecognition

/-! Successful core recognition reconstructs the independent source derivation. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
variable {C : Contract}

mutual
theorem coreStmtSyntax_of : {Γ Δ : Ctx} → (K : AliasEnv) → (s : Stmt C Γ Δ) →
    (F : Evm.Frag Δ) → Evm.inFrag (AliasEnv.toFrag Γ K) s = some F →
    ∃ e, CoreStmtSyntax K s (AliasEnv.ofFrag F) e
  | _, _, K, .assign l v, F, h => by
    obtain ⟨hv, rfl⟩ := Evm.Frag.guard_some h
    rw [AliasEnv.ofFrag_toFrag]
    obtain ⟨hl, hv⟩ := (coreAssignSyntax_iff v l).mpr hv
    exact ⟨_, .assign hl hv⟩
  | _, _, K, .assignLocal i v, F, h => by
    obtain ⟨hv, rfl⟩ := Evm.Frag.guard_some h
    rw [AliasEnv.ofFrag_toFrag]
    exact ⟨_, .assignLocal i (coreValSyntax_of v hv)⟩
  | _, _, K, .opAssign op hop hp l v, F, h => by
    obtain ⟨hv, rfl⟩ := Evm.Frag.guard_some h
    rw [AliasEnv.ofFrag_toFrag]
    simp only [Bool.and_eq_true] at hv
    obtain ⟨hl, hv⟩ := hv
    exact ⟨_, .opAssign op hop hp (coreTargetSyntax_of l hl) (coreValSyntax_of v hv)⟩
  | _, _, K, .incDec op hp l, F, h => by
    obtain ⟨hl, rfl⟩ := Evm.Frag.guard_some h
    rw [AliasEnv.ofFrag_toFrag]
    exact ⟨_, .incDec op hp (coreTargetSyntax_of l hl)⟩
  | _, _, K, .assignIncDec i op hp l hs, F, h => by
    obtain ⟨hl, rfl⟩ := Evm.Frag.guard_some h
    rw [AliasEnv.ofFrag_toFrag]
    exact ⟨_, .assignIncDec i op hp hs (coreTargetSyntax_of l hl)⟩
  | _, _, K, .push q v hd, F, h => by
    obtain ⟨hv, rfl⟩ := Evm.Frag.guard_some h
    rw [AliasEnv.ofFrag_toFrag]
    obtain ⟨hq, hv⟩ := (corePushSyntax_iff v q).mpr hv
    exact ⟨_, .push hd hq hv⟩
  | Γ, _, K, .pop q, F, h => by
    obtain ⟨hq, rfl⟩ := Evm.Frag.guard_some h
    rw [← show AliasEnv.toFrag Γ (K.after true) = (AliasEnv.toFrag Γ K).dropFragile from
      AliasEnv.toFrag_after Γ K true, AliasEnv.ofFrag_toFrag]
    exact ⟨_, .pop (corePathSyntax_of q hq)⟩
  | _, _, K, .transfer r a, F, h => by
    obtain ⟨hv, rfl⟩ := Evm.Frag.guard_some h
    rw [AliasEnv.ofFrag_toFrag]
    simp only [Bool.and_eq_true] at hv
    obtain ⟨hr, ha⟩ := hv
    exact ⟨_, .transfer (coreValSyntax_of r hr) (coreValSyntax_of a ha)⟩
  | Γ, _, K, .delete l, F, h => by
    obtain ⟨hv, rfl⟩ := Evm.Frag.guard_some h
    rw [← show AliasEnv.toFrag Γ (K.after true) = (AliasEnv.toFrag Γ K).dropFragile from
      AliasEnv.toFrag_after Γ K true, AliasEnv.ofFrag_toFrag]
    simp only [Bool.and_eq_true] at hv
    obtain ⟨hf, hl⟩ := hv
    exact ⟨_, .delete (Evm.leavesFit_mem hf) (coreLocSyntax_of l hl)⟩
  | _, _, K, .require c, F, h => by
    obtain ⟨hc, rfl⟩ := Evm.Frag.guard_some h
    rw [AliasEnv.ofFrag_toFrag]
    exact ⟨_, .require (coreValSyntax_of c hc)⟩
  | _, _, K, .assert c, F, h => by
    obtain ⟨hc, rfl⟩ := Evm.Frag.guard_some h
    rw [AliasEnv.ofFrag_toFrag]
    exact ⟨_, .assert (coreValSyntax_of c hc)⟩
  | _, _, K, .revert, F, h => by
    cases h
    exact ⟨_, by simpa only [AliasEnv.ofFrag_toFrag] using CoreStmtSyntax.revert K⟩
  | Γ, _, K, .declLocal p x v, F, h => by
    obtain ⟨hv, rfl⟩ := Evm.Frag.guard_some h
    have ht := AliasEnv.toFrag_push Γ K (.val p) .stable
    simp only [AliasLife.toFlag] at ht
    rw [← ht, AliasEnv.ofFrag_toFrag]
    refine ⟨_, .declLocal p x v ?_⟩
    intro e he
    exact coreValSyntax_of e ((Option.all_eq_true _ _).mp hv e he)
  | Γ, _, K, .rebind i (.path q), F, h => by
    obtain ⟨f, hf, he⟩ := Option.map_eq_some_iff.mp h
    have hb := (coreBindingSyntax_iff q (AliasLife.ofFlag f)).mpr (by
      simpa only [AliasLife.toFlag_ofFlag] using hf)
    subst F
    rw [← AliasLife.toFlag_ofFlag f, ← AliasEnv.toFrag_set, AliasEnv.ofFrag_toFrag]
    exact ⟨_, .rebind i hb⟩
  | _, _, _, .rebind _ (.push ..), _, h => by cases h
  | Γ, _, K, .declStorage R x none, F, h => by
    cases h
    have ht := AliasEnv.toFrag_push Γ K (.alias R) .unreadable
    simp only [AliasLife.toFlag] at ht
    rw [← ht, AliasEnv.ofFrag_toFrag]
    exact ⟨_, .unset R x⟩
  | Γ, _, K, .declStorage R x (some (.path q)), F, h => by
    obtain ⟨f, hf, he⟩ := Option.map_eq_some_iff.mp h
    have hb := (coreBindingSyntax_iff q (AliasLife.ofFlag f)).mpr (by
      simpa only [AliasLife.toFlag_ofFlag] using hf)
    subst F
    rw [← AliasLife.toFlag_ofFlag f, ← AliasEnv.toFrag_push, AliasEnv.ofFrag_toFrag]
    exact ⟨_, .bound R x hb⟩
  | _, _, _, .declStorage _ _ (some (.push ..)), _, h => by cases h
  | Γ, _, K, .block body, F, h => by
    obtain ⟨G, hg, he⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨e, hb⟩ := coreProgSyntax_of K body G hg
    subst F
    rw [← AliasEnv.toFrag_ofFrag G, ← AliasEnv.toFrag_restrict, AliasEnv.ofFrag_toFrag]
    exact ⟨_, .block hb⟩
  | Γ, _, K, .ite c t e, F, h => by
    simp only [Evm.inFrag] at h
    split at h
    next hc =>
      cases ht : Evm.inFragP (AliasEnv.toFrag Γ K) t with
      | none => simp only [ht] at h; cases h
      | some Ft =>
        cases he : Evm.inFragP (AliasEnv.toFrag Γ K) e with
        | none => simp only [ht, he] at h; cases h
        | some Fe =>
          obtain ⟨et, hts⟩ := coreProgSyntax_of K t Ft ht
          obtain ⟨ee, hes⟩ := coreProgSyntax_of K e Fe he
          simp only [ht, he, Option.some.injEq] at h
          subst F
          rw [← AliasEnv.toFrag_ofFrag Ft, ← AliasEnv.toFrag_ofFrag Fe,
            ← AliasEnv.toFrag_restrict, ← AliasEnv.toFrag_restrict,
            ← AliasEnv.toFrag_meet, AliasEnv.ofFrag_toFrag]
          exact ⟨_, .ite (coreValSyntax_of c hc) hts hes⟩
    next => cases h
  | Γ, _, K, @Stmt.call _ _ _ ps rs _ f args ret body, F, h => by
    simp only [Evm.inFrag] at h
    split at h
    next ha =>
      cases hb : Evm.inFragP (Evm.Frag.init _) body with
      | none => simp only [hb] at h; cases h
      | some G =>
        obtain ⟨e, hs⟩ := coreProgSyntax_of (AliasEnv.initial (rs ++ ps)) body G (by
          simpa only [AliasEnv.toFrag_initial] using hb)
        simp only [hb, Evm.Frag.after, ← AliasEnv.toFrag_after] at h
        rw [← AliasEnv.toFrag_ofFrag F] at h
        obtain ⟨hr, he⟩ := (coreReturnSyntax_iff ret (AliasEnv.ofFrag F)).mp h
        rw [he, ← hs.effects.2.2]
        exact ⟨_, .call f (coreArgsSyntax_of args ha) hr hs⟩
    next => cases h
  | Γ, _, K, .loop ann c body, F, h => by
    simp only [Evm.inFrag] at h
    split at h
    next guards =>
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at guards
      obtain ⟨⟨⟨hc, hp⟩, hy⟩, hsh⟩ := guards
      cases hb : Evm.inFragP (AliasEnv.toFrag Γ K) body with
      | none => simp only [hb] at h; cases h
      | some G =>
        obtain ⟨e, hs⟩ := coreProgSyntax_of K body G hb
        have hz : e = CoreEffects.zero := by
          obtain ⟨ep, ey, es⟩ := hs.effects
          cases e
          simp only [hp, hy, hsh] at ep ey es
          cases ep; cases ey; cases es; rfl
        cases hz
        simp only [hb] at h
        split at h
        next restore =>
          have hf : G.restrict Γ = AliasEnv.toFrag Γ K :=
            congrArg (fun xs => (⟨xs⟩ : Evm.Frag Γ)) restore
          rw [← AliasEnv.toFrag_ofFrag G, ← AliasEnv.toFrag_restrict] at hf
          have hk := congrArg AliasEnv.ofFrag hf
          simp only [AliasEnv.ofFrag_toFrag] at hk
          cases h
          rw [AliasEnv.ofFrag_toFrag]
          exact ⟨_, .loop ann (coreValSyntax_of c hc) hs hk⟩
        next => cases h
    next => cases h
  | _, _, _, .assignLocalPush .., _, h
  | _, _, _, .send .., _, h
  | _, _, _, .declMem .., _, h
  | _, _, _, .rebindMem .., _, h
  | _, _, _, .assignFromMem .., _, h
  | _, _, _, .assignMem .., _, h
  | _, _, _, .deleteMem .., _, h
  | _, _, _, .assignNew .., _, h
  | _, _, _, .tryCall .., _, h
  | _, _, _, .revertData .., _, h
  | _, _, _, .catchData .., _, h
  | _, _, _, .pushOpAssign .., _, h
  | _, _, _, .pushIncDec .., _, h
  | _, _, _, .callReceiver .., _, h
  | _, _, _, .callReceiverPush .., _, h
  | _, _, _, .callRec .., _, h
  | _, _, _, .assumeFalse, _, h => by cases h

theorem coreProgSyntax_of : {Γ Δ : Ctx} → (K : AliasEnv) → (P : Prog C Γ Δ) →
    (F : Evm.Frag Δ) → Evm.inFragP (AliasEnv.toFrag Γ K) P = some F →
    ∃ e, CoreProgSyntax K P (AliasEnv.ofFrag F) e
  | _, _, K, .nil, F, h => by
    cases h
    rw [AliasEnv.ofFrag_toFrag]
    exact ⟨_, .nil K⟩
  | Γ, _, K, .cons s P, F, h => by
    cases hs : Evm.inFrag (AliasEnv.toFrag Γ K) s with
    | none => simp only [Evm.inFragP, hs] at h; cases h
    | some G =>
      obtain ⟨es, hss⟩ := coreStmtSyntax_of K s G hs
      simp only [Evm.inFragP, hs] at h
      obtain ⟨ep, hps⟩ := coreProgSyntax_of (AliasEnv.ofFrag G) P F (by
        simpa only [AliasEnv.toFrag_ofFrag] using h)
      exact ⟨_, .cons hss hps⟩
end

/-- Both recognition directions agree on the complete output knowledge list. -/
theorem coreStmtSyntax_iff {Γ Δ : Ctx} (K L : AliasEnv) (s : Stmt C Γ Δ) :
    (∃ e, CoreStmtSyntax K s L e) ↔
      Evm.inFrag (AliasEnv.toFrag Γ K) s = some (AliasEnv.toFrag Δ L) := by
  constructor
  · rintro ⟨e, h⟩; exact h.accepts
  · intro h
    simpa only [AliasEnv.ofFrag_toFrag] using coreStmtSyntax_of K s (AliasEnv.toFrag Δ L) h

theorem coreProgSyntax_iff {Γ Δ : Ctx} (K L : AliasEnv) (P : Prog C Γ Δ) :
    (∃ e, CoreProgSyntax K P L e) ↔
      Evm.inFragP (AliasEnv.toFrag Γ K) P = some (AliasEnv.toFrag Δ L) := by
  constructor
  · rintro ⟨e, h⟩; exact h.accepts
  · intro h
    simpa only [AliasEnv.ofFrag_toFrag] using coreProgSyntax_of K P (AliasEnv.toFrag Δ L) h

end Solidity.Backend.CompilerTotalWide.Structural
