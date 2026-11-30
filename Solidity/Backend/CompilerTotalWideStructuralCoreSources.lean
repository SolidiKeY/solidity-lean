import Solidity.Backend.CompilerTotalWideStructuralCoreOperands

/-! Exact storage assignment and push admission from independent source syntax. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
variable {C : Contract} {Γ : Ctx} {K : AliasEnv}

private theorem leavesFit_iff (T : Ty) :
    Evm.leavesFit T = true ↔ ∀ o ∈ Evm.leaves T, o < Evm.W := by
  simp only [Evm.leavesFit, List.all_eq_true, decide_eq_true_eq]

theorem coreAssignSyntax_iff {T : Ty} (v : Src C Γ T) (l : Loc C Γ T) :
    (CoreLocSyntax K false l ∧ CoreSourceSyntax K v) ↔
      Evm.assignIn (AliasEnv.toFrag Γ K) v l = true := by
  cases v with
  | val v =>
    simp only [Evm.assignIn, Bool.and_eq_true]
    constructor
    · rintro ⟨hl, hv⟩
      cases hv with | val hv => exact ⟨hl.accepts, hv.accepts⟩
    · rintro ⟨hl, hv⟩
      exact ⟨coreLocSyntax_of l hl, .val (coreValSyntax_of v hv)⟩
  | copy q hm =>
    simp only [Evm.assignIn, Bool.and_eq_true, leavesFit_iff]
    constructor
    · rintro ⟨hl, hv⟩
      cases hv with | copy _ hs fits hq => exact ⟨⟨⟨hs, fits⟩, hq.accepts⟩, hl.accepts⟩
    · rintro ⟨⟨⟨hs, fits⟩, hq⟩, hl⟩
      exact ⟨coreLocSyntax_of l hl, .copy hm hs fits (corePathSyntax_of q hq)⟩
  | copyMem => constructor; (rintro ⟨_, h⟩; cases h); (intro h; cases h)
  | fixedCopy => constructor; (rintro ⟨_, h⟩; cases h); (intro h; cases h)
  | fixedCopyMem => constructor; (rintro ⟨_, h⟩; cases h); (intro h; cases h)

theorem corePushSyntax_iff {T : Ty} (v : Option (Src C Γ T)) (q : SPath C Γ (.array T)) :
    (CorePathSyntax K false q ∧ CorePushSyntax K v) ↔
      Evm.pushIn (AliasEnv.toFrag Γ K) v q = true := by
  cases v with
  | none =>
    cases T with
    | prim p =>
      constructor
      · rintro ⟨hq, _⟩
        exact hq.accepts
      · intro h
        exact ⟨corePathSyntax_of q h, .empty p⟩
    | ref R => constructor; (rintro ⟨_, h⟩; cases h); (intro h; cases h)
  | some v =>
    cases v with
    | val v =>
      simp only [Evm.pushIn, Bool.and_eq_true]
      constructor
      · rintro ⟨hq, hv⟩
        cases hv with | value hv => cases hv with | val hv => exact ⟨hq.accepts, hv.accepts⟩
      · rintro ⟨hq, hv⟩
        exact ⟨corePathSyntax_of q hq, .value (.val (coreValSyntax_of v hv))⟩
    | copy src hm =>
      simp only [Evm.pushIn, Bool.and_eq_true, leavesFit_iff]
      constructor
      · rintro ⟨hq, hv⟩
        cases hv with | value hv => cases hv with | copy _ hs fits hp =>
          exact ⟨⟨⟨hs, fits⟩, hq.accepts⟩, hp.accepts⟩
      · rintro ⟨⟨⟨hs, fits⟩, hq⟩, hp⟩
        exact ⟨corePathSyntax_of q hq, .value (.copy hm hs fits (corePathSyntax_of src hp))⟩
    | copyMem =>
      constructor; (rintro ⟨_, h⟩; cases h with | value h => cases h); (intro h; cases h)
    | fixedCopy =>
      constructor; (rintro ⟨_, h⟩; cases h with | value h => cases h); (intro h; cases h)
    | fixedCopyMem =>
      constructor; (rintro ⟨_, h⟩; cases h with | value h => cases h); (intro h; cases h)

end Solidity.Backend.CompilerTotalWide.Structural
