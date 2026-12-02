import Solidity.Backend.CompilerTotalWideStructuralCallsRecognition

/-! Grammar-only depth retargeting. The intrinsic source height is sufficient
for every inhabitant at any depth, with the same complete alias output. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
variable {C : Contract} {b n : Nat} {Γ Δ : Ctx} {K L : AliasEnv} {P : Prog C Γ Δ}

theorem MemoryCallsAtDepthSyntax.retarget (hs : MemoryCallsAtDepthSyntax b n K P L) :
    ∀ m, sourceCallHeight P ≤ m → MemoryCallsAtDepthSyntax b m K P L := by
  induction hs using MemoryCallsAtDepthSyntax.rec
    (motive_1 := fun _ Γ Δ K s L _ => ∀ m, sourceStatementCallHeight s ≤ m →
      match m with
      | 0 => FiniteMemoryStmtSyntax b K s L
      | m + 1 => MemoryCallsStmtSyntax b (m + 1) K s L)
  case finite =>
    rename_i hs m hm
    cases m with
    | zero => exact hs
    | succ m => exact .finite m hs
  case block =>
    rename_i hp ih m hm
    change sourceCallHeight _ ≤ m at hm
    have hb := ih m hm
    cases m with
    | zero => cases hb with | zero hb => exact .block hb
    | succ m => exact .block m hb
  case ite =>
    rename_i hc ht he iht ihe m hm
    change max (sourceCallHeight _) (sourceCallHeight _) ≤ m at hm
    have hl := iht m (Nat.le_trans (Nat.le_max_left _ _) hm)
    have hr := ihe m (Nat.le_trans (Nat.le_max_right _ _) hm)
    cases m with
    | zero => cases hl with | zero hl => cases hr with | zero hr => exact .ite hc hl hr
    | succ m => exact .ite m hc hl hr
  case none =>
    rename_i f args body hp ih m hm
    change sourceCallHeight body + 1 ≤ m at hm
    cases m with
    | zero => omega
    | succ m =>
      apply MemoryCallsStmtSyntax.none m f args body
      apply ih m
      rw [sourceCallHeight_expandNone]; omega
  case val =>
    rename_i f args p r res body hp ih m hm
    change sourceCallHeight body + 1 ≤ m at hm
    cases m with
    | zero => omega
    | succ m =>
      apply MemoryCallsStmtSyntax.val m f args p r res body
      apply ih m
      rw [sourceCallHeight_expandVal]; omega
  case mem =>
    rename_i f args R r hd hm body hp ih m bound
    change sourceCallHeight body + 1 ≤ m at bound
    cases m with
    | zero => omega
    | succ m =>
      apply MemoryCallsStmtSyntax.mem m f args R r hd hm body
      apply ih m
      rw [sourceCallHeight_expandMem]; omega
  case zero hp =>
    intro m hm
    cases m with
    | zero => exact .zero hp
    | succ m => exact hp.toCallsSucc
  case nil n K =>
    intro m hm
    cases m with
    | zero => exact .zero (.nil K)
    | succ m => exact .nil m K
  case cons n hs hp ihs ihp =>
    intro m hm
    change max (sourceStatementCallHeight _) (sourceCallHeight _) ≤ m at hm
    have hh := ihs m (Nat.le_trans (Nat.le_max_left _ _) hm)
    have ht := ihp m (Nat.le_trans (Nat.le_max_right _ _) hm)
    cases m with
    | zero => cases ht with | zero ht => exact .zero (.cons hh ht)
    | succ m => exact .cons m hh ht

theorem MemoryCallsAtDepthSyntax.atSourceHeight (hs : MemoryCallsAtDepthSyntax b n K P L) :
    MemoryCallsAtDepthSyntax b (sourceCallHeight P) K P L := hs.retarget _ (Nat.le_refl _)

/-- The exact frozen source-height domain loses no finite-depth inhabitant. -/
theorem memoryCallsProgSyntax_iff_anyDepth : MemoryCallsProgSyntax b K P L ↔
    (∃ n, MemoryCallsAtDepthSyntax b n K P L) ∧ Evm.Prog.pushes P = 0 := by
  constructor
  · rintro ⟨hs, hz⟩; exact ⟨⟨_, hs⟩, hz⟩
  · rintro ⟨⟨n, hs⟩, hz⟩; exact ⟨hs.atSourceHeight, hz⟩

end Solidity.Backend.CompilerTotalWide.Structural
