import Solidity.Examples.Decision
import Solidity.Examples.DecisionGapBinderChecks

/-! Checks the positive ledger verdict and re-exports the preserved membership/coverage facts. -/

namespace Solidity.Examples.Decision

open Solidity.Decide

set_option Elab.async false

/-! A ledger read past a payment (M7, feature 25): the former counterexample
`gapLedgerWrite` refuted, its true variant proved, the balance a payment
leaves read; the coverage kernel-checked. -/

/-- A ledger entry of at least `1` is at least `0` after a payment of `1`. -/
theorem ledgerWriteOk_valid : Fml.Valid ledgerWriteOk := by
  intro σ v h
  change (some (decide (1 ≤ (Semantics.lookupBy v σ.net).getD 0)) : Option Bool) = some true at h
  have h : 1 ≤ (Semantics.lookupBy v σ.net).getD 0 := by
    simpa only [Option.some.injEq, decide_eq_true_eq] using h
  rintro σ' ⟨_, hs, hl⟩
  have hv : TEnv.get .here σ'.env = v := hl .here
  have hn : σ'.net = (σ.pay v 1).net := congrArg State.net hs
  change (some (decide (0 ≤ (Semantics.lookupBy (TEnv.get .here σ'.env) σ'.net).getD 0)) :
    Option Bool) = some true
  rw [hv, hn, State.pay]
  simp only [Option.some.injEq, decide_eq_true_eq]
  split
  · omega
  · rw [Semantics.lookupBy_setBy_self, Option.getD_some]; omega

/-- The verdict, from validity by `decideLeaf_proved_iff`: the interpreter
took 115 s to compute it (2026-12-23; finding F4 of `docs/audits/build-speed.md`). -/
theorem ledgerWriteOk_verdict : verdict ledgerWriteOk = "proved" := by
  have h : decideGoal ledgerWriteOk = .proved :=
    (if_neg Bool.false_ne_true).trans (ledgerWriteOk_iff.mpr ledgerWriteOk_valid)
  rw [verdict, h]

end Solidity.Examples.Decision
