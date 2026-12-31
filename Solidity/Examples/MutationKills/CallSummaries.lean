import Solidity.Automation.SummaryCache
import Solidity.Automation.SummaryContracts
import Solidity.Calculus.CallSummary
import Solidity.Calculus.Lands

/-!
# Mutation kills: call summaries and their cache

Each theorem or `#guard` states a property of a definition of
`Automation/SummaryCache.lean`, `Automation/SummaryContracts.lean` or
`Calculus/CallSummary.lean` that fails under a one-change mutant of that definition,
although the modules tried that use the definition still checked under it (mutation run
of the protocol in `docs/audits/direction-tools/mutation-run/`). The docstrings name the
mutant; checks marked as controls fail under none that was tried. The soundness theorems
over these definitions still checked under every one of them: the gaps are in
completeness, reuse, defaults and reporting, not soundness.
-/

namespace Solidity.Examples.MutationKills.CallSummaries

open Solidity.Automation.Summary

/-! ## The verdict cache -/

section Cache

variable {valid : Key → Prop}

/-- An empty cache buckets by the hash of the whole key.
Mutant: the default fingerprint leaves the dependencies out. -/
theorem fingerprint_default : ({} : Cache valid).fingerprint = hash := rfl

private def key : Key := ⟨"f", "ensures r == 1", "layout-v1", ["g"]⟩

-- The context of a key enters its hash.  Mutant: the hash leaves it out.
#guard hash key != hash { key with context := "layout-v2" }
-- Controls: so do the other fields.
#guard hash key != hash { key with function := "h" }
#guard hash key != hash { key with specification := "ensures r == 2" }
#guard hash key != hash { key with dependencies := ["h"] }

/-- A batch reports the first key's own verdict first, then the other keys' in order.
Mutants: the verdicts in reverse order; every verdict reported unknown. -/
theorem checkAll_cons (cache : Cache valid)
    (verify : (key : Key) → Option (Verdict valid key)) (key : Key) (keys : List Key) :
    (cache.checkAll verify (key :: keys)).1 =
      (cache.check key verify).1.map (fun v => ⟨key, v⟩) ::
        ((cache.check key verify).2.1.checkAll verify keys).1 := rfl

/-- A batch returns the cache left by checking every key in turn, which a later batch can
start from (what a check then reuses is `Cache.check`'s rule, not stated here).
Mutant: it returns the cache left by the first key. -/
theorem checkAll_cache (cache : Cache valid)
    (verify : (key : Key) → Option (Verdict valid key)) (keys : List Key) :
    (cache.checkAll verify keys).2.1 = keys.foldl (fun c k => (c.check k verify).2.1) cache := by
  induction keys generalizing cache with
  | nil => rfl
  | cons key keys ih => exact ih _

end Cache

/-! ## Typed specifications -/

variable {C : Contract}

/-- A specification that names no modality is a box one.  Mutant: a diamond one. -/
theorem modality_default {ps rs Γf : Ctx} (body : Prog C (rs ++ ps) Γf)
    (requires : Fml C ps) (ensures : Fml C (rs ++ (Olds ++ ps))) :
    ({ body, requires, ensures } : Specification C ps rs Γf).modality = .box := rfl

/-! ## The symbolic run -/

/-- Only `&&` and `||` may skip their second operand.  Mutant: `/` may too. -/
theorem lazyB_iff (op : BinOp) : op.lazyB = true ↔ op = .and ∨ op = .or := by
  cases op <;> decide

/-- A local always returns, so a copy of it owes nothing.  Mutant: it may revert. -/
theorem alwaysB_pvV {Γ : Ctx} {p : PrimTy} (i : Idx Γ (.val p)) :
    (Tm.pvV i : Tm C Γ (.val p)).alwaysB = true := rfl

/-- The summary's gate refuses exactly the ternary symbols that push.
Mutant: it refuses every ternary symbol. -/
theorem noPushB_eq_pushFree {a b c s : Srt} (o : Op3 C a b c s) : o.noPushB = o.pushFree := by
  cases o <;> rfl

end Solidity.Examples.MutationKills.CallSummaries

/-- info: 'Solidity.Examples.MutationKills.CallSummaries.fingerprint_default' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.CallSummaries.fingerprint_default
/-- info: 'Solidity.Examples.MutationKills.CallSummaries.checkAll_cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.CallSummaries.checkAll_cons
/-- info: 'Solidity.Examples.MutationKills.CallSummaries.checkAll_cache' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.CallSummaries.checkAll_cache
/-- info: 'Solidity.Examples.MutationKills.CallSummaries.modality_default' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.CallSummaries.modality_default
/-- info: 'Solidity.Examples.MutationKills.CallSummaries.lazyB_iff' does not depend on any axioms -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.CallSummaries.lazyB_iff
/-- info: 'Solidity.Examples.MutationKills.CallSummaries.alwaysB_pvV' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.CallSummaries.alwaysB_pvV
/-- info: 'Solidity.Examples.MutationKills.CallSummaries.noPushB_eq_pushFree' depends on axioms: [propext] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.CallSummaries.noPushB_eq_pushFree
