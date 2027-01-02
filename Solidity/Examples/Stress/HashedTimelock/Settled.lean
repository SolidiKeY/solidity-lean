import Solidity.Examples.Stress.HashedTimelock.Claim
import Solidity.Examples.Stress.HashedTimelock.Runs

/-!
# Each swap is settled at most once

Over any sequence of successful calls of `claim`, `refund`, `setPaused` and
`setGuardian`, with any arguments, callers, times and values: an open swap stays
open or is settled by one call, `claim` by its recipient before the deadline or
`refund` by its sender from it on (`settled_by`), and a settled swap keeps its
status (`settled_stays`). Sender, recipient and deadline never change
(`terms_stay`). `SettledRuns.lean` has runs that do settle a swap.

What this leaves out: callbacks, since a run is deterministic and the payee of
`_release` does not call back in; `open`, which is not proved for `HashedTimelock`
(`AnyId.lean` proves of the changed contract that it needs a free id); that
the preimage matched; that the ether arrived (`Blockers.lean`); that a swap is
settled at all, which no call is obliged to do. Nor are the constructor and the views
`getSwap`, `isRefundable` and `hashOf` steps; `_release` is private and runs inside
`claim` and `refund`.
-/

namespace Solidity.Examples.Stress.HashedTimelock.Settled

local instance : InContract := ⟨HashedTimelock⟩
open Runs
open scoped Scoped

def claim : Call := prog cdlIn![uint id, uint p, bool b]{ [ claim(id, p); ] true } rfl

/-- `Status.Claimed`. -/
abbrev claimed : Option PrimTy.uint.Denote := some ⟨2, rfl⟩

/-- The deadline `d` is still ahead at `now`. -/
def Early (now : PrimTy.uint.Denote) (d : Option PrimTy.uint.Denote) : Prop :=
  ∃ t, d = some t ∧ now.1 < t.1

theorem early_or : ⊨ᶠ dl!{ ¬ block.timestamp >= find(storage, swaps[k].deadline) →
    block.timestamp < find(storage, swaps[k].deadline) } := by sol_auto

theorem early_of {s : Storage HashedTimelock} {tx : TTx} {k : PrimTy.uint.Denote}
    (h : ¬ holds ((look s tx).push (t := .val .uint) k)
      cdlIn![uint k]{ block.timestamp >= find(storage, swaps[k].deadline) }) :
    Early tx.timestamp (deadline s k) := by
  have h := early_or (look s tx) k h
  change Op2.denote _ (.binop .lt _) _ _ (some tx.timestamp) (deadline s k) = some true at h
  generalize deadline s k = d at h ⊢
  cases d with
  | none => cases h
  | some t => exact ⟨t, rfl, of_decide_eq_true (p := _ < t.1) (Option.some.inj h)⟩

/-- A run of `claim` keeps the transaction and `id`. Its hash call writes the
bytes it allocates, so this is `Prog.run_frameW`. -/
theorem claim_kept {σ : State HashedTimelock Params} {o : Out HashedTimelock σ.H Params}
    (hr : claim.run σ = .ok o) : o.st.tx = σ.tx ∧ o.st.env.2.2.1 = σ.env.2.2.1 := by
  obtain ⟨hg, ha, -, -⟩ := Prog.run_frameW (μ := .nonpayable) claim (by decide +kernel) 0 σ.H.length
    hr (Nat.le_refl _) (TEnv.Own.memFree rfl _) (Heap.ownAbove_length _)
  exact ⟨hg.tx, ha _ (Idx.there (.there .here)) (Nat.zero_le _) (by decide +kernel)⟩

/-- **`claim` settles at most the swap it names**: any swap `k` keeps its
status, or is the one named and goes from `Open` to `Claimed` in a call by its recipient, its
deadline not reached. The terms of every swap stay. -/
theorem claim_run {σ : State HashedTimelock Params} {o : Out HashedTimelock σ.H Params}
    (hr : claim.run σ = .ok o) (k : PrimTy.uint.Denote) :
    terms o.st.storage k = terms σ.storage k ∧ (status o.st.storage k = status σ.storage k ∨
      (k = σ.env.2.2.1 ∧ status σ.storage k = opened ∧ status o.st.storage k = claimed ∧
        some σ.tx.msgSender = recipient σ.storage k ∧
        Early σ.tx.timestamp (deadline σ.storage k))) := by
  rw [← (claim_kept hr).1, ← (claim_kept hr).2]
  refine ⟨terms_eq (box_run Claim.claim_terms rfl hr k), ?_⟩
  have h := box_run Claim.claim_step rfl hr
  by_cases hk : k = o.st.env.2.2.1
  · subst hk
    exact .inr ⟨rfl, (holds_eq ..).1 h.1, (holds_eq ..).1 h.2.1, (holds_eq ..).1 h.2.2.1,
      early_of h.2.2.2⟩
  · exact .inl ((holds_eq ..).1 (box_run Claim.claim_frame rfl hr k
      fun e => hk (Option.some.inj ((holds_eq ..).1 e))))

/-- One successful call from storage `s` to storage `t`, by `who` at the time
`now`; the ledger, the memory and the value are any. -/
inductive Step (s t : Storage HashedTimelock) (who now : PrimTy.uint.Denote) : Prop where
  | call (P : Call) (listed : P ∈ [claim, refund, setPaused, setGuardian])
      (σ : State HashedTimelock Params) (o : Out HashedTimelock σ.H Params)
      (from_ : σ.storage = s) (run : P.run σ = .ok o) (to_ : o.st.storage = t)
      (by_ : σ.tx.msgSender = who) (at_ : σ.tx.timestamp = now)

/-- The call by `who` at `now` settles the swap `k`, open in `s`, in `t`. -/
def Settles (s t : Storage HashedTimelock) (who now k : PrimTy.uint.Denote) : Prop :=
  status s k = opened ∧
    (status t k = claimed ∧ some who = recipient s k ∧ Early now (deadline s k) ∨
      status t k = refunded ∧ some who = sender s k ∧ Late now (deadline s k))

variable {s t : Storage HashedTimelock} {who now k : PrimTy.uint.Denote}

/-- What a step does to the swap `k`. -/
theorem Step.swap (h : Step s t who now) (k : PrimTy.uint.Denote) :
    terms t k = terms s k ∧ (status t k = status s k ∨ Settles s t who now k) := by
  obtain ⟨P, listed, σ, o, rfl, run, rfl, rfl, rfl⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  rcases listed with rfl | rfl | rfl | rfl
  · exact (claim_run run k).imp_right (·.imp_right fun h => ⟨h.2.1, .inl h.2.2⟩)
  · exact (refund_run run k).imp_right (·.imp_right fun h => ⟨h.2.1, .inr h.2.2⟩)
  · exact (setPaused_run run k).imp_right .inl
  · exact (setGuardian_run run k).imp_right .inl

/-- Any number of steps. -/
inductive Steps : Storage HashedTimelock → Storage HashedTimelock → Prop where
  | nil (s) : Steps s s
  | cons {s t u who now} (step : Step s t who now) (rest : Steps t u) : Steps s u

/-- **Sender, recipient and deadline of a swap are fixed.** -/
theorem terms_stay (path : Steps s t) : terms t k = terms s k := by
  induction path with
  | nil => rfl
  | cons step _ ih => exact ih.trans (step.swap k).1

/-- **A swap that is not open keeps its status**: once claimed it is never
refunded, once refunded never claimed. -/
theorem settled_stays (path : Steps s t) (h : status s k ≠ opened) :
    status t k = status s k := by
  induction path with
  | nil => rfl
  | cons step _ ih =>
    have hs := (step.swap k).2.resolve_right fun hr => h hr.1
    exact (ih (hs ▸ h)).trans hs

/-- **An open swap is settled by one call**: it is open at the end, or one step
on the way settles it. After that step `settled_stays` applies, so there is no
second one. By `terms_stay` the parties and the deadline are those of `s`. -/
theorem settled_by (path : Steps s t) (h : status s k = opened) : status t k = opened ∨
    ∃ u v who now, Steps s u ∧ Step u v who now ∧ Steps v t ∧ Settles u v who now k ∧
      status t k = status v k := by
  induction path with
  | nil => exact .inl h
  | @cons a b c who now step rest ih =>
    rcases (step.swap k).2 with hs | hs
    · exact (ih (hs.trans h)).imp_right fun ⟨u, v, w, n, p, q⟩ => ⟨u, v, w, n, .cons step p, q⟩
    · refine .inr ⟨a, b, who, now, .nil a, step, rest, hs, settled_stays rest ?_⟩
      rcases hs.2 with hs | hs <;> rw [hs.1] <;> decide

/-- info: 'Solidity.Examples.Stress.HashedTimelock.Settled.settled_by' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms settled_by

end Solidity.Examples.Stress.HashedTimelock.Settled
