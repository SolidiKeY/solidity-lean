import Solidity.Goals.LabelledOld
import Solidity.Calculus.LabelledOld.Entry
import Solidity.Calculus.LabelledOld.Paths
import Solidity.Examples.LabelledOld.Loop

/-! Proof of the labelled old state goal. -/

namespace Solidity.Examples.Goals.LabelledOld

open Solidity.LabelledOld Solidity.Examples.LabelledOld

/-- What a two-state predicate since a label reads after `label L; P`: the
label's storage and ledger, whatever `P` wrote. -/
theorem since_label {C : Contract} {Γ Γ' : Ctx} (L : Name) (P : Prog C Γ Γ') (φ : TwoState C Γ')
    (σ : State C Γ) (h : History C) (t : Config C Γ')
    (hr : (Labelled.label L (.code P .nil)).run (σ, h) = .ok t) :
    (φ.since (.named L)).Holds t ↔ holds (t.1.withEnv (TEnv.olds σ.net σ.storage t.1.env)) φ := by
  change Except.bind (Prog.runSt σ P) _ = _ at hr
  cases hP : Prog.runSt σ P with
  | error => rw [hP] at hr; cases hr
  | ok τ =>
    rw [hP] at hr
    cases hr
    have hc : recall (h.capture (.named L) σ) τ [.named L] =
        some (τ.withEnv (TEnv.olds σ.net σ.storage τ.env)) := by
      simp only [recall, History.capture, if_true, Option.bind_some, Option.map_some]
    exact ⟨fun ⟨_, e, hx⟩ => Option.some.inj (hc.symm.trans e) ▸ hx, fun hx => ⟨_, hc, hx⟩⟩

/-- Labelled old states: capture, lookup, erasure, the entry label, refusal,
soundness, and a loop related to the state before it. -/
theorem labelled_old : Solidity.Goals.labelledOld :=
  ⟨fun _ _ _ => ⟨if_pos rfl, fun _ hM => if_neg hM⟩,
    holds_snapAt,
    since_label,
    Labelled.run_erase,
    snapAt_entry,
    fun _ _ _ _ _ m h => funContract_iff_entry h m,
    fun req _ _ h => Labelled.obligation_refused h req,
    fun _ _ _ _ h hφ => Labelled.correct_of_obligation h hφ,
    ⟨⟨_, Grow.obligation_eq, Grow.obligation_valid⟩, Grow.correct⟩,
    rfl, rfl, _, rfl⟩

/--
info: proved Solidity.Goals.labelledOld ← Solidity.Examples.Goals.LabelledOld.labelled_old plan dv6-labelled-old
-/
#guard_msgs in
#roadmap_goal Solidity.Goals.labelledOld

/--
info: 'Solidity.Examples.Goals.LabelledOld.labelled_old' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms labelled_old

end Solidity.Examples.Goals.LabelledOld
