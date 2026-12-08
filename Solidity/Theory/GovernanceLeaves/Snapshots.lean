import Solidity.Theory.Typed.Leaves
import Solidity.Calculus.Lands

/-!
# Snapshot leaves for indexed storage and payment

These laws concern the existing intrinsic state operations. Successful storage
writes remain explicit hypotheses; payment funding and recipient acceptance
are checked by the operational caller, not asserted by these leaves.
-/
namespace Solidity.GovernanceLeaves
open Semantics
variable {C : Contract} {Γ : Ctx}

/-- Read a saved value using the snapshot's equal numeric index. -/
theorem find_saved_snapshot_index {R : RefTy} {V : Ty}
    {before after : Storage C} (r : SRef C (.ref R))
    (it : IndexTy R .uint V) (current captured : PrimTy.uint.Denote)
    (same : current.val = captured.val) (v : SVal V)
    (saved : before.save (r.index it current) v = some after) :
    after.find (r.index it captured) = some v := by
  have equal : current = captured := Subtype.ext same
  subst captured
  exact Storage.find_save_same saved

/-- Clearing a slot and restoring its captured value restores every storage
observation, including frames outside the slot. Map representation equality
is deliberately not needed. -/
theorem restore_snapshot_observations {U : Ty} {before cleared restored : Storage C}
    {r : SRef C U} {old temporary : SVal U}
    (read : before.find r = some old)
    (clear : before.save r temporary = some cleared)
    (restore : cleared.save r old = some restored) : restored.obs = before.obs := by
  rw [Storage.obs_save restore, Storage.obs_save clear, Obs.save_save_same]
  have snapshot : before.obs.find (.ref r) = old.obs := by
    rw [Storage.obs_find, read]
    rfl
  rw [← snapshot, Obs.save_find]

/-- A payment leaves the captured ledger local intact, even for self-payment. -/
theorem pay_preserves_oldNet (σ : State C Γ) (recipient : PrimTy.uint.Denote)
    (amount : Int) (snapshot : Idx Γ .oldNet) :
    (σ.pay recipient amount).locV .oldNet snapshot = σ.locV .oldNet snapshot := rfl

/-- Exact debit against the captured ledger when it is the pre-payment ledger.
The self-payment branch is retained; no success or callback claim is made. -/
theorem pay_snapshot_debit (σ : State C Γ) (recipient : PrimTy.uint.Denote)
    (amount : Int) (snapshot : Idx Γ .oldNet)
    (captured : σ.locV .oldNet snapshot = σ.net) :
    (lookupBy recipient (σ.pay recipient amount).net).getD 0 =
      (lookupBy recipient ((σ.pay recipient amount).locV .oldNet snapshot)).getD 0 -
        (if recipient.val = σ.tx.selfAddress.val then 0 else amount) := by
  rw [pay_preserves_oldNet, captured]
  by_cases self : recipient.val = σ.tx.selfAddress.val
  · simp only [State.pay, if_pos self, Int.sub_zero]
  · simp only [State.pay, if_neg self, lookupBy_setBy_self, Option.getD_some]

/-- Writing the same value at two mapping keys preserves both reads even
when the keys alias. No distinct-key premise is required. -/
theorem mapping_same_value_reads {L : Ty → Type} [ObsLoc L] {K : PrimTy} {V : Ty}
    (before : Obs L) (mapping : L (.ref (.mapping K V)))
    (first second : K.Denote) (value : TVal V) :
    let firstRef := ObsLoc.app mapping (.key first .nil)
    let secondRef := ObsLoc.app mapping (.key second .nil)
    let after := (before.save firstRef value).save secondRef value
    after.find firstRef = value ∧ after.find secondRef = value := by
  dsimp only
  constructor
  · by_cases alias : second = first
    · subst second
      exact Obs.find_save_same _ _ _
    · rw [Obs.find_save_frame _ _ _ _ (by
        intro W tail
        simp only [ObsLoc.app_app, ObsLoc.strip?_app_app,
          Path.append_key, Path.append_nil, Path.strip?, if_neg alias])]
      exact Obs.find_save_same _ _ _
  · exact Obs.find_save_same _ _ _
/-- The storage observation agrees with the existing defaulted primitive read. -/
theorem word_eq_getD {C : Contract} {P : PrimTy}
    (st : Storage C) (r : SRef C (.prim P)) :
    st.obs.word (.ref r) = ((st.find r).getD (.prim P.dflt)).view := by
  have h := congrArg (fun o : TVal (.prim P) => o.word .nil) (Storage.obs_find st r)
  simp only [Obs.find_word, SLoc.app_ref, SRef.append_nil] at h
  rw [h]
  cases st.find r with
  | none => rfl
  | some v => cases v; rfl
end Solidity.GovernanceLeaves
