import Solidity.Calculus.ArrayProperty
import Solidity.Examples.Benchmark.Governance.Multisig
import Solidity.Examples.Benchmark.Governance.EnglishAuction
import Solidity.Theory.GovernanceLeaves.Snapshots

namespace Solidity.Examples.Benchmark.Governance.ModelLeaves
open Semantics GovernanceLeaves

-- Component checks at the unchanged model's fields. Successful writes and
-- captured snapshots are explicit; these are not proofs of whole functions.
example {before after : Storage Multisig.Multisig}
    (current oldCount : PrimTy.uint.Denote) (same : current.val = oldCount.val)
    (saved : before.save
      ((SRef.ofRoot "confirmations" (by decide)).index .map current)
      (.prim (uintOfNat 0)) = some after) :
    after.find ((SRef.ofRoot "confirmations" (by decide)).index .map oldCount) =
      some (.prim (uintOfNat 0)) :=
  find_saved_snapshot_index _ .map current oldCount same _ saved

example (before : Obs (SLoc Multisig.Multisig))
    (oldCount firstOwner secondOwner : PrimTy.uint.Denote) :
    let mapping := SLoc.ref ((SRef.ofRoot "confirmed" (by decide) : SRef Multisig.Multisig (.ref (.mapping .uint (.ref (.mapping .uint (.prim .bool)))))).index .map oldCount)
    let first := ObsLoc.app mapping (.key firstOwner .nil)
    let second := ObsLoc.app mapping (.key secondOwner .nil)
    let after := (before.save first (SVal.prim (p := .bool) false).obs).save second (SVal.prim (p := .bool) false).obs
    after.find first = (SVal.prim (p := .bool) false).obs ∧ after.find second = (SVal.prim (p := .bool) false).obs :=
  mapping_same_value_reads before _ firstOwner secondOwner (SVal.prim (p := .bool) false).obs

example {before after : Storage EnglishAuction.EnglishAuction}
    (current oldBidder credit : PrimTy.uint.Denote) (same : current.val = oldBidder.val)
    (saved : before.save
      ((SRef.ofRoot "pendingReturns" (by decide)).index .map current)
      (.prim credit) = some after) :
    after.find ((SRef.ofRoot "pendingReturns" (by decide)).index .map oldBidder) =
      some (.prim credit) :=
  find_saved_snapshot_index _ .map current oldBidder same _ saved

example {before cleared restored : Storage EnglishAuction.EnglishAuction}
    (sender amount : PrimTy.uint.Denote)
    (read : before.find ((SRef.ofRoot "pendingReturns" (by decide)).index .map sender) =
      some (.prim amount))
    (clear : before.save ((SRef.ofRoot "pendingReturns" (by decide)).index .map sender)
      (.prim (uintOfNat 0)) = some cleared)
    (restore : cleared.save ((SRef.ofRoot "pendingReturns" (by decide)).index .map sender)
      (.prim amount) = some restored) : restored.obs = before.obs :=
  restore_snapshot_observations read clear restore

example {Γ : Ctx} (σ : State EnglishAuction.EnglishAuction Γ)
    (oldNet : Idx Γ .oldNet)
    (captured : σ.locV .oldNet oldNet = σ.net) :
    let amount : PrimTy.uint.Denote := ((σ.storage.find
      ((SRef.ofRoot "pendingReturns" (by decide)).index .map σ.tx.msgSender)).getD
        (.prim PrimTy.uint.dflt)).view
    (lookupBy σ.tx.msgSender (σ.pay σ.tx.msgSender amount.val).net).getD 0 =
      (lookupBy σ.tx.msgSender ((σ.pay σ.tx.msgSender amount.val).locV .oldNet oldNet)).getD 0 -
        (if σ.tx.msgSender.val = σ.tx.selfAddress.val then 0 else amount.val) :=
  pay_snapshot_debit σ σ.tx.msgSender _ oldNet captured

example {Γ : Ctx} (σ : State EnglishAuction.EnglishAuction Γ)
    (oldNet : Idx Γ .oldNet)
    (captured : σ.locV .oldNet oldNet = σ.net) :
    let recipient : PrimTy.uint.Denote := ((σ.storage.find (SRef.ofRoot "beneficiary" (by decide))).getD
      (.prim PrimTy.uint.dflt)).view
    let amount : PrimTy.uint.Denote := ((σ.storage.find (SRef.ofRoot "highestBid" (by decide))).getD
      (.prim PrimTy.uint.dflt)).view
    (lookupBy recipient (σ.pay recipient amount.val).net).getD 0 =
      (lookupBy recipient ((σ.pay recipient amount.val).locV .oldNet oldNet)).getD 0 -
        (if recipient.val = σ.tx.selfAddress.val then 0 else amount.val) :=
  pay_snapshot_debit σ _ _ oldNet captured

-- Existing full model proofs remain the authority for these three functions.
section AuctionSpecifications
local instance : InContract := ⟨EnglishAuction.EnglishAuction⟩
open scoped Scoped
example : ⊢ spec!{ bid } := EnglishAuction.spec_bid
example : ⊢ spec!{ withdraw } := EnglishAuction.spec_withdraw
example : ⊢ spec!{ auctionEnd } := EnglishAuction.spec_auctionEnd
end AuctionSpecifications

section Retained
open Lean Elab Tactic
local instance : InContract := ⟨Multisig.Multisig⟩
open scoped Scoped
attribute [local close_rw_s high] Decide.binopT_orB Decide.binopT_andB

/-- Expose every residual after the existing prefix interpreter. Clear only
unused formula scaffolding, without dropping any residual goal. -/
private def exposeSnapshotLeaf : TacticM Unit := do
  evalTactic (← `(tactic| (sol_close_unwrap; intro σ)))
  let some (g, _, _) ← CloseJ.peel (← getMainGoal) {} #[] 0 | setGoals []; return
  let g ← g.withContext do
    let mut obsolete := #[]
    for d in ← getLCtx do
      if (d.type.find? (·.isConstOf ``Solidity.Fml)).isSome then
        obsolete := obsolete.push d.fvarId
    g.tryClearMany obsolete
  let gs ← CloseJ.runOn g (← `(tactic| sol_close_eval))
  let mut residual := []
  for g in gs do
    let (next, _, _) ← CloseJ.introFront g
    residual := residual ++ next
  setGoals residual

/-- The existing Boolean and storage normalization for a confirmation leaf. -/
private def closeSnapshotLeaf : TacticM Unit := do
  exposeSnapshotLeaf
  evalTactic (← `(tactic| all_goals try sol_close_enrich))
  evalTactic (← `(tactic| all_goals try sol_close_reads_all))
  evalTactic (← `(tactic| all_goals try sol_close_finish))

sol_auto_theorem confirm_retained : ⊢ Multisig.confirm_obligation := by
  run_tac closeSnapshotLeaf
/-- The complete retained confirmation obligation, with its original premises. -/
add_decl_doc confirm_retained

/-- A successful primitive write preserves a known read of the same value,
including when the locations alias. Reuse the existing observation write law. -/
private theorem write_preserves_same_read {C : Contract} {P : PrimTy}
    {before after : Storage C} {written read : SRef C (.prim P)} {v : P.Denote}
    (write : before.write written (.prim v) = some after)
    (old : before.find read = some (.prim v)) :
    ((after.find read).getD (.prim P.dflt)).view = v := by
  have observed : before.obs.word (.ref read) = v := by
    rw [word_eq_getD, old]
    rfl
  rw [← word_eq_getD, Storage.obs_write write, CloseS.copyTo_word_ite, observed]
  simp only [CloseS.obs_word_prim_nil, ite_self]

/-- Normalize only direct readbacks, successful writes and scalar index bounds.
Leave landed-state and array-admission scaffolding out of this rewrite pass. -/
private def normalizeSnapshotReads : TacticM Unit := do
  let names ← withMainContext do
    let mut names := #[]
    for d in ← getLCtx do
      let t := d.type
      let direct := t.isAppOfArity ``Eq 3 &&
        ((t.getArg! 1).isAppOf ``Storage.find || (t.getArg! 1).isAppOf ``Storage.write) &&
        (t.getArg! 2).isAppOf ``Option.some
      let range := (t.isAppOf ``LE.le || t.isAppOf ``LT.lt) &&
        (t.find? (·.isAppOf ``Storage.find)).isSome
      if direct || range then names := names.push d.userName
    pure names
  for n in names do
    evalTactic (← `(tactic| try simp only [close_rw_s, close_rw_s_last, *] at $(mkIdent n):ident))

sol_auto_theorem submit_retained : ⊢ Multisig.submit_obligation := by
  run_tac exposeSnapshotLeaf
  all_goals run_tac normalizeSnapshotReads
  all_goals try (simp (config := { contextual := true }) only [close_rw_s, close_rw_s_last, *])
  all_goals
    apply Bool.eq_false_iff.mp
    apply write_preserves_same_read
    · assumption
    · assumption
/-- The complete retained fresh-ID initialization obligation, with its original premises. -/
add_decl_doc submit_retained
end Retained
end Solidity.Examples.Benchmark.Governance.ModelLeaves
