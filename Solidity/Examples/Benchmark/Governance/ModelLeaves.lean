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
#check EnglishAuction.spec_bid
#check EnglishAuction.spec_withdraw
#check EnglishAuction.spec_auctionEnd

section Retained
open Lean Elab Tactic
local instance : InContract := ⟨Multisig.Multisig⟩
open scoped Scoped
attribute [local close_rw_s high] Decide.binopT_orB Decide.binopT_andB

/-- Expose every residual after the existing prefix interpreter. Clear only
unused formula scaffolding, then reuse the existing storage and Boolean laws. -/
private def closeSnapshotLeaf : TacticM Unit := do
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
  evalTactic (← `(tactic| all_goals try sol_close_enrich))
  evalTactic (← `(tactic| all_goals try sol_close_reads_all))
  evalTactic (← `(tactic| all_goals try sol_close_finish))

/- The complete retained confirm obligation, with its original premises. -/
sol_auto_theorem confirm_retained : ⊢ Multisig.confirm_obligation := by
  run_tac closeSnapshotLeaf
end Retained
end Solidity.Examples.Benchmark.Governance.ModelLeaves
