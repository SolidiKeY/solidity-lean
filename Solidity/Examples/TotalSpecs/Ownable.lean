import Solidity.Examples.Benchmark.Governance.Ownable
import Solidity.Examples.Benchmark.SolkeyOz.SolmateOwned
import Solidity.Examples.TotalSpecs.Ownable2Step

/-! Total specifications of single-step ownership: OpenZeppelin's `Ownable`
(`Examples/Benchmark/Governance/Ownable.lean`) and Solmate's `Owned`
(`Examples/Benchmark/SolkeyOz/SolmateOwned.lean`), as the ports state them (no events).
They differ at address 0: Solmate's owner may set it, OpenZeppelin's `transferOwnership(0)`
always reverts.  After a renounce the calls of callers other than 0 revert as long as
address 0 has not called: its `transferOwnership(n)`, `n != 0`, sets an owner again.
Returns are at the diamond, exhaustion aside. -/

namespace Solidity.Examples.TotalSpecs.Ownable

open scoped Scoped
open Ownable2Step (revertSpec_ofGuard halt_cons halt_nil)

/-- A run that reverts, with or without data. -/
def Reverts {α : Type} (r : TRes α) : Prop :=
  ∃ e, r = .error e ∧ (e = .revert ∨ ∃ d, e = .revertWith d)

namespace OpenZeppelin

open Solidity.Examples.Benchmark.Governance.Ownable
local instance : InContract := ⟨Ownable⟩

def ownerCall : Fml Ownable [] := dl!{ [ r = owner(); ] true }
def renounceCall : Fml Ownable [] := dl!{ [ renounceOwnership(); ] true }
def transferCall : Fml Ownable [] := dl!{ [ transferOwnership(n); ] true }
def transferZeroCall : Fml Ownable [] := dl!{ [ transferOwnership(0); ] true }

/-- `requires true; ensures \result == currentOwner; assignable \nothing;` of
`function owner() public view returns (address) { return currentOwner; }`. -/
theorem owner_total :
    TotalSpec (call_part% 1 ownerCall) (call_part% 2 ownerCall)
      cdlIn![]{ true }
      cdlIn![old, oldNet, uint res]{ res = find(storage, currentOwner) }
      cdlIn![old, oldNet, uint res]{ find(storage, currentOwner) = find(old, currentOwner) } := by
  refine TotalSpec.ofValid' (args := call_part% 0 ownerCall) ?_ ?_ <;> (sol_symex; sol_close)

/-- `requires msg.sender == currentOwner; ensures currentOwner == 0;`, a revert otherwise,
of `function renounceOwnership() public { require(msg.sender == currentOwner);
currentOwner = 0; }`, for a call in any context `Γ`. -/
theorem renounceOwnership_total {Γ : Ctx} :
    TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 renounceCall)
      cdlIn![]{ msg.sender == currentOwner }
      cdlIn![old, oldNet]{ find(storage, currentOwner) = 0 }
      cdlIn![old, oldNet]{ true } := by
  refine ⟨FunContract.ofValid' (args := Args.nil (Γ := Γ)) ?_,
    revertSpec_ofGuard (args := Args.nil (Γ := Γ)) (.cons _ .nil) ?_
      (fun σ => Prog.run_revertOnly _ rfl σ) (halt_cons halt_nil)⟩ <;>
    (sol_symex; sol_close)

/-- `requires msg.sender == currentOwner && newOwner != 0; ensures currentOwner == newOwner;`,
a revert otherwise, of `function transferOwnership(address newOwner) public {
require(msg.sender == currentOwner); require(newOwner != 0); currentOwner = newOwner; }`,
for a call in any context `Γ`. -/
theorem transferOwnership_total {Γ : Ctx} :
    TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 transferCall)
      cdlIn![uint se1]{ msg.sender == currentOwner ∧ se1 != 0 }
      cdlIn![uint se1, old, oldNet]{ find(storage, currentOwner) = se1 }
      cdlIn![uint se1, old, oldNet]{ true } := by
  let args : Args Ownable Γ [.val .uint] :=
    .snoc .nil .uint (.fresh "se" 1) (.simple (.lit 0 rfl))
  refine ⟨FunContract.ofValid' (args := args) ?_,
    revertSpec_ofGuard (args := args) (.cons _ (.cons _ .nil)) ?_
      (fun σ => Prog.run_revertOnly _ rfl σ) (halt_cons (halt_cons halt_nil))⟩ <;>
    (sol_symex; sol_close)

/-! ## After `renounceOwnership` -/

/-- A later call: `renounceOwnership()` or `transferOwnership(n)`. -/
inductive Later where
  | renounce
  | transfer (n : Int) (h : PrimTy.uint.inRange n = true)

/-- The call as a statement. -/
def Later.stmt : Later → Stmt Ownable [] []
  | .renounce => .call "renounceOwnership" .nil .none (call_part% 2 renounceCall)
  | .transfer n h => .call "transferOwnership"
      (.snoc .nil .uint (.fresh "se" 1) (.simple (.lit n h))) .none (call_part% 2 transferCall)

/-- The run of a call in the transaction `tx`. -/
def Later.run (σ : State Ownable []) (tx : TTx) (c : Later) : TRes (Out Ownable σ.H []) :=
  Stmt.run { σ with tx } c.stmt

/-- The state after a transaction: a halt writes nothing. -/
def Later.after (σ : State Ownable []) (tx : TTx) (c : Later) : State Ownable [] :=
  match c.run σ tx with
  | .ok o => o.st
  | .error _ => σ

/-- `msg.sender == currentOwner → ⟨ renounceOwnership(); ⟩ currentOwner == 0`: the owner's
call returns, by `renounceOwnership_total` at the diamond. -/
theorem renounceReturns : ⊨ᶠ dl!{ msg.sender == currentOwner →
    ⟨ renounceOwnership(); ⟩ currentOwner == 0 } := by
  total_contract .nonpayable renounceOwnership_total
  all_goals (sol_symex; sol_close)

/-- `[ renounceOwnership(); ] currentOwner == 0`, by `renounceOwnership_total` at the box. -/
theorem renounceBox : ⊨ᶠ dl!{ [ renounceOwnership(); ] currentOwner == 0 } := by
  total_contract .nonpayable renounceOwnership_total
  all_goals (sol_symex; sol_close)

/-- `currentOwner == 0 && msg.sender != 0 → msg.sender != currentOwner`. -/
theorem notOwner : ⊨ᶠ dl!{ currentOwner == 0 → msg.sender != 0 → msg.sender != currentOwner } := by
  sol_symex; sol_close

/-- Where the owner is 0, each call by a caller other than 0 reverts. -/
theorem Later.reverts_of_zero {σ : State Ownable []} (h0 : holds σ cdlIn![]{ currentOwner == 0 })
    {tx : TTx} (hs : tx.msgSender ≠ PrimTy.dflt .uint) (c : Later) : Reverts (c.run σ tx) := by
  have hn : ¬ holds { σ with tx } cdlIn![]{ msg.sender == currentOwner } :=
    notOwner { σ with tx } h0 fun h => hs (Option.some.inj h)
  cases c with
  | renounce => exact renounceOwnership_total.revert.call_reverts "renounceOwnership" rfl hn
  | transfer n h =>
    exact transferOwnership_total.revert.call_reverts "transferOwnership" rfl fun hq => hn hq.1

/-- `renounceOwnership();` that returns leaves the owner 0. -/
theorem renounce_zero {σ : State Ownable []} {tx : TTx} {o}
    (h : Later.renounce.run σ tx = .ok o) : holds o.st cdlIn![]{ currentOwner == 0 } := by
  have hr : Prog.runSt { σ with tx } (.cons Later.renounce.stmt .nil) = .ok o.st := by
    have h' : Stmt.run { σ with tx } Later.renounce.stmt = .ok o := h
    rw [Prog.runSt_single, Stmt.runSt, h']; rfl
  have hb : Modality.box.afterRunTR (holds · cdlIn![]{ currentOwner == 0 })
      ((Prog.runSt { σ with tx } (.cons Later.renounce.stmt .nil)).bind (Frames.runSt · .nil)) :=
    (holds_modal_iff _ _ _ _).1 (renounceBox { σ with tx })
  rw [hr] at hb
  exact hb.1

/-- **After `renounceOwnership()` returned, while address 0 has not called**: if every call
in between (`cs`, of `renounceOwnership()` and `transferOwnership(n)`) is by a caller other
than 0, the next such call by a caller other than 0 reverts.  Without the condition on `cs`
this is false (`renounce_undone_by_zero`). -/
theorem reverts_after_renounce {σ : State Ownable []} {tx₀ : TTx} {o}
    (h : Later.renounce.run σ tx₀ = .ok o) (cs : List (TTx × Later))
    (hcs : ∀ p ∈ cs, p.1.msgSender ≠ PrimTy.dflt .uint) {tx : TTx}
    (hs : tx.msgSender ≠ PrimTy.dflt .uint) (c : Later) :
    Reverts (c.run (cs.foldl (fun τ p => p.2.after τ p.1) o.st) tx) := by
  have hz := renounce_zero h
  suffices hf : cs.foldl (fun τ p => p.2.after τ p.1) o.st = o.st by
    rw [hf]; exact Later.reverts_of_zero hz hs c
  clear h
  induction cs with
  | nil => rfl
  | cons p cs ih =>
    obtain ⟨e, he, _⟩ := Later.reverts_of_zero hz (hcs p (.head _)) p.2
    have ha : p.2.after o.st p.1 = o.st := by unfold Later.after; rw [he]
    rw [List.foldl_cons, ha]
    exact ih fun q hq => hcs q (.tail _ hq)

/-- `currentOwner == 0 && msg.sender == 0 && n != 0 → ⟨ transferOwnership(n); ⟩
currentOwner == n`: why caller 0 is left out; its call returns in the model. -/
theorem zeroCallerReturns : ⊨ᶠ dl!{ currentOwner == 0 → msg.sender == 0 → n != 0 →
    ⟨ transferOwnership(n); ⟩ currentOwner == n } := by
  total_contract .nonpayable transferOwnership_total
  all_goals (sol_symex; sol_close)

/-- The transaction of the caller `n`. -/
def txOf (n : Int) (h : PrimTy.uint.inRange n = true := by rfl) : TTx := { msgSender := ⟨n, h⟩ }

/-- A state whose owner is 1. -/
def ownedByOne : State Ownable [] :=
  (Later.transfer 1 rfl).after (State.init Ownable) (txOf 0)

/-- **Counterexample** to `reverts_after_renounce` without its condition on the calls in
between: 1 renounces, 0 calls `transferOwnership(2)`, and the later `renounceOwnership()`
by 2, a caller other than 0, returns. -/
theorem renounce_undone_by_zero : ∃ (σ : State Ownable []) (cs : List (TTx × Later)),
    ∃ o : Out Ownable σ.H [], Later.renounce.run σ (txOf 1) = .ok o ∧
      ∃ o', Later.renounce.run (cs.foldl (fun τ p => p.2.after τ p.1) o.st) (txOf 2) = .ok o' :=
  ⟨ownedByOne, [(txOf 0, .transfer 2 rfl)], by
    have h : (match Later.renounce.run ownedByOne (txOf 1) with
        | .ok o => (Later.renounce.run ((Later.transfer 2 rfl).after o.st (txOf 0)) (txOf 2)).toBool
        | .error _ => false) = true := by decide +kernel
    split at h
    · rename_i o ho
      refine ⟨o, ho, ?_⟩
      show ∃ o', Later.renounce.run ((Later.transfer 2 rfl).after o.st (txOf 0)) (txOf 2) = .ok o'
      revert h
      cases Later.renounce.run ((Later.transfer 2 rfl).after o.st (txOf 0)) (txOf 2) with
      | ok o' => exact fun _ => ⟨o', rfl⟩
      | error _ => exact fun h => nomatch h
    · cases h⟩

/-! ## `transferOwnership(0)` -/

/-- `transferOwnership(0);` reverts from every state, for every caller, the owner included. -/
theorem transferZeroReverts (σ : State Ownable []) :
    Reverts (Stmt.run σ (.call "transferOwnership" (call_part% 0 transferZeroCall)
      (call_part% 1 transferZeroCall) (call_part% 2 transferZeroCall))) :=
  transferOwnership_total.revert.call_reverts _ rfl fun hq => hq.2 rfl

/-- `msg.sender == 1 → ⟨ currentOwner -= currentOwner; currentOwner += msg.sender; ⟩ …`:
a state is reached whose caller is the owner and not 0. -/
theorem toOwner : ⊨ᶠ dl!{ msg.sender == 1 →
    ⟨ currentOwner -= currentOwner; currentOwner += msg.sender; ⟩
      (msg.sender == currentOwner && msg.sender != 0) } := by
  sol_symex; sol_close

/-- Some state's caller is the owner and not 0. -/
theorem exists_owner : ∃ τ : State Ownable [],
    holds τ cdlIn![]{ msg.sender == currentOwner } ∧ ¬ holds τ cdlIn![]{ msg.sender == 0 } :=
  Benchmarks.AlwaysReverts.exists_of_diamond rfl
    { State.init Ownable with tx := { msgSender := ⟨1, by decide⟩ } } (toOwner _ rfl)

/-- Control: `requires msg.sender == currentOwner` alone is not a total specification of
`transferOwnership`, whatever it ensures: the owner's `transferOwnership(0)` reverts. -/
theorem transferOwnership_not_owner_only {Γ : Ctx}
    {ens frame : Fml Ownable (Olds ++ [.val .uint])} :
    ¬ TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 transferCall)
      cdlIn![uint se1]{ msg.sender == currentOwner } ens frame := by
  obtain ⟨τ, ho, _⟩ := exists_owner
  exact TotalSpec.not_of_reverts (τ.withEnv (PrimTy.dflt .uint, ())) ho
    (transferOwnership_total.revert _ fun hq => hq.2 rfl)

end OpenZeppelin

namespace Solmate

open Solidity.Examples.Benchmark.SolkeyOz.SolmateOwned
local instance : InContract := ⟨SolmateOwned⟩

def setOwnerCall : Fml SolmateOwned [] := dl!{ [ setOwner(n); ] true }

/-- `requires msg.sender == owner; ensures owner == newOwner;`, a revert otherwise, of
`function setOwner(address newOwner) public virtual onlyOwner { owner = newOwner; }`, the
modifier `require(msg.sender == owner); _;` inlined, for a call in any context `Γ`. -/
theorem setOwner_total {Γ : Ctx} :
    TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 setOwnerCall)
      cdlIn![uint se1]{ msg.sender == owner }
      cdlIn![uint se1, old, oldNet]{ find(storage, owner) = se1 }
      cdlIn![uint se1, old, oldNet]{ true } := by
  let args : Args SolmateOwned Γ [.val .uint] :=
    .snoc .nil .uint (.fresh "se" 1) (.simple (.lit 0 rfl))
  refine ⟨FunContract.ofValid' (args := args) ?_,
    revertSpec_ofGuard (args := args) (.cons _ .nil) ?_
      (fun σ => Prog.run_revertOnly _ rfl σ) (halt_cons halt_nil)⟩ <;>
    (sol_symex; sol_close)

/-- `msg.sender == owner → ⟨ setOwner(0); ⟩ owner == 0`: the owner's `setOwner(0)`
returns, by `setOwner_total` at the diamond. -/
theorem setOwnerZeroReturns : ⊨ᶠ dl!{ msg.sender == owner → ⟨ setOwner(0); ⟩ owner == 0 } := by
  total_contract .nonpayable setOwner_total
  all_goals (sol_symex; sol_close)

end Solmate

/-- info: 'Solidity.Examples.TotalSpecs.Ownable.OpenZeppelin.owner_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms OpenZeppelin.owner_total
/-- info: 'Solidity.Examples.TotalSpecs.Ownable.OpenZeppelin.renounceOwnership_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms OpenZeppelin.renounceOwnership_total
/-- info: 'Solidity.Examples.TotalSpecs.Ownable.OpenZeppelin.transferOwnership_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms OpenZeppelin.transferOwnership_total
/-- info: 'Solidity.Examples.TotalSpecs.Ownable.OpenZeppelin.renounceReturns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms OpenZeppelin.renounceReturns
/-- info: 'Solidity.Examples.TotalSpecs.Ownable.OpenZeppelin.reverts_after_renounce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms OpenZeppelin.reverts_after_renounce
/-- info: 'Solidity.Examples.TotalSpecs.Ownable.OpenZeppelin.renounce_undone_by_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms OpenZeppelin.renounce_undone_by_zero
/-- info: 'Solidity.Examples.TotalSpecs.Ownable.OpenZeppelin.zeroCallerReturns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms OpenZeppelin.zeroCallerReturns
/-- info: 'Solidity.Examples.TotalSpecs.Ownable.OpenZeppelin.transferZeroReverts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms OpenZeppelin.transferZeroReverts
/-- info: 'Solidity.Examples.TotalSpecs.Ownable.OpenZeppelin.exists_owner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms OpenZeppelin.exists_owner
/-- info: 'Solidity.Examples.TotalSpecs.Ownable.OpenZeppelin.transferOwnership_not_owner_only' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms OpenZeppelin.transferOwnership_not_owner_only
/-- info: 'Solidity.Examples.TotalSpecs.Ownable.Solmate.setOwner_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solmate.setOwner_total
/-- info: 'Solidity.Examples.TotalSpecs.Ownable.Solmate.setOwnerZeroReturns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solmate.setOwnerZeroReturns

end Solidity.Examples.TotalSpecs.Ownable
