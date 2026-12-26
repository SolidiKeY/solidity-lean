import Solidity.Calculus.Recursion
import Solidity.Examples.Benchmark.Swc.MultiOwnedFixed
import Solidity.Examples.Benchmark.Swc.MultiOwnedVulnerable
import Solidity.Examples.TotalSpecs.Withdrawal
import Solidity.Examples.TotalSpecs.WithdrawalContract

/-! Total specifications of owner management in SWC-105's `MultiOwnable`: the fixed `newOwner` and
`deleteOwner` return exactly where the caller may act and revert elsewhere, so a caller without an
entry has no successful run; the vulnerable `newOwner` (no `onlyOwner`) meets no total
specification with the fixed one's `requires`.  "Returns" is the diamond's: exhaustion aside. -/

namespace Solidity.Examples.TotalSpecs.MultiOwned

open scoped Scoped
open Withdrawal (run_cons_revertOnly run_assign_revertOnly)
open WithdrawalContract (total_of_revertOnly)

/-- A body of two checks, a storage assignment and value assignments halts only by a revert:
`Prog.revOnly` has no case for the storage assignment. -/
theorem guarded_revertOnly {C : Contract} {Γ Γ₁ Γ₂ Γ₃ : Ctx} {T : Ty} {s₁ : Stmt C Γ Γ₁}
    {s₂ : Stmt C Γ₁ Γ₂} {l : Loc C Γ₂ T} {r : Src C Γ₂ T} {P : Prog C Γ₂ Γ₃}
    (h₁ : s₁.revOnly = true) (h₂ : s₂.revOnly = true) (hP : P.revOnly = true) (σ : State C Γ) :
    (Prog.run σ (.cons s₁ (.cons s₂ (.cons (.assign l r) P)))).RevertOnly :=
  run_cons_revertOnly (Stmt.run_revertOnly _ h₁) (run_cons_revertOnly (Stmt.run_revertOnly _ h₂)
    (run_cons_revertOnly (run_assign_revertOnly _ _) (Prog.run_revertOnly _ hP))) σ

namespace Fixed

open Solidity.Examples.Benchmark.Swc.MultiOwnedFixed
local instance : InContract := ⟨MultiOwnable⟩

def newOwnerCall : Fml MultiOwnable [] := dl!{ [ bool r = newOwner(a); ] true }

def deleteOwnerCall : Fml MultiOwnable [] := dl!{ [ bool r = deleteOwner(a); ] true }

/-- `newOwner` where the caller is an owner and `_owner != 0`: it returns. -/
theorem newOwner_normal :
    FunContract (call_part% 1 newOwnerCall) (call_part% 2 newOwnerCall)
      cdlIn![uint se1]{ owners[msg.sender] != 0 ∧ se1 != 0 }
      (.and cdlIn![uint se1, old, oldNet, bool r]{
          find(storage, owners[se1]) = msg.sender ∧ r == true }
        cdlIn![uint se1, old, oldNet, bool r]{
          find(storage, root) = find(old, root) ∧
            (∀ uint k; (k != se1 → find(storage, owners[k]) = find(old, owners[k]))) })
      .diamond := by
  refine FunContract.ofValid' (args := call_part% 0 newOwnerCall) ?_
  sol_symex; sol_close

/-- `newOwner` elsewhere: it does not return. -/
theorem newOwner_refuses :
    FunContract (call_part% 1 newOwnerCall) (call_part% 2 newOwnerCall)
      (.not cdlIn![uint se1]{ owners[msg.sender] != 0 ∧ se1 != 0 }) .ff .box := by
  refine FunContract.ofValid' (args := call_part% 0 newOwnerCall) ?_
  sol_symex; sol_close

/-- `requires owners[msg.sender] != 0 && _owner != 0; ensures owners[_owner] == msg.sender &&
\result; assignable owners[_owner];`, a revert otherwise, for a call in any context `Γ`. -/
theorem newOwner_total {Γ : Ctx} {r : Var} {res : Option (Idx Γ (.val .bool))} :
    TotalSpec (CallRet.val .bool r res) (call_part% 2 newOwnerCall)
      cdlIn![uint se1]{ owners[msg.sender] != 0 ∧ se1 != 0 }
      cdlIn![uint se1, old, oldNet, bool r]{
        find(storage, owners[se1]) = msg.sender ∧ r == true }
      cdlIn![uint se1, old, oldNet, bool r]{
        find(storage, root) = find(old, root) ∧
          (∀ uint k; (k != se1 → find(storage, owners[k]) = find(old, owners[k]))) } :=
  total_of_revertOnly (ret := .val .bool r res) newOwner_normal newOwner_refuses
    fun _ => guarded_revertOnly rfl rfl rfl _

/-! `deleteOwner`'s halves, one contract per way its guards pass or fail: `sol_symex; sol_close`
exhausts the standard budget on the joined `||`/`&&` guard, so `sol_prove` splits it first. -/

/-- `deleteOwner` where the caller is an owner and the parent of `_owner`: it returns. -/
theorem deleteOwner_parent :
    FunContract (call_part% 1 deleteOwnerCall) (call_part% 2 deleteOwnerCall)
      cdlIn![uint se1]{ owners[msg.sender] != 0 ∧ owners[se1] == msg.sender }
      (.and cdlIn![uint se1, old, oldNet, bool r]{ find(storage, owners[se1]) = 0 ∧ r == true }
        cdlIn![uint se1, old, oldNet, bool r]{
          find(storage, root) = find(old, root) ∧
            (∀ uint k; (k != se1 → find(storage, owners[k]) = find(old, owners[k]))) })
      .diamond := by
  refine FunContract.ofValid' (args := call_part% 0 deleteOwnerCall)
    (Proves.fmlValid (R := RuleSet.all) ?_)
  sol_prove
  all_goals (sol_leaf; sol_close)

/-- `deleteOwner` where the caller is an owner and root, `_owner` an owner: it returns. -/
theorem deleteOwner_root :
    FunContract (call_part% 1 deleteOwnerCall) (call_part% 2 deleteOwnerCall)
      cdlIn![uint se1]{ owners[msg.sender] != 0 ∧ owners[se1] != 0 ∧ msg.sender == root }
      (.and cdlIn![uint se1, old, oldNet, bool r]{ find(storage, owners[se1]) = 0 ∧ r == true }
        cdlIn![uint se1, old, oldNet, bool r]{
          find(storage, root) = find(old, root) ∧
            (∀ uint k; (k != se1 → find(storage, owners[k]) = find(old, owners[k]))) })
      .diamond := by
  refine FunContract.ofValid' (args := call_part% 0 deleteOwnerCall)
    (Proves.fmlValid (R := RuleSet.all) ?_)
  sol_prove
  all_goals (sol_leaf; sol_close)

/-- `deleteOwner` where the caller has no entry: it does not return. -/
theorem deleteOwner_refuses_noEntry :
    FunContract (call_part% 1 deleteOwnerCall) (call_part% 2 deleteOwnerCall)
      cdlIn![uint se1]{ owners[msg.sender] == 0 } .ff .box := by
  refine FunContract.ofValid' (args := call_part% 0 deleteOwnerCall)
    (Proves.fmlValid (R := RuleSet.all) ?_)
  sol_prove
  all_goals (sol_leaf; sol_close)

/-- `deleteOwner` where the caller is not the parent of `_owner` and `_owner` has no entry: it does
not return. -/
theorem deleteOwner_refuses_noOwner :
    FunContract (call_part% 1 deleteOwnerCall) (call_part% 2 deleteOwnerCall)
      cdlIn![uint se1]{ owners[se1] != msg.sender ∧ owners[se1] == 0 } .ff .box := by
  refine FunContract.ofValid' (args := call_part% 0 deleteOwnerCall)
    (Proves.fmlValid (R := RuleSet.all) ?_)
  sol_prove
  all_goals (sol_leaf; sol_close)

/-- `deleteOwner` where the caller is neither the parent of `_owner` nor root: it does not return. -/
theorem deleteOwner_refuses_noRight :
    FunContract (call_part% 1 deleteOwnerCall) (call_part% 2 deleteOwnerCall)
      cdlIn![uint se1]{ owners[se1] != msg.sender ∧ msg.sender != root } .ff .box := by
  refine FunContract.ofValid' (args := call_part% 0 deleteOwnerCall)
    (Proves.fmlValid (R := RuleSet.all) ?_)
  sol_prove
  all_goals (sol_leaf; sol_close)

/-- `deleteOwner` where the caller may delete `_owner`: it returns. -/
theorem deleteOwner_normal :
    FunContract (call_part% 1 deleteOwnerCall) (call_part% 2 deleteOwnerCall)
      cdlIn![uint se1]{
        owners[msg.sender] != 0 ∧
          (owners[se1] == msg.sender ∨ (owners[se1] != 0 ∧ msg.sender == root)) }
      (.and cdlIn![uint se1, old, oldNet, bool r]{ find(storage, owners[se1]) = 0 ∧ r == true }
        cdlIn![uint se1, old, oldNet, bool r]{
          find(storage, root) = find(old, root) ∧
            (∀ uint k; (k != se1 → find(storage, owners[k]) = find(old, owners[k]))) })
      .diamond := fun σ h =>
  (Classical.em (holds σ cdlIn![uint se1]{ owners[se1] == msg.sender })).elim
    (fun hp => deleteOwner_parent σ ⟨h.1, hp⟩)
    fun hp => deleteOwner_root σ ⟨h.1, Classical.not_not.1 fun hn => h.2 ⟨hp, hn⟩⟩

/-- `deleteOwner` elsewhere: it does not return. -/
theorem deleteOwner_refuses :
    FunContract (call_part% 1 deleteOwnerCall) (call_part% 2 deleteOwnerCall)
      (.not cdlIn![uint se1]{
        owners[msg.sender] != 0 ∧
          (owners[se1] == msg.sender ∨ (owners[se1] != 0 ∧ msg.sender == root)) })
      .ff .box := fun σ h =>
  (Classical.not_and_iff_not_or_not.1 h).elim
    (fun he => deleteOwner_refuses_noEntry σ (Classical.not_not.1 he)) fun hr =>
      have ⟨hp, hn⟩ := Classical.not_not.1 hr
      (Classical.not_and_iff_not_or_not.1 hn).elim
        (fun hz => deleteOwner_refuses_noOwner σ ⟨hp, Classical.not_not.1 hz⟩)
        fun hr => deleteOwner_refuses_noRight σ ⟨hp, hr⟩

/-- `requires owners[msg.sender] != 0 && (owners[_owner] == msg.sender || (owners[_owner] != 0 &&
msg.sender == root)); ensures owners[_owner] == 0 && \result; assignable owners[_owner];`, a revert
otherwise, for a call in any context `Γ`. -/
theorem deleteOwner_total {Γ : Ctx} {r : Var} {res : Option (Idx Γ (.val .bool))} :
    TotalSpec (CallRet.val .bool r res) (call_part% 2 deleteOwnerCall)
      cdlIn![uint se1]{
        owners[msg.sender] != 0 ∧
          (owners[se1] == msg.sender ∨ (owners[se1] != 0 ∧ msg.sender == root)) }
      cdlIn![uint se1, old, oldNet, bool r]{ find(storage, owners[se1]) = 0 ∧ r == true }
      cdlIn![uint se1, old, oldNet, bool r]{
        find(storage, root) = find(old, root) ∧
          (∀ uint k; (k != se1 → find(storage, owners[k]) = find(old, owners[k]))) } :=
  total_of_revertOnly (ret := .val .bool r res) deleteOwner_normal deleteOwner_refuses
    fun _ => guarded_revertOnly rfl rfl rfl _

/-- `owners[msg.sender] == 0`: `newOwner(_owner)` has no successful run, whatever `_owner`. -/
theorem newOwner_noEntry (σ : State MultiOwnable [.val .uint])
    (h : holds σ cdlIn![uint se1]{ owners[msg.sender] == 0 }) :
    ∀ o, Prog.run ((call_part% 1 newOwnerCall).enterT σ).st (call_part% 2 newOwnerCall) ≠ .ok o := by
  obtain ⟨e, he, _⟩ := newOwner_total.revert σ fun hq => hq.1 h
  exact fun o ho => nomatch he.symm.trans ho

/-- `owners[msg.sender] == 0`: `deleteOwner(_owner)` has no successful run, whatever `_owner`. -/
theorem deleteOwner_noEntry (σ : State MultiOwnable [.val .uint])
    (h : holds σ cdlIn![uint se1]{ owners[msg.sender] == 0 }) :
    ∀ o, Prog.run ((call_part% 1 deleteOwnerCall).enterT σ).st (call_part% 2 deleteOwnerCall) ≠
      .ok o := by
  obtain ⟨e, he, _⟩ := deleteOwner_total.revert σ fun hq => hq.1 h
  exact fun o ho => nomatch he.symm.trans ho

/-- An owner with a nonzero address adds a nonzero account other than itself, then deletes it:
both calls return, and that entry is 0. -/
theorem addThenDelete : ⊨ᶠ dl!{
    (msg.sender != 0 ∧ owners[msg.sender] != 0 ∧ a != 0 ∧ a != msg.sender) →
      ⟨ bool r = newOwner(a); bool s = deleteOwner(a); ⟩ owners[a] == 0 } := by
  sol_step
  total_contract .nonpayable newOwner_total
  case pre => sol_symex; sol_close
  iterate 4 sol_step
  total_contract .nonpayable deleteOwner_total
  case pre =>
    sol_symex_rec
    -- `owners[msg.sender] != 0` after the first call: `sol_close` does not instantiate its
    -- frame `∀ k` at `msg.sender`
    · sol_close_unwrap
      intro σ
      sol_close_eval
      all_goals (try sol_close_landed)
      intros
      have hk := ‹∀ (n : Int) (_ : 0 ≤ n) (_ : n < _), ¬ n = _ → _ = _›
      have hm := σ.tx.msgSender.property
      simp only [PrimTy.inRange, decide_eq_true_eq] at hm
      have hs := hk _ hm.1 hm.2 (Ne.symm ‹_›)
      exact fun h0 => absurd (hs.symm.trans h0) ‹_›
    · sol_close
  case post => sol_symex; sol_close

end Fixed

namespace Vulnerable

open Solidity.Examples.Benchmark.Swc.MultiOwnedVulnerable
local instance : InContract := ⟨MultiOwnable⟩

def newOwnerCall : Fml MultiOwnable [] := dl!{ [ bool r = newOwner(a); ] true }

/-- Root `1` is the only owner; account `7`, with no entry, calls `newOwner(7)`. -/
def stranger : State MultiOwnable [.val .uint] :=
  { State.ofStorage (.cons (.prim (uintOfNat 1))
      (.cons (.map (.cons (uintOfNat 1) (.prim (uintOfNat 1)) .nil) (.prim (uintOfNat 0))) .nil))
    with tx := { msgSender := uintOfNat 7 } }.push (t := .val .uint) (uintOfNat 7)

/-- `owners[msg.sender] == 0` at `stranger`. -/
theorem stranger_noEntry : holds stranger cdlIn![uint se1]{ owners[msg.sender] == 0 } :=
  (holds_eq _ _ _).2 (by decide +kernel)

/-- …and yet the vulnerable `newOwner` succeeds there. -/
theorem stranger_succeeds :
    (Prog.run ((call_part% 1 newOwnerCall).enterT stranger).st
      (call_part% 2 newOwnerCall)).toOption.isSome = true := by
  decide +kernel

/-- So with the `requires` of `Fixed.newOwner_total` it is not a total specification, whatever
its `ensures` and frame. -/
theorem newOwner_not_total (ens frame : Fml MultiOwnable [.val .bool, .oldNet, .old, .val .uint]) :
    ¬ TotalSpec (call_part% 1 newOwnerCall) (call_part% 2 newOwnerCall)
      cdlIn![uint se1]{ owners[msg.sender] != 0 ∧ se1 != 0 } ens frame := by
  intro h
  obtain ⟨e, he, _⟩ := h.revert stranger fun hq => hq.1 stranger_noEntry
  have hs := stranger_succeeds
  rw [he] at hs
  cases hs

end Vulnerable

-- The results rest on the standard axioms only.
open Lean Elab Command in run_elab do
  for decl in [``Fixed.newOwner_total, ``Fixed.deleteOwner_total, ``Fixed.newOwner_noEntry,
      ``Fixed.deleteOwner_noEntry, ``Fixed.addThenDelete, ``Vulnerable.newOwner_not_total] do
    let deps ← collectAxioms decl
    unless deps.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "unexpected logical dependencies of {decl}: {deps}"

end Solidity.Examples.TotalSpecs.MultiOwned
