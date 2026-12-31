import Solidity.Examples.Benchmark.Tokens.HardhatToken
import Solidity.Examples.TotalSpecs.Support

/-! Total specifications of the Hardhat tutorial token's `transfer` and `balanceOf`
(`Examples/Benchmark/Tokens/HardhatToken.lean`): `transfer` returns exactly where the
caller has `amount` and, `to` being another account, its credit does not overflow;
elsewhere it reverts.  `transfer`'s specification is used at a call under the diamond and
the box; without the overflow condition it is refuted at a typed state. -/

namespace Solidity.Examples.TotalSpecs.HardhatToken

open Solidity.Examples.Benchmark.Tokens.HardhatToken
open Solidity.Examples.TotalSpecs.Support
open scoped Scoped

local instance : InContract := ⟨HardhatToken⟩

def transferCall : Fml HardhatToken [] := dl!{ [ transfer(r, amount); ] true }

def balanceOfCall : Fml HardhatToken [] := dl!{ [ uint x = balanceOf(a); ] true }

/-- `transfer`'s obligation at a call `transfer(se1, se2)`. -/
local macro "transferObl% " req:term:max ppSpace ens:term:max ppSpace m:term:max : term =>
  `(Fml.Valid (Fml.allArgs (call_part% 0 transferCall) (FunContract.obligation
    (call_part% 1 transferCall) (call_part% 2 transferCall) $req $ens $m)))

/-- `ensures`: the debit and the credit of distinct accounts, a self-transfer's
unchanged balance. -/
abbrev transferEns : Fml HardhatToken (Olds ++ [.val .uint, .val .uint]) :=
  cdlIn![address se1, uint se2, old, oldNet]{
  (msg.sender != se1 →
    find(storage, balances[msg.sender]) = find(old, balances[msg.sender]) - se2 ∧
      find(storage, balances[se1]) = find(old, balances[se1]) + se2) ∧
  (msg.sender == se1 →
    find(storage, balances[msg.sender]) = find(old, balances[msg.sender])) }

/-- The frame: every other balance, `totalSupply` and `owner`. -/
abbrev transferFrame : Fml HardhatToken (Olds ++ [.val .uint, .val .uint]) :=
  cdlIn![address se1, uint se2, old, oldNet]{
  (∀ address k; (k != msg.sender ∧ k != se1 →
    find(storage, balances[k]) = find(old, balances[k]))) ∧
    find(storage, totalSupply) = find(old, totalSupply) ∧
    find(storage, owner) = find(old, owner) }

/-- `msg.sender != to && amount <= balances[msg.sender] && balances[to] + amount <=
type(uint).max → ⟨ transfer(to, amount); ⟩`: the debit, the credit and the frame. -/
theorem transfer_distinct : transferObl%
    cdlIn![address se1, uint se2]{
      msg.sender != se1 ∧ se2 <= balances[msg.sender] ∧
        balances[se1] + se2 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 }
    (.and transferEns transferFrame) .diamond := by
  sol_symex; sol_close

/-- `msg.sender == to && amount <= balances[msg.sender] → ⟨ transfer(to, amount); ⟩
balances[msg.sender] == \old(balances[msg.sender])` and the frame: the debit comes first, so the credit restores the balance.
`sol_close` leaves the premise `msg.sender = se1` unsubstituted, its two keys apart:
its steps, with the substitution after the evaluation. -/
theorem transfer_self : transferObl%
    cdlIn![address se1, uint se2]{ msg.sender == se1 ∧ se2 <= balances[msg.sender] }
    (.and transferEns transferFrame) .diamond := by
  sol_symex
  sol_close_unwrap
  intro σ
  sol_close_eval
  intro n _ _ m _ _ hs _
  subst hs
  simp only [Subtype.eta]
  sol_close_saturate
  all_goals (try sol_close_landed)
  all_goals try (intros; sol_close_reads_all)
  all_goals (repeat' (first | intro _ | apply And.intro))
  all_goals sol_close_finish

/-- `!(amount <= balances[msg.sender]) → [ transfer(to, amount); ] false`: without the
funds, `transfer` does not return. -/
theorem transfer_noFunds : transferObl%
    cdlIn![address se1, uint se2]{ ¬(se2 <= balances[msg.sender]) } .ff .box := by
  sol_symex; sol_close

/-- `msg.sender != to && !(balances[to] + amount <= type(uint).max) →
[ transfer(to, amount); ] false`: where the credit overflows, `transfer` does not return. -/
theorem transfer_overflow : transferObl%
    cdlIn![address se1, uint se2]{
      msg.sender != se1 ∧
        ¬(balances[se1] + se2 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935) }
    .ff .box := by
  sol_symex; sol_close

/-- `requires amount <= balances[msg.sender] && (msg.sender != to -> balances[to] +
amount <= type(uint).max); ensures msg.sender != to -> balances[msg.sender] ==
\old(balances[msg.sender]) - amount && balances[to] == \old(balances[to]) + amount;
ensures msg.sender == to -> balances[msg.sender] == \old(balances[msg.sender]);
assignable balances[msg.sender], balances[to];`, a revert otherwise. -/
theorem transfer_total {Γ : Ctx} :
    TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 transferCall)
      cdlIn![address se1, uint se2]{
        se2 <= balances[msg.sender] ∧
          (msg.sender != se1 →
            balances[se1] + se2 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935) }
      transferEns transferFrame := by
  suffices h : TotalSpec (call_part% 1 transferCall) _ _ _ _ from ⟨h.normal, h.revert⟩
  refine TotalSpec.ofValid' (args := call_part% 0 transferCall)
    (fun σ to amount h => ?_) (fun σ to amount h => ?_)
  · exact (Classical.em _).elim (fun hs => transfer_self σ to amount ⟨hs, h.1⟩)
      (fun hs => transfer_distinct σ to amount ⟨hs, h.1, h.2 hs⟩)
  · refine (Classical.em _).elim (fun hf => ?_) (transfer_noFunds σ to amount)
    exact transfer_overflow σ to amount (Classical.byContradiction fun ho =>
      h ⟨hf, fun hs => Classical.byContradiction fun hb => ho ⟨hs, hb⟩⟩)

/-- `requires true; ensures \result == balances[account]; assignable \nothing;`:
`balanceOf` always returns. -/
theorem balanceOf_total :
    TotalSpec (call_part% 1 balanceOfCall) (call_part% 2 balanceOfCall)
      cdlIn![address se1]{ true }
      cdlIn![address se1, old, oldNet, uint res]{ res = find(old, balances[se1]) }
      cdlIn![address se1, old, oldNet, uint res]{
        (∀ address k; find(storage, balances[k]) = find(old, balances[k])) ∧
          find(storage, totalSupply) = find(old, totalSupply) ∧
          find(storage, owner) = find(old, owner) } := by
  refine TotalSpec.ofValid' (args := call_part% 0 balanceOfCall) ?_ ?_ <;> (sol_symex; sol_close)

/-- `msg.sender != r && balances[msg.sender] == 5 && balances[r] == 7 → ⟨ transfer(r, 3); ⟩
balances[msg.sender] == 2 && balances[r] == 10`: the call returns, by `transfer_total`
at the diamond. -/
theorem transferReturns : ⊨ᶠ dl!{
    msg.sender != r ∧ balances[msg.sender] == 5 ∧ balances[r] == 7 →
      ⟨ transfer(r, 3); ⟩ (balances[msg.sender] == 2 ∧ balances[r] == 10) } := by
  total_contract .nonpayable transfer_total
  all_goals (sol_symex; sol_close)

/-- `msg.sender != r && b == balances[r] → [ transfer(r, amount); ] balances[r] == b + amount`,
by `transfer_total` at the box: neither funds nor headroom owed, since `transfer` reverts
without them. -/
theorem transferBox : ⊨ᶠ dl!{
    msg.sender != r ∧ b == balances[r] →
      [ transfer(r, amount); ] balances[r] == b + amount } := by
  total_contract .nonpayable transfer_total
  all_goals (sol_symex; sol_close)

/-! ## Control: the overflow condition is needed -/

/-- `transfer(1, 1)` called by account `0` holding `1`, account `1` holding `type(uint).max`. -/
def fullState : State HardhatToken [.val .uint, .val .uint] :=
  (((State.init HardhatToken).withStorage
    (.cons (.prim (PrimTy.dflt .uint)) (.cons (.prim (PrimTy.dflt .uint))
      (.cons (.map (.cons (PrimTy.ofLit .uint 0 rfl) (.prim (PrimTy.ofLit .uint 1 rfl))
        (.cons (PrimTy.ofLit .uint 1 rfl) (.prim (PrimTy.ofLit .uint
          115792089237316195423570985008687907853269984665640564039457584007913129639935 rfl)) .nil))
        (.prim (PrimTy.dflt .uint))) .nil)))).push (t := .val .uint) (PrimTy.ofLit .uint 1 rfl)).push
          (t := .val .uint) (PrimTy.ofLit .uint 1 rfl)

/-- The caller has the funds… -/
theorem fullState_funds :
    holds fullState cdlIn![address se1, uint se2]{ se2 <= balances[msg.sender] } := by
  rw [holds_eq]; decide +kernel

/-- …and the body, run from there, reverts. -/
theorem fullState_reverts :
    Prog.run ((CallRet.none (Γ := [])).enterT fullState).st (call_part% 2 transferCall) =
      .error .revert := by
  have h : (match Prog.run ((CallRet.none (Γ := [])).enterT fullState).st
      (call_part% 2 transferCall) with | .error .revert => true | _ => false) = true := by
    decide +kernel
  split at h
  · assumption
  · cases h

/-- `transfer_total` with only `amount <= balances[msg.sender]` required is no total
specification: `fullState` meets it and the call reverts. -/
theorem not_total_without_overflow {Γ : Ctx} :
    ¬ TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 transferCall)
      cdlIn![address se1, uint se2]{ se2 <= balances[msg.sender] }
      transferEns transferFrame :=
  TotalSpec.not_of_reverts fullState fullState_funds ⟨.revert, fullState_reverts, .inl rfl⟩

/-- info: 'Solidity.Examples.TotalSpecs.HardhatToken.transfer_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms transfer_total

/-- info: 'Solidity.Examples.TotalSpecs.HardhatToken.balanceOf_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms balanceOf_total

/-- info: 'Solidity.Examples.TotalSpecs.HardhatToken.transferReturns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms transferReturns

/-- info: 'Solidity.Examples.TotalSpecs.HardhatToken.transferBox' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms transferBox

/-- info: 'Solidity.Examples.TotalSpecs.HardhatToken.not_total_without_overflow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms not_total_without_overflow

end Solidity.Examples.TotalSpecs.HardhatToken
