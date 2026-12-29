import Solidity.Examples.Benchmark.Governance.AccessControl
import Solidity.Examples.TotalSpecs.Support

/-!
# Total specifications of AccessControl's `grantRole`, `revokeRole`, `renounceRole`

Over the port `Examples/Benchmark/Governance/AccessControl.lean`, unchanged.
`requires` is the function's leading `require`; `ensures` is the port's first
`ensures` clause: that check, read in the old state where it reads storage,
and the new membership.  The check is repeated because at the box a total
specification owes no `requires` (`TotalSpec.boxTrue`).  The frame is every
other membership and every admin role.

`sol_symex; sol_close` does not close the diamond half: `sol_spec_prep`
leaves one goal, the two-key frame over the write, which `members_frame`
proves.  The revert half is the leading `require` alone
(`revertSpec_of_head`): `TotalSpec.ofValid'` reads no `if`
(`Stmt.revOnly`).  The specifications give the port's three obligations it
records as unknown, as valid formulas (`⊨ᶠ`), not as derivations (`⊢`).
-/

namespace Solidity.Examples.TotalSpecs.AccessControl

open scoped Scoped
open Solidity.Examples.TotalSpecs.Support
open Solidity.Examples.Benchmark.Governance.AccessControl

local instance : InContract := ⟨AccessControl⟩

/-! ## The frame of a write at two keys -/

/-- `members[r][a]`, the storage reference. -/
abbrev memberRef (r a : PrimTy.uint.Denote) : SRef AccessControl (.prim .bool) :=
  (SRef.ofRoot "members" rfl).append (.key r (.key a .nil))

/-- **Writing `members[role][account]` keeps `members[r][a]`** whenever `r`
differs from `role` or `a` from `account` (`Storage.find_save_frame`). -/
theorem members_frame {st st' : Storage AccessControl} {role account r a : PrimTy.uint.Denote}
    {v : SVal (.prim .bool)} (hw : st.write (memberRef role account) v = some st')
    (h : r ≠ role ∨ a ≠ account) : st'.find (memberRef r a) = st.find (memberRef r a) := by
  refine Storage.find_save_frame (r := memberRef role account) (v := v) ?_ ?_
  · simp only [CloseS.labels_append, CloseS.labels_ofRoot, Path.labels, List.cons_append,
      List.nil_append, CloseS.diverges_cons, Semantics.Selector.key.injEq, CloseS.sigma_key_eq]
    grind
  · simpa only [Storage.write, SVal.isPrim, if_true] using hw

/-! ## Two facts on total specifications -/

/-- A total specification of a callee with no return variable does not
depend on how the call returns: `f();` as a program writes it
(`CallRet.none`) or as `spec!{f}` does (`CallRet.rets .nil`). -/
theorem totalSpec_ret {C : Contract} {Γ Γ' Γ₁ Γ₂ ps Γf : Ctx} {ret : CallRet Γ [] Γ'}
    {body : Prog C ps Γf} {req : Fml C ps} {ens frame : Fml C (Olds ++ ps)}
    (h : TotalSpec (rs := []) ret body req ens frame) (ret' : CallRet Γ₁ [] Γ₂) :
    TotalSpec (rs := []) ret' body req ens frame := by
  have key : ∀ {Δ Δ' : Ctx} (r : CallRet Δ [] Δ') (σ : State C ps), (r.enterT σ).st = σ := by
    intro Δ Δ' r σ
    cases r with
    | none => rfl
    | rets bs => cases bs; rfl
  refine ⟨fun σ hq => ?_, fun σ hq => ?_⟩
  · have hn := h.normal σ hq
    rw [key] at hn ⊢
    exact hn
  · have hr := h.revert σ hq
    rw [key] at hr ⊢
    exact hr

/-- Where the first statement alone reverts, the body reverts. -/
theorem revertSpec_of_head {C : Contract} {Γ rs Γ' ps Γ₁ Γf : Ctx} {ret : CallRet Γ rs Γ'}
    {s : Stmt C (rs ++ ps) Γ₁} {P : Prog C Γ₁ Γf} {req : Fml C ps}
    (h : RevertSpec ret (.cons s .nil) req) : RevertSpec ret (.cons s P) req := by
  intro σ hq
  obtain ⟨e, he, hr⟩ := h σ hq
  refine ⟨e, ?_, hr⟩
  change TRun.seq s.runR (Prog.runR .nil) _ = _ at he
  show TRun.seq s.runR P.runR _ = _
  unfold TRun.seq at he ⊢
  cases hs : s.runR (ret.enterT σ).st with
  | ok o => rw [hs] at he; cases he
  | error e' => rw [hs] at he; cases he; rfl

/-! ## The specifications -/

/-- The frame: every other membership and every admin role is kept. -/
abbrev othersKept : Fml AccessControl (Olds ++ [.val .uint, .val .uint]) :=
  cdlIn![uint role, uint account, old, oldNet]{
    (∀ uint r; ∀ uint a; ((r != role ∨ a != account) →
      find(storage, members[r][a]) = find(old, members[r][a]))) ∧
    (∀ uint r; find(storage, adminRole[r]) = find(old, adminRole[r])) }

/-- `members_total call`: the diamond half of the called function by the
strategy and `members_frame`, the revert half by its leading `require`. -/
local macro "members_total " c:ident : tactic => `(tactic|
  (refine totalSpec_ret (ret := call_part% 1 $c)
    ⟨FunContract.ofValid' (args := call_part% 0 $c) ?_,
      revertSpec_of_head (TotalSpec.ofValid' (args := call_part% 0 $c)
        (ens := .tt) (frame := .tt) ?_ ?_).revert⟩ _
   · unfold othersKept
     sol_symex; sol_merge; sol_spec_prep
     refine congrArg (fun x : Option (SVal (.prim .bool)) => (x.getD (.prim false)).view) ?_
     refine members_frame ‹_› ?_
     grind
   all_goals (sol_symex; sol_close)))

def grantCall : Fml AccessControl [] := dl!{ [ grantRole(role, account); ] true }

/-- `requires members[adminRole[role]][msg.sender]; ensures \old(members[adminRole[role]][msg.sender]) &&
members[role][account];
assignable members[role][account];`, a revert otherwise, of `function
grantRole(uint256 role, address account)`. -/
theorem grant_total {Γ Γ' : Ctx} {ret : CallRet Γ [] Γ'} :
    TotalSpec ret (call_part% 2 grantCall)
      cdlIn![uint role, uint account]{ members[adminRole[role]][msg.sender] = true }
      cdlIn![uint role, uint account, old, oldNet]{
        find(old, members[find(old, adminRole[role])][msg.sender]) = true ∧
          find(storage, members[role][account]) = true }
      othersKept := by
  members_total grantCall

def revokeCall : Fml AccessControl [] := dl!{ [ revokeRole(role, account); ] true }

/-- `requires members[adminRole[role]][msg.sender]; ensures \old(members[adminRole[role]][msg.sender]) &&
!members[role][account];
assignable members[role][account];`, a revert otherwise, of `function
revokeRole(uint256 role, address account)`. -/
theorem revoke_total {Γ Γ' : Ctx} {ret : CallRet Γ [] Γ'} :
    TotalSpec ret (call_part% 2 revokeCall)
      cdlIn![uint role, uint account]{ members[adminRole[role]][msg.sender] = true }
      cdlIn![uint role, uint account, old, oldNet]{
        find(old, members[find(old, adminRole[role])][msg.sender]) = true ∧
          ¬ find(storage, members[role][account]) = true }
      othersKept := by
  members_total revokeCall

def renounceCall : Fml AccessControl [] := dl!{ [ renounceRole(role, account); ] true }

/-- `requires account == msg.sender; ensures account == msg.sender &&
!members[role][account];
assignable members[role][account];`, a revert otherwise, of `function
renounceRole(uint256 role, address account)`. -/
theorem renounce_total {Γ Γ' : Ctx} {ret : CallRet Γ [] Γ'} :
    TotalSpec ret (call_part% 2 renounceCall)
      cdlIn![uint role, uint account]{ account = msg.sender }
      cdlIn![uint role, uint account, old, oldNet]{
        account = msg.sender ∧
          ¬ find(storage, members[role][account]) = true }
      othersKept := by
  members_total renounceCall

/-! ## Both branches

The membership has the target value already, or the call changes it: from
either the call returns with the target value. -/

/-- `grantRole` changes the membership. -/
theorem grant_changes : ⊨ᶠ dl!{ members[adminRole[r]][msg.sender] = true ∧ ¬ members[r][a] = true →
    ⟨ grantRole(r, a); ⟩ members[r][a] = true } := by
  total_contract .nonpayable grant_total <;> (sol_symex; sol_merge; sol_close)

/-- `grantRole` finds the target value there. -/
theorem grant_keeps : ⊨ᶠ dl!{ members[adminRole[r]][msg.sender] = true ∧ members[r][a] = true →
    ⟨ grantRole(r, a); ⟩ members[r][a] = true } := by
  total_contract .nonpayable grant_total <;> (sol_symex; sol_merge; sol_close)

/-- `revokeRole` changes the membership. -/
theorem revoke_changes : ⊨ᶠ dl!{ members[adminRole[r]][msg.sender] = true ∧ members[r][a] = true →
    ⟨ revokeRole(r, a); ⟩ ¬ members[r][a] = true } := by
  total_contract .nonpayable revoke_total <;> (sol_symex; sol_merge; sol_close)

/-- `revokeRole` finds the target value there. -/
theorem revoke_keeps : ⊨ᶠ dl!{ members[adminRole[r]][msg.sender] = true ∧ ¬ members[r][a] = true →
    ⟨ revokeRole(r, a); ⟩ ¬ members[r][a] = true } := by
  total_contract .nonpayable revoke_total <;> (sol_symex; sol_merge; sol_close)

/-- `renounceRole` changes the membership. -/
theorem renounce_changes : ⊨ᶠ dl!{ members[r][msg.sender] = true →
    ⟨ renounceRole(r, msg.sender); ⟩ ¬ members[r][msg.sender] = true } := by
  total_contract .nonpayable renounce_total <;> (sol_symex; sol_merge; sol_close)

/-- `renounceRole` finds the target value there. -/
theorem renounce_keeps : ⊨ᶠ dl!{ ¬ members[r][msg.sender] = true →
    ⟨ renounceRole(r, msg.sender); ⟩ ¬ members[r][msg.sender] = true } := by
  total_contract .nonpayable renounce_total <;> (sol_symex; sol_merge; sol_close)

/-! ## The port's box obligations

Each by the box use rule (`useTotalBoxC`, over `TotalSpec.boxTrue`). -/

/-- The port's `grantRole_obligation`, recorded there as unknown, is valid. -/
theorem grantRole_port : ⊨ᶠ grantRole_obligation := by
  show ⊨ᶠ spec!{ grantRole }
  total_contract .nonpayable grant_total
  · sol_symex; sol_close
  · sol_symex; sol_merge; sol_spec_close

/-- The port's `revokeRole_obligation`, recorded there as unknown, is valid. -/
theorem revokeRole_port : ⊨ᶠ revokeRole_obligation := by
  show ⊨ᶠ spec!{ revokeRole }
  total_contract .nonpayable revoke_total
  · sol_symex; sol_close
  · sol_symex; sol_merge; sol_spec_close

/-- The port's `renounceRole_obligation`, recorded there as unknown, is valid. -/
theorem renounceRole_port : ⊨ᶠ renounceRole_obligation := by
  show ⊨ᶠ spec!{ renounceRole }
  total_contract .nonpayable renounce_total
  · sol_symex; sol_close
  · sol_symex; sol_merge; sol_spec_close

/-! ## Control -/

/-- With `requires true`, `grantRole` has no total specification, whatever its
`ensures` and frame: from the empty storage the caller is no admin of role
`0`, and the call reverts. -/
theorem grant_true_not_total {Γ Γ' : Ctx} {ret : CallRet Γ [] Γ'}
    {ens frame : Fml AccessControl (Olds ++ [.val .uint, .val .uint])} :
    ¬ TotalSpec (rs := []) ret (call_part% 2 grantCall) cdlIn![uint role, uint account]{ true }
      ens frame :=
  TotalSpec.not_of_reverts (((State.init _).push (t := .val .uint) ⟨0, rfl⟩).push
    (t := .val .uint) ⟨0, rfl⟩) trivial (grant_total.revert _ (by
      rw [holds_eq]; decide +kernel))

/-- info: 'Solidity.Examples.TotalSpecs.AccessControl.members_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms members_frame
/-- info: 'Solidity.Examples.TotalSpecs.AccessControl.grant_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms grant_total
/-- info: 'Solidity.Examples.TotalSpecs.AccessControl.revoke_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms revoke_total
/-- info: 'Solidity.Examples.TotalSpecs.AccessControl.renounce_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms renounce_total
/-- info: 'Solidity.Examples.TotalSpecs.AccessControl.grantRole_port' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms grantRole_port
/-- info: 'Solidity.Examples.TotalSpecs.AccessControl.revokeRole_port' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms revokeRole_port
/-- info: 'Solidity.Examples.TotalSpecs.AccessControl.renounceRole_port' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms renounceRole_port
/-- info: 'Solidity.Examples.TotalSpecs.AccessControl.grant_true_not_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms grant_true_not_total
/-- info: 'Solidity.Examples.TotalSpecs.AccessControl.grant_changes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms grant_changes
/-- info: 'Solidity.Examples.TotalSpecs.AccessControl.grant_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms grant_keeps
/-- info: 'Solidity.Examples.TotalSpecs.AccessControl.revoke_changes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms revoke_changes
/-- info: 'Solidity.Examples.TotalSpecs.AccessControl.revoke_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms revoke_keeps
/-- info: 'Solidity.Examples.TotalSpecs.AccessControl.renounce_changes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms renounce_changes
/-- info: 'Solidity.Examples.TotalSpecs.AccessControl.renounce_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms renounce_keeps

end Solidity.Examples.TotalSpecs.AccessControl
