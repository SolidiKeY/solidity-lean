import Solidity.Examples.Benchmark.Tokens.ERC1155
import Solidity.Examples.TotalSpecs.Support
import Solidity.Taclets.Loops.LoopRun

/-! Total specifications of the ERC1155 approval setters and getters, a two-key
mapping: where `requires` holds the call returns with `ensures` and the frame,
otherwise it reverts.  `address(0)` is the word `0`, so `operator != address(0)`
reads `se2 != 0` in a formula.  `_update` is not covered. -/

namespace Solidity.Examples.TotalSpecs.ERC1155Approvals

open scoped Scoped
open Solidity.Examples.Benchmark.Tokens.ERC1155
open Taclets.LoopRun (run_cons_error)
local instance : InContract := ⟨ERC1155⟩

def setCoreCall : Fml ERC1155 [] := dl!{ [ _setApprovalForAll(o, p, true); ] true }
def setCall : Fml ERC1155 [] := dl!{ [ setApprovalForAll(p, true); ] true }
def balanceCall : Fml ERC1155 [] := dl!{ [ uint r; r = balanceOf(a, t); ] true }
def approvedCall : Fml ERC1155 [] := dl!{ [ bool r; r = isApprovedForAll(o, p); ] true }

/-- `sol_symex; sol_close`, and the leaf the closer leaves: a storage read at
two keys that are not both the written ones (`diverges_cons` at each key). -/
local macro "two_key_close" : tactic => `(tactic|
  (sol_symex
   sol_spec_prep
   all_goals first
     | sol_spec_finish
     | (intros
        rename ∀ {W : Ty} (_ : SRef ERC1155 W), _ → _ => frame
        rw [frame _ (by
          simp only [CloseS.labels_ofRoot, CloseS.labels_append, Path.labels,
            List.cons_append, List.nil_append, CloseS.diverges_cons]
          grind)])))

/-! ## Helpers -/

/-- A false `require` reverts. -/
theorem run_require_false {C : Contract} {Γ : Ctx} {σ : State C Γ} {c : Val C Γ .bool}
    (h : c.evalT σ = .ok false) : Stmt.run σ (.require c) = .error .revert := by
  show TRun.require c σ = _
  simp only [TRun.require, h]
  rfl

/-- A taclet on a valid formula (`Hyps.wrap_step`), its premise left: a leaf of
`Proves` has no modality, so a call past a block meets its total specification
(`useTotalC`) here. -/
theorem valid_step {C : Contract} {Γ Γ' Γ₁ Γ₂ : Ctx} (H : Hyps C [] Γ) {k : Nat} {m : Modality}
    {s : Stmt C Γ Γ'} {p : Premise C Γ Γ'} (t : Taclet C k m s p) {ω : Prog C Γ' Γ₁}
    {κ : Frames C Γ₁ Γ₂} {φ : Fml C Γ₂} (h : Fml.Valid (H.wrap (p.fml m ω κ φ))) :
    Fml.Valid (H.wrap (.modal m (.cons s ω) κ φ)) :=
  fun σ => H.wrap_step Stmt.sound t.step_eq σ (h σ)

/-- A total specification reads its return only through the frame the callee is
entered with, so it moves to any return entering the same one: another context or
target, and `spec!{ f }`'s call of a void `f` to no targets (`CallRet.rets .nil`). -/
theorem change_ret {C : Contract} {Γ Γ' Δ Δ' rs ps Γf : Ctx} {ret : CallRet Γ rs Γ'}
    {ret' : CallRet Δ rs Δ'} {body : Prog C (rs ++ ps) Γf} {req : Fml C ps}
    {ens frame : Fml C (rs ++ (Olds ++ ps))} (h : TotalSpec ret body req ens frame)
    (he : ret'.enterT (C := C) (ps := ps) = ret.enterT := by rfl) :
    TotalSpec ret' body req ens frame := by
  refine ⟨?_, ?_⟩
  · unfold FunContract
    rw [he]
    exact h.normal
  · unfold RevertSpec
    rw [he]
    exact h.revert

/-! ## The setters -/

/-- `requires operator != address(0); ensures _operatorApprovals[owner][operator]
== approved && operator != address(0); assignable
_operatorApprovals[owner][operator];`, a revert otherwise, of `_setApprovalForAll(owner, operator, approved)`, for a call in
any context `Γ`.  The frame keeps every other approval pair and every balance. -/
theorem setCore_total {Γ : Ctx} :
    TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 setCoreCall)
      cdlIn![uint se1, uint se2, bool se3]{ se2 != 0 }
      cdlIn![uint se1, uint se2, bool se3, old, oldNet]{
        find(storage, _operatorApprovals[se1][se2]) = se3 ∧ se2 != 0 }
      cdlIn![uint se1, uint se2, bool se3, old, oldNet]{
        (∀ uint k; ∀ uint j; ((k != se1 ∨ j != se2) →
          find(storage, _operatorApprovals[k][j]) = find(old, _operatorApprovals[k][j]))) ∧
          (∀ uint k; ∀ uint j; find(storage, _balances[k][j]) = find(old, _balances[k][j])) } := by
  refine ⟨FunContract.ofValid (holds_allArgs (call_part% 0 setCoreCall) ?_),
    fun σ hn => ⟨.revert, run_cons_error (run_require_false ?_), .inl rfl⟩⟩
  · two_key_close
  · have key : ∀ τ : State ERC1155 [.val .bool, .val .uint, .val .uint],
        τ.env.2.1 = PrimTy.uint.ofLit 0 (by decide) →
        Val.evalT τ (.binop .neB rfl rfl (.simple (.local (.there .here)))
          (.simple (.lit 0 rfl))) = .ok false := by
      intro τ h
      show (do
        let x ← (Except.ok τ.env.2.1 : TRes _)
        _) = _
      rw [h]
      rfl
    refine key _ ?_
    false_or_by_contra
    rename_i h
    exact hn fun e => h (Option.some.inj e)

/-- `requires operator != address(0); ensures
_operatorApprovals[msg.sender][operator] == approved && operator != address(0); assignable
_operatorApprovals[msg.sender][operator];`, a revert otherwise, of
`setApprovalForAll(operator, approved)`, for a call in any context `Γ`.  The inner call is by
`setCore_total`, in both halves. -/
theorem set_total {Γ : Ctx} :
    TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 setCall)
      cdlIn![uint se1, bool se2]{ se1 != 0 }
      cdlIn![uint se1, bool se2, old, oldNet]{
        find(storage, _operatorApprovals[msg.sender][se1]) = se2 ∧ se1 != 0 }
      cdlIn![uint se1, bool se2, old, oldNet]{
        (∀ uint k; ∀ uint j; ((k != msg.sender ∨ j != se1) →
          find(storage, _operatorApprovals[k][j]) = find(old, _operatorApprovals[k][j]))) ∧
          (∀ uint k; ∀ uint j; find(storage, _balances[k][j]) = find(old, _balances[k][j])) } := by
  refine ⟨FunContract.ofValid (holds_allArgs (call_part% 0 setCall) ?_), fun σ hn => ?_⟩
  · let H : Hyps ERC1155 [] _ := (((Hyps.nil.all (.fresh "se" 1) .uint).all
      (.fresh "se" 2) .bool).pre cdlIn![uint se1, bool se2]{ se1 != 0 }).upd .box snapOld
    refine valid_step H (k := 7) .blockEmpty ?_
    refine valid_step H (k := 7) .localValueDeclInitDrop ?_
    refine valid_step (H.bind _ _ _) (k := 7) .localValueAssign ?_
    refine useTotalC (H := (H.bind _ _ _).upd _ _) (μ := .nonpayable) setCore_total ?_ ?_
    · sol_symex; sol_close
    · sol_symex; sol_close
  · let τ : State ERC1155 [.val .uint, .val .bool, .val .uint] :=
      σ.push (t := .val .uint) σ.tx.msgSender
    obtain ⟨e, he, hr⟩ := setCore_total.revert.call_reverts "_setApprovalForAll" (σ := τ)
      (args := ((Args.nil.snoc .uint (.fresh "se" 4) (.simple (.local .here))).snoc .uint
        (.fresh "se" 5) (.simple (.local (.there (.there .here))))).snoc .bool
          (.fresh "se" 6) (.simple (.local (.there .here)))) rfl hn
    refine ⟨e, ?_, hr⟩
    refine (Prog.run_cons_ok (σ := σ) (o := ⟨τ, List.prefix_refl _⟩) rfl).trans ?_
    rw [run_cons_error he]
    rfl

/-! ## The getters -/

/-- `requires true; ensures \result == _balances[id][account]; assignable
\nothing;` of `balanceOf(account, id)`: it returns at every
argument, for a call in any context `Γ` to any target `res`. -/
theorem balance_total {Γ : Ctx} (r : Var) (res : Option (Idx Γ (.val .uint))) :
    TotalSpec (CallRet.val .uint r res) (call_part% 2 balanceCall)
      cdlIn![uint se1, uint se2]{ true }
      cdlIn![uint se1, uint se2, old, oldNet, uint r]{ r = find(old, _balances[se2][se1]) }
      cdlIn![uint se1, uint se2, old, oldNet, uint r]{
        (∀ uint k; ∀ uint j; find(storage, _operatorApprovals[k][j]) = find(old, _operatorApprovals[k][j])) ∧
          (∀ uint k; ∀ uint j; find(storage, _balances[k][j]) = find(old, _balances[k][j])) } := by
  refine change_ret (ret := call_part% 1 balanceCall) ?_
  refine TotalSpec.ofValid' (args := call_part% 0 balanceCall) ?_ ?_ <;> (sol_symex; sol_close)

/-- `requires true; ensures \result == _operatorApprovals[account][operator];
assignable \nothing;` of `isApprovedForAll(account, operator)`: it returns at
every argument, for a call in any context `Γ` to any target `res`. -/
theorem approved_total {Γ : Ctx} (r : Var) (res : Option (Idx Γ (.val .bool))) :
    TotalSpec (CallRet.val .bool r res) (call_part% 2 approvedCall)
      cdlIn![uint se1, uint se2]{ true }
      cdlIn![uint se1, uint se2, old, oldNet, bool r]{ r = find(old, _operatorApprovals[se1][se2]) }
      cdlIn![uint se1, uint se2, old, oldNet, bool r]{
        (∀ uint k; ∀ uint j; find(storage, _operatorApprovals[k][j]) = find(old, _operatorApprovals[k][j])) ∧
          (∀ uint k; ∀ uint j; find(storage, _balances[k][j]) = find(old, _balances[k][j])) } := by
  refine change_ret (ret := call_part% 1 approvedCall) ?_
  refine TotalSpec.ofValid' (args := call_part% 0 approvedCall) ?_ ?_ <;> (sol_symex; sol_close)

/-! ## The two setter obligations of the benchmark -/

/-- `spec!{ _setApprovalForAll }` is valid, by `setCore_total` at the box. -/
theorem setCore_valid : ⊨ᶠ setCore_obligation := by
  unfold setCore_obligation
  total_contract .nonpayable (change_ret (setCore_total (Γ := [])))
  all_goals (sol_symex; sol_close)

/-- `spec!{ setApprovalForAll }` is valid, by `set_total` at the box. -/
theorem set_valid : ⊨ᶠ set_obligation := by
  unfold set_obligation
  total_contract .nonpayable (change_ret (set_total (Γ := [])))
  all_goals (sol_symex; sol_close)

/-! ## A caller, and the control -/

/-- `operator != 0 → ⟨ _setApprovalForAll(owner, operator, approved); bool r;
r = isApprovedForAll(owner, operator); ⟩ r == approved`: the setter by
`setCore_total` at the diamond, the getter run in "post". -/
theorem setCore_then_read : ⊨ᶠ dl!{ ∀ uint o; ∀ uint p; ∀ bool b; (p != 0 →
    ⟨ _setApprovalForAll(o, p, b); bool r; r = isApprovedForAll(o, p); ⟩ r = b) } := by
  total_contract .nonpayable setCore_total
  all_goals (sol_symex; sol_close)

/-- `operator != 0 → ⟨ setApprovalForAll(operator, approved); bool r;
r = isApprovedForAll(msg.sender, operator); ⟩ r == approved`, with the setter
by `set_total` at the diamond. -/
theorem set_then_read : ⊨ᶠ dl!{ ∀ uint p; ∀ bool b; (p != 0 →
    ⟨ setApprovalForAll(p, b); bool r; r = isApprovedForAll(msg.sender, p); ⟩ r = b) } := by
  total_contract .nonpayable set_total
  all_goals (sol_symex; sol_close)

/-- A frame of `_setApprovalForAll` whose `operator` is `address(0)`. -/
def zeroOperator : State ERC1155 [.val .bool, .val .uint, .val .uint] :=
  (((State.init ERC1155).push (t := .val .uint) (PrimTy.uint.ofLit 0 (by decide))).push
    (t := .val .uint) (PrimTy.uint.ofLit 0 (by decide))).push (t := .val .bool) true

/-- With `requires true`, `_setApprovalForAll` has no total specification,
whatever its `ensures` and frame: at `operator == address(0)` it reverts. -/
theorem setCore_not_total_true (ens frame) :
    ¬ TotalSpec (CallRet.none (Γ := [])) (call_part% 2 setCoreCall)
      cdlIn![uint se1, uint se2, bool se3]{ true } ens frame :=
  TotalSpec.not_of_reverts zeroOperator trivial ⟨.revert, run_cons_error (run_require_false rfl), .inl rfl⟩

/-- info: 'Solidity.Examples.TotalSpecs.ERC1155Approvals.setCore_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms setCore_total
/-- info: 'Solidity.Examples.TotalSpecs.ERC1155Approvals.set_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms set_total
/-- info: 'Solidity.Examples.TotalSpecs.ERC1155Approvals.balance_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms balance_total
/-- info: 'Solidity.Examples.TotalSpecs.ERC1155Approvals.approved_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms approved_total
/-- info: 'Solidity.Examples.TotalSpecs.ERC1155Approvals.setCore_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms setCore_valid
/-- info: 'Solidity.Examples.TotalSpecs.ERC1155Approvals.set_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms set_valid
/-- info: 'Solidity.Examples.TotalSpecs.ERC1155Approvals.setCore_then_read' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms setCore_then_read
/-- info: 'Solidity.Examples.TotalSpecs.ERC1155Approvals.set_then_read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms set_then_read
/-- info: 'Solidity.Examples.TotalSpecs.ERC1155Approvals.setCore_not_total_true' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms setCore_not_total_true

end Solidity.Examples.TotalSpecs.ERC1155Approvals
