import Solidity.Examples.Benchmark.TokenExtensions.RoleMint
import Solidity.Examples.TotalSpecs.AllowanceDelta
import Solidity.Examples.TotalSpecs.ERC20
import Solidity.Examples.TotalSpecs.ERC20Capped
import Solidity.Examples.TotalSpecs.OZReentrancyGuard
/-!
# Total specifications of role-gated granting and minting

`grantRole`, `_mint` and `mint` of the port `Benchmark/TokenExtensions/RoleMint.lean`: where
its `requires` holds each returns with the promised state, and elsewhere it reverts. A `TotalSpec`'s
diamond alone would also accept an exhausted run (`Modality.onTHalt`); `grantRole_runs`,
`mintCore_runs` and `mint_runs` show that these three bodies halt only by a revert.

* `grantRole_total`: the caller has the admin role of the granted one.
* `mintCore_total`: the receiver is not zero and the new supply is a word. The credit is
  unchecked, so both word cases of the balance are in `ensures`.
* `mint_total`: both conditions of `_mint`, and the caller has the minter role.
* `grant_then_mint`: with `total_contract`, a caller with the admin role of the minter role grants
  itself that role and then mints under `_mint`'s bounds, at the diamond: exhaustion aside.
* `mint_port`: the port's obligation `mint_obligation`, by the same reading of the credit
  (`wrapped_credit`). `_mint`'s is `Benchmark.LeafExport.RoleMint.mint_proved`.
* `mint_not_total_without_role`: with `_mint`'s `requires` alone, no `ensures` and frame give a
  total specification of `mint`.

`TotalSpec.ofValid'` needs `Prog.revOnly`, which rejects calls, branches and plain assignments, so
the bodies' halting is `RevRuns` (`AllowanceDelta.lean`) and the parts are joined by
`total_of_parts`. The two word cases of the credit are `wrapped_credit` (`ERC20Capped.lean`).
-/

namespace Solidity.Examples.TotalSpecs.RoleMint

open Solidity.Examples.Benchmark.TokenExtensions.RoleMint
open TotalSpecs.AllowanceDelta (RevRuns contract_mono total_of_parts total_at_call)
open TotalSpecs.ERC20 (weaken)
open TotalSpecs.ERC20Capped (creditCases wordOp wrapped_credit)
open TotalSpecs.OZReentrancyGuard (ite_revertOnly totalSpec_of)
open scoped Scoped

section General
variable {C : Contract} {Γ Γ₁ Γ₂ Γ' rs ps Γf : Ctx}

/-- Where `requires` fails, a total specification is a box contract of `false`. -/
theorem revertContract {ret : CallRet Γ rs Γ'} {body : Prog C (rs ++ ps) Γf} {req : Fml C ps}
    {ens frame : Fml C (rs ++ (Olds ++ ps))} (h : TotalSpec ret body req ens frame) :
    FunContract ret body (.not req) .ff .box := by
  intro σ hσ
  obtain ⟨e, he, hr⟩ := h.revert σ hσ
  rw [he]; exact Modality.afterRunTR_box_of_revert hr

/-- A call's `requires`, its parts apart. -/
theorem preAnd (H : Hyps C [] Γ) {args : Args C Γ ps} {φ ψ : Fml C ps} {m : Modality}
    (h₁ : Fml.Valid (H.wrap (Fml.callPre args φ m))) (h₂ : Fml.Valid (H.wrap (Fml.callPre args ψ m))) :
    Fml.Valid (H.wrap (Fml.callPre args (.and φ ψ) m)) := fun σ =>
  H.wrap_and (χ := Fml.callPre args (.and φ ψ) m) (fun τ a b => by
    unfold Fml.callPre at a b ⊢
    rw [holds_modal_iff] at a b ⊢
    refine ⟨?_, a.2⟩
    have a := a.1; have b := b.1; revert a b
    split
    all_goals first | exact fun a b => And.intro a b | exact fun a _ => a) σ (h₁ σ) (h₂ σ)

open Lean Elab Tactic in
/-- `at_context f`: `apply f H`, `H` the context of the goal `⊨ᶠ φ` (`Recursion.goalParts`);
`total_contract`'s own reader of the context is private. -/
elab "at_context " f:term : tactic => withMainContext do
  let some (_, H, _) ← Recursion.goalParts (← getMainGoal) | throwError "at_context: expected `⊨ᶠ φ`"
  let H ← Term.exprToSyntax H
  evalTactic (← `(tactic| apply $f $H <;> try dsimp only [Hyps.wrap]))

end General

local instance : InContract := ⟨RoleMint⟩

/-- The calls whose inlined bodies the specifications are about. -/
def grantRoleCall : Fml RoleMint [] := dl!{ [ grantRole(role, account); ] true }
def mintCoreCall : Fml RoleMint [] := dl!{ [ _mint(account, amount); ] true }
def mintCall : Fml RoleMint [] := dl!{ [ mint(to, amount); ] true }

/-- `requires` of `_mint(se1, se2)`: a nonzero receiver, and a new supply that is a word. -/
abbrev mintReq : Fml RoleMint [.val .uint, .val .uint] := cdlIn![uint se1, uint se2]{
  se1 != 0 ∧ _totalSupply <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - se2 }
/-- The supply grows by the amount. -/
abbrev supplyEns : Fml RoleMint (Olds ++ [.val .uint, .val .uint]) := cdlIn![uint se1, uint se2, old, oldNet]{
  find(storage, _totalSupply) = find(old, _totalSupply) + se2 }
/-- The credit, where the new balance is a word and where it wraps. -/
abbrev creditEns : Fml RoleMint (Olds ++ [.val .uint, .val .uint]) := cdlIn![uint se1, uint se2, old, oldNet]{
  (find(old, _balances[se1]) <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - se2 →
    find(storage, _balances[se1]) = find(old, _balances[se1]) + se2) ∧
  (find(old, _balances[se1]) > 115792089237316195423570985008687907853269984665640564039457584007913129639935 - se2 →
    find(storage, _balances[se1]) = find(old, _balances[se1]) - (115792089237316195423570985008687907853269984665640564039457584007913129639935 - se2) - 1) }
/-- The credit as the body writes it. -/
abbrev creditW : Fml RoleMint (Olds ++ [.val .uint, .val .uint]) := cdlIn![uint se1, uint se2, old, oldNet]{
  find(storage, _balances[se1]) = find(old, _balances[se1]) +% se2 }
/-- Every other balance, every membership and every admin role are kept. -/
abbrev mintFrame : Fml RoleMint (Olds ++ [.val .uint, .val .uint]) := cdlIn![uint se1, uint se2, old, oldNet]{
  (∀ uint a; (a != se1 → find(storage, _balances[a]) = find(old, _balances[a]))) ∧
  (∀ uint r; ∀ uint a; find(storage, _members[r][a]) = find(old, _members[r][a])) ∧
  (∀ uint r; find(storage, _admin[r]) = find(old, _admin[r])) ∧
  find(storage, _minterRole) = find(old, _minterRole) }
/-- The caller has the minter role. -/
abbrev minterReq : Fml RoleMint [.val .uint, .val .uint] := cdlIn![uint se1, uint se2]{
  _members[_minterRole][msg.sender] == true }
/-- `requires` of `grantRole(se1, se2)`: the caller has the admin role of `se1`. -/
abbrev grantReq : Fml RoleMint [.val .uint, .val .uint] := cdlIn![uint se1, uint se2]{
  _members[_admin[se1]][msg.sender] == true }
/-- The account is a member. -/
abbrev grantEns : Fml RoleMint (Olds ++ [.val .uint, .val .uint]) := cdlIn![uint se1, uint se2, old, oldNet]{
  _members[se1][se2] == true }
/-- Every membership but `(se1, se2)`, every admin role, the supply and every balance are kept. -/
abbrev grantFrame : Fml RoleMint (Olds ++ [.val .uint, .val .uint]) := cdlIn![uint se1, uint se2, old, oldNet]{
  (∀ uint r; (r != se1 → ∀ uint a; find(storage, _members[r][a]) = find(old, _members[r][a]))) ∧
  (∀ uint r; ∀ uint a; (a != se2 → find(storage, _members[r][a]) = find(old, _members[r][a]))) ∧
  (∀ uint r; find(storage, _admin[r]) = find(old, _admin[r])) ∧
  find(storage, _minterRole) = find(old, _minterRole) ∧
  find(storage, _totalSupply) = find(old, _totalSupply) ∧
  (∀ uint a; find(storage, _balances[a]) = find(old, _balances[a])) }

/-! ## The wrapping credit -/

/-- The port's clauses at a leaf, from the credit as the body writes it (`wrapped_credit`).
`close_wrapped` (`SolmateERC20.lean`) does not serve: `sol_export` of `mint`'s leaf exceeds the
standard heartbeats. -/
theorem creditLeaf {Γ : Ctx} (H : Hyps RoleMint [] Γ) {A B D₁ D₂ E : Fml RoleMint Γ}
    {n o a : Tm RoleMint Γ (.val .uint)} {max one : PrimTy.uint.Denote}
    (hc : Fml.and D₁ D₂ = creditCases n o a max one)
    (hw : ∀ τ, holds τ (.eq n (wordOp .addW o a)) ↔ holds τ (creditCases n o a max one))
    (h : Fml.Valid (H.wrap (.and A (.and B (.and (.eq n (wordOp .addW o a)) E))))) :
    Fml.Valid (H.wrap (.and A (.and B (.and D₁ (.and D₂ E))))) := by
  refine fun σ => H.wrap_mono (φ := .and A (.and B (.and (.eq n (wordOp .addW o a)) E))) ?_ σ (h σ)
  intro τ h
  have d : holds τ (.and D₁ D₂) := hc ▸ (hw τ).1 h.2.2.1
  exact ⟨h.1, h.2.1, d.1, d.2, h.2.2.2⟩

/-! ## `grantRole` -/

theorem grantRole_runs : RevRuns (call_part% 2 grantRoleCall) := by
  rev_runs; exact .cons (fun σ => ite_revertOnly ((by rev_runs : RevRuns _) σ) ((by rev_runs : RevRuns _) σ)) (by rev_runs)
theorem grantRole_normal : ⊨ᶠ Fml.allArgs (call_part% 0 grantRoleCall) (FunContract.obligation (call_part% 1 grantRoleCall)
    (call_part% 2 grantRoleCall) grantReq (.and grantEns grantFrame) .diamond) := by
  sol_prove
theorem grantRole_revert : ⊨ᶠ Fml.allArgs (call_part% 0 grantRoleCall) (FunContract.obligation (call_part% 1 grantRoleCall)
    (call_part% 2 grantRoleCall) (.not grantReq) .ff .box) := by
  sol_prove

/-- `grantRole(role, account)`, exactly where the caller has the admin role of `role`: the account
is a member, and every other membership, every admin role, the supply and every balance are kept. -/
theorem grantRole_total {Γ : Ctx} :
    TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 grantRoleCall) grantReq grantEns grantFrame :=
  totalSpec_of (FunContract.ofValid' (args := call_part% 0 grantRoleCall) grantRole_normal) grantRole_runs
    (FunContract.ofValid' (args := call_part% 0 grantRoleCall) grantRole_revert)

/-! ## `_mint` -/

theorem mintCore_runs : RevRuns (call_part% 2 mintCoreCall) := by
  rev_runs
theorem mintCore_box : ⊨ᶠ Fml.allArgs (call_part% 0 mintCoreCall) (FunContract.obligation (call_part% 1 mintCoreCall)
    (call_part% 2 mintCoreCall) .tt (.and (.and supplyEns creditW) mintFrame) .box) := by
  sol_prove
theorem mintCore_returns : ⊨ᶠ Fml.allArgs (call_part% 0 mintCoreCall) (FunContract.obligation (call_part% 1 mintCoreCall)
    (call_part% 2 mintCoreCall) mintReq .tt .diamond) := by
  sol_symex; sol_close
theorem mintCore_revert : ⊨ᶠ Fml.allArgs (call_part% 0 mintCoreCall) (FunContract.obligation (call_part% 1 mintCoreCall)
    (call_part% 2 mintCoreCall) (.not mintReq) .ff .box) := by
  sol_symex; sol_close

/-- The box contract's clauses, its credit read in both word cases. -/
theorem mint_clauses {τ : State RoleMint (Olds ++ [.val .uint, .val .uint])}
    (h : holds τ (.and (.and supplyEns creditW) mintFrame)) :
    holds τ (.and (.and supplyEns creditEns) mintFrame) :=
  ⟨⟨h.1.1, (wrapped_credit τ rfl rfl rfl rfl rfl).1 h.1.2⟩, h.2⟩

/-- `_mint(account, amount)`, exactly where the account is not zero and the new supply is a word:
the supply and the credit in both word cases; every other balance and all roles are kept. -/
theorem mintCore_total {Γ : Ctx} : TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 mintCoreCall)
    mintReq (.and supplyEns creditEns) mintFrame :=
  total_at_call (total_of_parts mintCore_runs (FunContract.ofValid' mintCore_returns)
    (contract_mono (FunContract.ofValid' mintCore_box) fun _ => mint_clauses) (FunContract.ofValid' mintCore_revert))

/-! ## `mint` -/

theorem mint_runs : RevRuns (call_part% 2 mintCall) := by
  rev_runs
theorem mint_box : ⊨ᶠ Fml.allArgs (call_part% 0 mintCall) (FunContract.obligation (call_part% 1 mintCall)
    (call_part% 2 mintCall) .tt (.and (.and supplyEns creditW) mintFrame) .box) := by
  sol_prove
theorem mint_returns : ⊨ᶠ Fml.allArgs (call_part% 0 mintCall) (FunContract.obligation (call_part% 1 mintCall)
    (call_part% 2 mintCall) (.and minterReq mintReq) .tt .diamond) := by
  iterate 18 sol_step
  at_context fun H => valid_wrap_and (H := H)
  · total_contract .nonpayable (weaken (ens' := .tt) (frame' := .tt) mintCore_total fun _ _ => ⟨trivial, trivial⟩)
    · sol_prove
    · sol_symex; sol_close
  · sol_prove
theorem mint_revert : ⊨ᶠ Fml.allArgs (call_part% 0 mintCall) (FunContract.obligation (call_part% 1 mintCall)
    (call_part% 2 mintCall) (.not (.and minterReq mintReq)) .ff .box) := by
  iterate 18 sol_step
  at_context fun H => valid_wrap_and (H := H)
  · at_context fun H => useContractC_of_valid (H := H) (μ := .nonpayable) (revertContract mintCore_total)
    · sol_symex; sol_close
    · sol_symex; sol_close
  · sol_prove

/-- `mint(to, amount)`, exactly where the caller has the minter role and `_mint`'s `requires`
holds: `_mint`'s `ensures` and frame. -/
theorem mint_total {Γ : Ctx} : TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 mintCall)
    (.and minterReq mintReq) (.and supplyEns creditEns) mintFrame :=
  total_at_call (total_of_parts mint_runs (FunContract.ofValid' mint_returns)
    (contract_mono (FunContract.ofValid' mint_box) fun _ => mint_clauses) (FunContract.ofValid' mint_revert))

/-- The port's obligation for `mint`, every clause as written there. -/
theorem mint_port : ⊢ mint_obligation := by
  sol_prove
  sol_leaf_keep
  at_context creditLeaf
  · exact fun τ => wrapped_credit τ rfl rfl rfl rfl rfl
  · sol_prove

/-! ## A client -/

/-- What the client reads of `grantRole`: a grant of the minter role reaches the account. -/
abbrev grantRead : Fml RoleMint (Olds ++ [.val .uint, .val .uint]) := cdlIn![uint se1, uint se2, old, oldNet]{
  (se1 = find(old, _minterRole) → _members[_minterRole][se2] == true) ∧
  find(storage, _totalSupply) = find(old, _totalSupply) }
/-- What the client reads of `mint`: the supply, and that a minter stays one. -/
abbrev mintRead : Fml RoleMint (Olds ++ [.val .uint, .val .uint]) := cdlIn![uint se1, uint se2, old, oldNet]{
  find(storage, _totalSupply) = find(old, _totalSupply) + se2 ∧
  (find(old, _members[find(old, _minterRole)][msg.sender]) = true →
    find(storage, _members[find(storage, _minterRole)][msg.sender]) = true) }

theorem grantRead_of {τ : State RoleMint (Olds ++ [.val .uint, .val .uint])}
    (h : holds τ (.and grantEns grantFrame)) : holds τ (.and grantRead .tt) := by
  obtain ⟨e, f⟩ := h
  refine ⟨⟨?_, f.2.2.2.2.1⟩, trivial⟩
  have f := f.2.2.2.1
  simp only [holds, Tm.denote] at e f ⊢
  intro h; rw [f, ← h]; exact e

theorem mintRead_of {τ : State RoleMint (Olds ++ [.val .uint, .val .uint])}
    (h : holds τ (.and (.and supplyEns creditEns) mintFrame)) : holds τ (.and mintRead .tt) := by
  obtain ⟨e, f⟩ := h
  refine ⟨⟨e.1, ?_⟩, trivial⟩
  have q := f.2.2.2; have g := f.2.1
  simp only [holds, Tm.denote, Op2.denote, Op0.denote] at q g ⊢
  rw [q]; exact fun h => (g _ _).trans h

/-- Under `_mint`'s bounds, a caller with the admin role of the minter role grants itself the
minter role and then mints: at the diamond, neither call reverts, and if the program returns, the
supply has grown by the amount and the caller is a minter. An exhausted run is not excluded here. -/
theorem grant_then_mint : ⊨ᶠ dl!{
    _members[_admin[_minterRole]][msg.sender] == true ∧ to != 0 ∧ t == _totalSupply ∧
      t <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount →
    ⟨ grantRole(_minterRole, msg.sender); mint(to, amount); ⟩
      (_totalSupply == t + amount ∧ _members[_minterRole][msg.sender] == true) } := by
  total_contract .nonpayable (weaken (total_at_call grantRole_total) fun _ => grantRead_of)
  · sol_prove
  · iterate 5 sol_step
    total_contract .nonpayable (weaken (total_at_call mint_total) fun _ => mintRead_of)
    · refine preAnd _ ?_ ?_
      · sol_symex; sol_close
      · sol_symex; sol_close
    · sol_symex; sol_close

/-! ## Control -/

/-- The fresh state, entered by `mint(1, 0)`: nobody has a role. -/
def outsider : State RoleMint [.val .uint, .val .uint] :=
  (State.init RoleMint).withEnv (⟨0, by decide⟩, ⟨1, by decide⟩, ())

theorem outsider_bounds : holds outsider mintReq := by
  have h₁ : ¬ holds outsider cdlIn![uint se1, uint se2]{ se1 == 0 } :=
    fun h => absurd (Option.some.inj h) (by decide)
  have h₂ : holds outsider cdlIn![uint se1, uint se2]{
      _totalSupply <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - se2 } := by simp only [holds]; rfl
  exact ⟨h₁, h₂⟩

theorem outsider_no_minter : ¬ holds outsider minterReq := by
  intro h
  have e : (Tm.denote outsider (.app2 .find (.app0 .storage) (.app2 (.at .map) (.app2 (.at .map) (.app0 (.root "_members" rfl))
    (.app2 .find (.app0 .storage) (.app0 (.root "_minterRole" rfl)))) (.app0 (.env .msgSender)))) : Option Bool) = some false := by
    first | rfl | (decide +kernel)
  cases e.symm.trans h

/-- With `_mint`'s `requires` alone `mint` has no total specification: `outsider` meets `_mint`'s
bounds, and the call reverts there. -/
theorem mint_not_total_without_role (ens frame : Fml RoleMint (Olds ++ [.val .uint, .val .uint])) :
    ¬ TotalSpec (CallRet.none (Γ := [])) (call_part% 2 mintCall) mintReq ens frame :=
  TotalSpec.not_of_reverts outsider outsider_bounds
    (mint_total.revert outsider fun h => outsider_no_minter h.1)

-- The specifications, the client, the port's obligation and the control rest on the standard axioms only.
open Lean Elab Command in run_elab do
  for decl in [``grantRole_total, ``mintCore_total, ``mint_total, ``mint_port,
      ``grant_then_mint, ``mint_not_total_without_role] do
    let deps ← collectAxioms decl
    unless deps.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "unexpected logical dependencies of {decl}: {deps}"

end Solidity.Examples.TotalSpecs.RoleMint
