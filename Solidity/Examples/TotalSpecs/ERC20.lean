import Solidity.Examples.TotalSpecs.Benchmarks

/-! Total specifications of the ERC20 benchmark's `approve`, `transfer`, `transferFrom`, `_mint`
and `mint` (`_burn` is `Benchmarks.ERC20.burn_total`): where `requires` holds the call returns with
`ensures` and the frame, otherwise it reverts.  An upper bound is written `b <= max - amount`,
which cannot overflow.  The caller is a parameter, as in the port.  Then `approve` followed by
`transferFrom`, by their specifications, and a control: `transfer` without the recipient's bound
has no total specification. -/

namespace Solidity.Examples.TotalSpecs.ERC20

open Solidity.Examples.Benchmark.ERC20
open scoped Scoped

local instance : InContract := ⟨ERC20⟩

def approveCall : Fml ERC20 [] := dl!{ [ bool ok = approve(s, p, amount); ] true }
def transferCall : Fml ERC20 [] := dl!{ [ bool ok = transfer(s, r, amount); ] true }
def transferFromCall : Fml ERC20 [] := dl!{ [ bool ok = transferFrom(c, s, r, amount); ] true }
def mintInternalCall : Fml ERC20 [] := dl!{ [ _mint(t, amount); ] true }
def mintCall : Fml ERC20 [] := dl!{ [ mint(t, amount); ] true }

/-! ## Case splits

`sol_close` does not split on whether two symbolic keys are equal, so a
specification over `balanceOf[s]` and `balanceOf[r]` is proved by cases. -/

section Cases

variable {C : Contract} {Γ rs Γ' ps Γf : Ctx} {ret : CallRet Γ rs Γ'}
  {body : Prog C (rs ++ ps) Γf}

/-- A contract from its cases on `c`. -/
theorem contract_byCase {req : Fml C ps} {ens : Fml C (rs ++ (Olds ++ ps))} {m : Modality}
    (c : Fml C ps) (h : FunContract ret body (.and c req) ens m)
    (h' : FunContract ret body (.and (.not c) req) ens m) : FunContract ret body req ens m :=
  fun σ hσ => (Classical.em (holds σ c)).elim (fun hc => h σ ⟨hc, hσ⟩) (fun hc => h' σ ⟨hc, hσ⟩)

/-- A contract from its postcondition's two conjuncts, for a budget each. -/
theorem contract_and {req : Fml C ps} {A B : Fml C (rs ++ (Olds ++ ps))} {m : Modality}
    (h : FunContract ret body req A m) (h' : FunContract ret body req B m) :
    FunContract ret body req (.and A B) m := by
  intro σ hσ
  have a := h σ hσ
  have b := h' σ hσ
  revert a b
  cases (Prog.run (ret.enterT σ).st body).map fun o => o.st.drop body.ext with
  | ok _ => exact fun a b => ⟨⟨a.1, b.1⟩, a.2⟩
  | error _ => exact fun a _ => a

/-- `RevertSpec` from the box contract `¬requires → [ body ] false` of a
revert-only body (`TotalSpec.ofValid'` asks for that contract unsplit). -/
theorem revert_ofBox {req : Fml C ps} (h : FunContract ret body (.not req) .ff .box)
    (hb : body.revOnly = true := by rfl) : RevertSpec ret body req := by
  intro σ hn
  have h' := h σ hn
  have hr := Prog.run_revertOnly body hb (ret.enterT σ).st
  cases he : Prog.run (ret.enterT σ).st body with
  | ok o => rw [he] at h'; exact absurd h'.1 (fun hf => hf trivial)
  | error e => exact ⟨e, rfl, .inl (hr e he)⟩

/-- A total specification with a weaker `ensures` and frame, for a caller
that needs only some of its clauses. -/
theorem weaken {req : Fml C ps}
    {ens frame ens' frame' : Fml C (rs ++ (Olds ++ ps))}
    (h : TotalSpec ret body req ens frame)
    (hw : ∀ σ, holds σ (.and ens frame) → holds σ (.and ens' frame')) :
    TotalSpec ret body req ens' frame' :=
  ⟨fun σ hσ => Modality.afterRunTR_imp (h.normal σ hσ) fun _ => hw _, h.revert⟩

end Cases

/-! ## `approve` -/

/-- `requires true; ensures \result && allowance[sender][spender] == amount;
assignable allowance[sender][spender];`: `approve` always returns.
The allowance frame is `k != sender || j != spender` in two clauses, since `sol_close`
leaves the disjunction open. -/
theorem approve_total :
    TotalSpec (call_part% 1 approveCall) (call_part% 2 approveCall)
      cdlIn![uint s, uint p, uint amount]{ true }
      cdlIn![uint s, uint p, uint amount, old, oldNet, bool ok]{
        ok = true ∧ find(storage, allowance[s][p]) = amount }
      cdlIn![uint s, uint p, uint amount, old, oldNet, bool ok]{
        find(storage, totalSupply) = find(old, totalSupply) ∧
          (∀ uint k; find(storage, balanceOf[k]) = find(old, balanceOf[k])) ∧
          (∀ uint k; ∀ uint j; (k != s →
            find(storage, allowance[k][j]) = find(old, allowance[k][j]))) ∧
          (∀ uint k; ∀ uint j; (j != p →
            find(storage, allowance[k][j]) = find(old, allowance[k][j]))) } := by
  refine ⟨FunContract.ofValid' (args := call_part% 0 approveCall) ?_, fun _ h => absurd trivial h⟩
  sol_symex; sol_close

/-! ## `transfer` -/

/-- `requires amount <= balanceOf[sender] && (recipient != sender ==>
balanceOf[recipient] <= type(uint).max - amount);`. -/
abbrev transferReq : Fml ERC20 [.val .uint, .val .uint, .val .uint] :=
  cdlIn![uint s, uint r, uint amount]{
    amount <= balanceOf[s] ∧ (r != s → balanceOf[r] <=
      115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount) }

/-- `ensures \result`, and the balances move by `amount`, or stay at a
self-transfer. -/
abbrev transferEns : Fml ERC20 ([.val .bool] ++ (Olds ++ [.val .uint, .val .uint, .val .uint])) :=
  cdlIn![uint s, uint r, uint amount, old, oldNet, bool ok]{
    ok = true ∧
      (r != s → find(storage, balanceOf[s]) = find(old, balanceOf[s]) - amount ∧
        find(storage, balanceOf[r]) = find(old, balanceOf[r]) + amount) ∧
      (r == s → find(storage, balanceOf[s]) = find(old, balanceOf[s])) }

/-- The supply, every other balance and every allowance are kept. -/
abbrev transferFrame : Fml ERC20 ([.val .bool] ++ (Olds ++ [.val .uint, .val .uint, .val .uint])) :=
  cdlIn![uint s, uint r, uint amount, old, oldNet, bool ok]{
    find(storage, totalSupply) = find(old, totalSupply) ∧
      (∀ uint k; (k != s ∧ k != r → find(storage, balanceOf[k]) = find(old, balanceOf[k]))) ∧
      (∀ uint k; ∀ uint j; find(storage, allowance[k][j]) = find(old, allowance[k][j])) }

/-- The self-transfer, the case `sol_close` does not split on. -/
abbrev transferSelf : Fml ERC20 [.val .uint, .val .uint, .val .uint] :=
  cdlIn![uint s, uint r, uint amount]{ r == s }

theorem transfer_returns : FunContract (call_part% 1 transferCall) (call_part% 2 transferCall)
    transferReq (.and transferEns transferFrame) .diamond := by
  refine contract_byCase transferSelf (FunContract.ofValid' (args := call_part% 0 transferCall) ?_)
    (FunContract.ofValid' (args := call_part% 0 transferCall) ?_) <;> (sol_symex; sol_close)

theorem transfer_reverts : FunContract (call_part% 1 transferCall) (call_part% 2 transferCall)
    (.not transferReq) .ff .box := by
  refine contract_byCase transferSelf (FunContract.ofValid' (args := call_part% 0 transferCall) ?_)
    (FunContract.ofValid' (args := call_part% 0 transferCall) ?_) <;> (sol_symex; sol_close)

/-- `transfer` returns with `transferEns` and `transferFrame` where
`transferReq` holds, and reverts otherwise. -/
theorem transfer_total : TotalSpec (call_part% 1 transferCall) (call_part% 2 transferCall)
    transferReq transferEns transferFrame := ⟨transfer_returns, revert_ofBox transfer_reverts⟩

/-! ## `transferFrom` -/

/-- `transferReq` and `amount <= allowance[sender][caller]`. -/
abbrev transferFromReq : Fml ERC20 [.val .uint, .val .uint, .val .uint, .val .uint] :=
  cdlIn![uint c, uint s, uint r, uint amount]{
    amount <= allowance[s][c] ∧ amount <= balanceOf[s] ∧ (r != s → balanceOf[r] <=
      115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount) }

/-- `transferEns`, and the allowance is spent, also a maximal one. -/
abbrev transferFromEns : Fml ERC20
    ([.val .bool] ++ (Olds ++ [.val .uint, .val .uint, .val .uint, .val .uint])) :=
  cdlIn![uint c, uint s, uint r, uint amount, old, oldNet, bool ok]{
    ok = true ∧
      find(storage, allowance[s][c]) = find(old, allowance[s][c]) - amount ∧
      (r != s → find(storage, balanceOf[s]) = find(old, balanceOf[s]) - amount ∧
        find(storage, balanceOf[r]) = find(old, balanceOf[r]) + amount) ∧
      (r == s → find(storage, balanceOf[s]) = find(old, balanceOf[s])) }

/-- The supply, every other balance and every other allowance are kept. -/
abbrev transferFromFrame : Fml ERC20
    ([.val .bool] ++ (Olds ++ [.val .uint, .val .uint, .val .uint, .val .uint])) :=
  cdlIn![uint c, uint s, uint r, uint amount, old, oldNet, bool ok]{
    find(storage, totalSupply) = find(old, totalSupply) ∧
      (∀ uint k; (k != s ∧ k != r → find(storage, balanceOf[k]) = find(old, balanceOf[k]))) ∧
      (∀ uint k; ∀ uint j; (k != s →
        find(storage, allowance[k][j]) = find(old, allowance[k][j]))) ∧
      (∀ uint k; ∀ uint j; (j != c →
        find(storage, allowance[k][j]) = find(old, allowance[k][j]))) }

/-- The self-transfer, the case `sol_close` does not split on. -/
abbrev transferFromSelf : Fml ERC20 [.val .uint, .val .uint, .val .uint, .val .uint] :=
  cdlIn![uint c, uint s, uint r, uint amount]{ r == s }

theorem transferFrom_ens_self : FunContract (call_part% 1 transferFromCall)
    (call_part% 2 transferFromCall) (.and transferFromSelf transferFromReq)
    transferFromEns .diamond := by
  refine FunContract.ofValid' (args := call_part% 0 transferFromCall) ?_
  sol_symex; sol_close

theorem transferFrom_frame_self : FunContract (call_part% 1 transferFromCall)
    (call_part% 2 transferFromCall) (.and transferFromSelf transferFromReq)
    transferFromFrame .diamond := by
  refine FunContract.ofValid' (args := call_part% 0 transferFromCall) ?_
  sol_symex; sol_close

theorem transferFrom_ens_other : FunContract (call_part% 1 transferFromCall)
    (call_part% 2 transferFromCall) (.and (.not transferFromSelf) transferFromReq)
    transferFromEns .diamond := by
  refine FunContract.ofValid' (args := call_part% 0 transferFromCall) ?_
  sol_symex; sol_close

theorem transferFrom_frame_other : FunContract (call_part% 1 transferFromCall)
    (call_part% 2 transferFromCall) (.and (.not transferFromSelf) transferFromReq)
    transferFromFrame .diamond := by
  refine FunContract.ofValid' (args := call_part% 0 transferFromCall) ?_
  sol_symex; sol_close

theorem transferFrom_reverts_self : FunContract (call_part% 1 transferFromCall)
    (call_part% 2 transferFromCall)
    (.and transferFromSelf (.not transferFromReq)) .ff .box := by
  refine FunContract.ofValid' (args := call_part% 0 transferFromCall) ?_
  sol_symex; sol_close

theorem transferFrom_reverts_other : FunContract (call_part% 1 transferFromCall)
    (call_part% 2 transferFromCall)
    (.and (.not transferFromSelf) (.not transferFromReq)) .ff .box := by
  refine FunContract.ofValid' (args := call_part% 0 transferFromCall) ?_
  sol_symex; sol_close

/-- `transferFrom` returns with `transferFromEns` and `transferFromFrame`
where `transferFromReq` holds, and reverts otherwise. -/
theorem transferFrom_total : TotalSpec (call_part% 1 transferFromCall)
    (call_part% 2 transferFromCall)
    transferFromReq transferFromEns transferFromFrame :=
  ⟨contract_byCase _ (contract_and transferFrom_ens_self transferFrom_frame_self)
      (contract_and transferFrom_ens_other transferFrom_frame_other),
    revert_ofBox (contract_byCase _ transferFrom_reverts_self transferFrom_reverts_other)⟩

/-! ## `_mint` and `mint` -/

/-- `requires balanceOf[to] <= type(uint).max - amount && totalSupply <=
type(uint).max - amount; assignable balanceOf[to], totalSupply;`. -/
theorem mintInternal_total :
    TotalSpec (call_part% 1 mintInternalCall) (call_part% 2 mintInternalCall)
      cdlIn![uint t, uint amount]{
        balanceOf[t] <=
          115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount ∧
        totalSupply <=
          115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount }
      cdlIn![uint t, uint amount, old, oldNet]{
        find(storage, balanceOf[t]) = find(old, balanceOf[t]) + amount ∧
          find(storage, totalSupply) = find(old, totalSupply) + amount }
      cdlIn![uint t, uint amount, old, oldNet]{
        (∀ uint k; (k != t → find(storage, balanceOf[k]) = find(old, balanceOf[k]))) ∧
          (∀ uint k; ∀ uint j; find(storage, allowance[k][j]) = find(old, allowance[k][j])) } := by
  refine TotalSpec.ofValid' (args := call_part% 0 mintInternalCall) ?_ ?_ <;>
    (sol_symex; sol_close)

/-- A program of one statement that halts, halts with it. -/
theorem run_single_error {C : Contract} {Γ₁ Γ₂ : Ctx} {σ : State C Γ₁} {s : Stmt C Γ₁ Γ₂}
    {e : THalt}
    (h : Stmt.run σ s = .error e) : Prog.run σ (.cons s .nil) = .error e := by
  show TRun.seq s.runR _ σ = _
  unfold TRun.seq
  rw [show s.runR σ = _ from h]

/-- `mint` calls `_mint`, with the same specification; where `requires` fails
the inner call reverts (`mintInternal_total`), and `mint` with it. -/
theorem mint_total :
    TotalSpec (call_part% 1 mintCall) (call_part% 2 mintCall)
      cdlIn![uint t, uint amount]{
        balanceOf[t] <=
          115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount ∧
        totalSupply <=
          115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount }
      cdlIn![uint t, uint amount, old, oldNet]{
        find(storage, balanceOf[t]) = find(old, balanceOf[t]) + amount ∧
          find(storage, totalSupply) = find(old, totalSupply) + amount }
      cdlIn![uint t, uint amount, old, oldNet]{
        (∀ uint k; (k != t → find(storage, balanceOf[k]) = find(old, balanceOf[k]))) ∧
          (∀ uint k; ∀ uint j; find(storage, allowance[k][j]) = find(old, allowance[k][j])) } := by
  refine ⟨FunContract.ofValid' (args := call_part% 0 mintCall) ?_, fun σ hσ => ?_⟩
  · sol_symex; sol_close
  · obtain ⟨e, he, hr⟩ := mintInternal_total.revert.call_reverts "_mint" (σ := σ)
      (args := (Args.nil.snoc .uint (.fresh "se" 3) (.simple (.local (.there .here)))).snoc .uint
        (.fresh "se" 4) (.simple (.local .here))) rfl hσ
    exact ⟨e, run_single_error he, hr⟩

/-! ## `approve`, then `transferFrom` -/

/-- A total specification at any caller frame `Γ₂` and place `i` of its
result: `ret` only says where the value lands. -/
theorem atFrame {C : Contract} {ps Γ₁ Γ₂ Γf : Ctx} {p : PrimTy}
    {x y : Var} {j : Option (Idx Γ₁ (.val p))} {i : Option (Idx Γ₂ (.val p))}
    {body : Prog C ([.val p] ++ ps) Γf} {req : Fml C ps}
    {ens frame : Fml C ([.val p] ++ (Olds ++ ps))}
    (h : TotalSpec (.val p x j) body req ens frame) :
    TotalSpec (.val p y i) body req ens frame := ⟨h.normal, h.revert⟩

/-- What returns, and satisfies `p` if it ends, returns with `p`. -/
theorem afterRunTR_of_box {α : Type} {p q : α → Prop} {r : TRes α}
    (h : Modality.diamond.afterRunTR q r) (h' : Modality.box.afterRunTR p r) :
    Modality.diamond.afterRunTR p r := by
  cases r with
  | ok _ => exact h'
  | error _ => exact h

/-- `approve_total` for a caller that reads the balances afterwards. -/
theorem approve_keeps {Γ₂ : Ctx} {y : Var} {i : Option (Idx Γ₂ (.val .bool))} :
    TotalSpec (.val .bool y i) (call_part% 2 approveCall)
      cdlIn![uint s, uint p, uint amount]{ true }
      cdlIn![uint s, uint p, uint amount, old, oldNet, bool ok]{
        find(storage, allowance[s][p]) = amount }
      cdlIn![uint s, uint p, uint amount, old, oldNet, bool ok]{
        ∀ uint k; find(storage, balanceOf[k]) = find(old, balanceOf[k]) } :=
  weaken (atFrame approve_total) fun _ h => ⟨h.1.2, h.2.2.1⟩

/-- `approve_total` for a caller that reads the allowance and the result only. -/
theorem approve_sets {Γ₂ : Ctx} {y : Var} {i : Option (Idx Γ₂ (.val .bool))} :
    TotalSpec (.val .bool y i) (call_part% 2 approveCall)
      cdlIn![uint s, uint p, uint amount]{ true }
      cdlIn![uint s, uint p, uint amount, old, oldNet, bool ok]{
        ok = true ∧ find(storage, allowance[s][p]) = amount }
      cdlIn![uint s, uint p, uint amount, old, oldNet, bool ok]{ true } :=
  weaken (atFrame approve_total) fun _ h => ⟨h.1, trivial⟩

/-- `transferFrom_total` for a caller that reads the allowance and the result only. -/
theorem transferFrom_spends {Γ₂ : Ctx} {y : Var} {i : Option (Idx Γ₂ (.val .bool))} :
    TotalSpec (.val .bool y i) (call_part% 2 transferFromCall) transferFromReq
      cdlIn![uint c, uint s, uint r, uint amount, old, oldNet, bool ok]{
        ok = true ∧ find(storage, allowance[s][c]) = find(old, allowance[s][c]) - amount }
      cdlIn![uint c, uint s, uint r, uint amount, old, oldNet, bool ok]{ true } :=
  weaken (atFrame transferFrom_total) fun _ h => ⟨⟨h.1.1, h.1.2.1⟩, trivial⟩

/-- Under the balance bounds both calls return: `approve` gives the allowance
and keeps the balances `transferFrom` requires. -/
theorem approve_transferFrom_returns :
    ⊨ᶠ dl!{ (amount <= balanceOf[s] ∧ (r != s → balanceOf[r] <=
        115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount)) →
      ⟨ bool ok1 = approve(s, c, amount); bool ok2 = transferFrom(c, s, r, amount); ⟩ true } := by
  sol_step
  total_contract .nonpayable approve_keeps
  · sol_symex; sol_close
  · iterate 8 sol_step
    total_contract .nonpayable transferFrom_spends
    all_goals (sol_symex; sol_close)

/-- Where both calls end, both results are `true` and the allowance is spent;
at the box no bound is owed. -/
theorem approve_transferFrom_spends :
    ⊨ᶠ dl!{ ∀ uint c; ∀ uint r; ∀ uint s; ∀ uint amount;
      [ bool ok1 = approve(s, c, amount); bool ok2 = transferFrom(c, s, r, amount); ]
      (ok1 == true ∧ ok2 == true ∧ allowance[s][c] == 0) } := by
  sol_step
  total_contract .nonpayable approve_sets
  · sol_symex; sol_close
  · iterate 8 sol_step
    total_contract .nonpayable transferFrom_spends
    all_goals (sol_symex; sol_close)

/-- `s` approves `c` for `amount`, then `c` transfers `amount` from `s` to `r`:
under `transfer`'s balance bounds both calls return `true` and leave the
allowance `0`. -/
theorem approve_then_transferFrom :
    ⊨ᶠ dl!{ (amount <= balanceOf[s] ∧ (r != s → balanceOf[r] <=
        115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount)) →
      ⟨ bool ok1 = approve(s, c, amount); bool ok2 = transferFrom(c, s, r, amount); ⟩
        (ok1 == true ∧ ok2 == true ∧ allowance[s][c] == 0) } :=
  fun σ c r s a h => afterRunTR_of_box (approve_transferFrom_returns σ c r s a h)
    (approve_transferFrom_spends σ c r s a)

/-! ## Control: `transfer` without the recipient's bound -/

/-- `transferReq` without the recipient's bound. -/
abbrev unboundedReq : Fml ERC20 [.val .uint, .val .uint, .val .uint] :=
  cdlIn![uint s, uint r, uint amount]{ amount <= balanceOf[s] }

/-- Statements that reach, from every state, one where `unboundedReq` holds and
`transferReq` does not at `s = 1`, `r = 2`, `amount = 1`: `balanceOf[1] == 1`
and `balanceOf[2] == type(uint).max`. -/
theorem fill_recipient : ⊨ᶠ dl!{
    ⟨ balanceOf[1] -= balanceOf[1]; balanceOf[1] += 1; balanceOf[2] -= balanceOf[2];
      balanceOf[2] += 115792089237316195423570985008687907853269984665640564039457584007913129639935; ⟩
    (∀ uint s; ∀ uint r; ∀ uint amount; (s == 1 ∧ r == 2 ∧ amount == 1 →
      amount <= balanceOf[s] ∧ ¬ (amount <= balanceOf[s] ∧ (r != s → balanceOf[r] <=
        115792089237316195423570985008687907853269984665640564039457584007913129639935 - amount)))) } := by
  sol_symex; sol_close

/-- **Control**: without the recipient's bound `transfer` has no total
specification, whatever its `ensures` and frame: at a typed state where the
sender covers `amount`, the addition to the recipient overflows and the body
reverts. -/
theorem transfer_unbounded_not_total
    (ens frame : Fml ERC20 ([.val .bool] ++ (Olds ++ [.val .uint, .val .uint, .val .uint]))) :
    ¬ TotalSpec (call_part% 1 transferCall) (call_part% 2 transferCall) unboundedReq ens frame := by
  obtain ⟨τ, h⟩ := Benchmarks.AlwaysReverts.exists_of_diamond rfl _ (fill_recipient (State.init _))
  obtain ⟨hq, hn⟩ := h (uintOfNat 1) (uintOfNat 2) (uintOfNat 1) ⟨rfl, rfl, rfl⟩
  exact TotalSpec.not_of_reverts _ hq (transfer_total.revert _ hn)

/-! ## Axioms -/

/-- info: 'Solidity.Examples.TotalSpecs.ERC20.approve_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms approve_total

/-- info: 'Solidity.Examples.TotalSpecs.ERC20.transfer_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms transfer_total

/-- info: 'Solidity.Examples.TotalSpecs.ERC20.transferFrom_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms transferFrom_total

/-- info: 'Solidity.Examples.TotalSpecs.ERC20.mintInternal_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mintInternal_total

/-- info: 'Solidity.Examples.TotalSpecs.ERC20.mint_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mint_total

/-- info: 'Solidity.Examples.TotalSpecs.ERC20.approve_then_transferFrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms approve_then_transferFrom

/-- info: 'Solidity.Examples.TotalSpecs.ERC20.transfer_unbounded_not_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms transfer_unbounded_not_total

end Solidity.Examples.TotalSpecs.ERC20
