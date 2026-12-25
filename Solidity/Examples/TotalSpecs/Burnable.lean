import Solidity.Calculus.LeafExport.Tactic
import Solidity.Examples.Benchmark.TokenExtensions.Burnable
import Solidity.Examples.TotalSpecs.Support

/-!
# Total specifications of the OpenZeppelin 5 burnable token

`_approve`, `_spendAllowance`, `_burn`, `burn` and `burnFrom` of the port
`Benchmark/TokenExtensions/Burnable.lean`: where `requires` holds the call returns
with `ensures` and the frame, elsewhere it reverts.  No premise relates the supply
to the value: `ensures` keeps both word cases of the unchecked supply write.  The
frames are of the storage; they say nothing of the ledger.

* `wrapped_sub`, `subW_val`: a wrapped difference by its guard.
* `approve_total`, `spendAllowance_total`, `burnCore_total`: from the inlined bodies.
* `burn_total`, `burnFrom_total`: both halves from the callees' total specifications,
  used at the nested calls (`total_contract`).  So each `ensures` repeats its
  `requires` at `\old`: at the box a call that returned says that it held.
* `*_obligation_valid`: the port's four unknown obligations, valid (`⊨ᶠ`), from the
  total specifications.  They are not derivations `⊢`.
* `burnFrom_needs_allowance`, `burnFrom_maximal_apart`: with `requires` of `burnFrom`
  without the allowance condition, or with the covering clause alone, there is no total
  specification.
-/

namespace Solidity.Examples.TotalSpecs.Burnable

open Solidity.Examples.Benchmark.TokenExtensions.Burnable
open scoped Scoped
local instance : InContract := ⟨ERC20Burnable⟩

/-! ## The wrapped difference -/

/-- A wrapped difference is the ordinary one where its guard holds, and the port's
second case where it does not. -/
theorem wrapped_sub {a b : Int} (ha : 0 ≤ a ∧ a < 115792089237316195423570985008687907853269984665640564039457584007913129639936)
    (hb : 0 ≤ b ∧ b < 115792089237316195423570985008687907853269984665640564039457584007913129639936) :
    (a - b) % 115792089237316195423570985008687907853269984665640564039457584007913129639936 =
      if b ≤ a then a - b
      else 115792089237316195423570985008687907853269984665640564039457584007913129639935 - (b - a) + 1 := by
  split <;> omega

/-- `a -% b` at `uint`, by its guard. -/
theorem subW_val {a b c : PrimTy.uint.Denote} (h : BinOp.subW.evalT rfl a b = some c) :
    (b.val ≤ a.val → c.val = a.val - b.val) ∧
      (a.val < b.val → c.val = 115792089237316195423570985008687907853269984665640564039457584007913129639935 - (b.val - a.val) + 1) := by
  have hw := wrapped_sub (LeafExport.uint_range a) (LeafExport.uint_range b)
  change (some ((a.val - b.val) % (Semantics.uintBound : Int))).bind PrimTy.uint.ofInt? = some c at h
  have hv : c.val = (a.val - b.val) % (Semantics.uintBound : Int) := by
    simp only [Option.bind_some, PrimTy.ofInt?] at h; split at h <;> cases h; rfl
  have hv := hv.trans hw
  constructor <;> intro hg <;> split at hv <;> omega

/-! ## Bodies that halt only by a revert -/

section Quiet
variable {C : Contract}

/-- A step that halts only by a revert, from every state. -/
def Quiet {Γ Δ : Ctx} (s : TStep C Γ Δ) : Prop := ∀ σ, (s σ).RevertOnly

variable {Γ Δ Δ' : Ctx}

theorem Quiet.cons {s : Stmt C Γ Δ} {P : Prog C Δ Δ'} (hs : Quiet s.runR) (hP : Quiet P.runR) :
    Quiet (Prog.cons s P).runR := by
  intro σ
  show (TRun.seq s.runR P.runR σ).RevertOnly
  have hs := hs σ
  unfold TRun.seq
  revert hs
  cases s.runR σ with
  | ok o => exact fun _ => (hP o.st).map' _
  | error e' => intro hs e he; cases he; exact hs _ rfl

theorem Quiet.ite {c : Val C Γ .bool} {t : Prog C Γ Δ} {e : Prog C Γ Δ'}
    (ht : Quiet t.runR) (he : Quiet e.runR) : Quiet (Stmt.ite c t e).runR := by
  intro σ
  refine (Val.evalT_revertOnly σ c).bind fun v => ?_
  show (if boolT v then _ else _ : TRes _).RevertOnly
  split
  · exact (ht σ).map' _
  · exact (he σ).map' _

theorem Quiet.assign {T : Ty} (l : Loc C Γ T) (r : Src C Γ T) : Quiet (Stmt.assign l r).runR :=
  fun σ => (Src.valueT_revertOnly σ r).bind fun _ => (Loc.resolveT_revertOnly σ l).bind fun _ =>
    (TRes.RevertOnly.ofOpt _).bind fun _ => TRes.RevertOnly.ok _

theorem Quiet.decl {p : PrimTy} (x : Var) (e : Val C Γ p) :
    Quiet (Stmt.declLocal p x (some e)).runR :=
  fun σ => (Val.evalT_revertOnly σ e).bind fun _ => TRes.RevertOnly.ok _

theorem Quiet.block {b : Prog C Γ Δ} (hb : Quiet b.runR) : Quiet (Stmt.block b).runR :=
  fun σ => (hb σ).map' _

theorem Quiet.call {f : Name} {ps rs Γf : Ctx} {args : Args C Γ ps} {ret : CallRet Γ rs Δ}
    {b : Prog C (rs ++ ps) Γf} (hb : Quiet b.runR) : Quiet (Stmt.call f args ret b).runR :=
  fun σ => (Args.evalT_revertOnly σ args).bind fun _ => (hb _).map' _

variable {rs Γ' ps Γf : Ctx} {ret : CallRet Γ rs Γ'} {body body' : Prog C (rs ++ ps) Γf}
  {req : Fml C ps} {ens frame : Fml C (rs ++ (Olds ++ ps))}

/-- `TotalSpec.ofValid'` for a `Quiet` body. -/
theorem total_of_valid {args : Args C Γ ps}
    (hn : Fml.Valid (Fml.allArgs args (FunContract.obligation ret body req (.and ens frame) .diamond)))
    (hr : Fml.Valid (Fml.allArgs args (FunContract.obligation ret body (.not req) .ff .box)))
    (hb : Quiet body.runR) : TotalSpec ret body req ens frame := by
  refine ⟨FunContract.ofValid' hn, fun σ hn => ?_⟩
  have h' := FunContract.ofValid' hr σ hn
  have hr : (Prog.run (ret.enterT σ).st body).RevertOnly := hb _
  revert h' hr
  cases Prog.run (ret.enterT σ).st body with
  | ok o => exact fun h' _ => absurd h'.1 (fun hf => hf trivial)
  | error e => exact fun _ hr => ⟨e, rfl, .inl (hr e rfl)⟩

/-- A total specification at a body with the same run: the elaborator numbers a
callee's fresh names by the call site, and the run does not read them. -/
theorem _root_.Solidity.TotalSpec.at (h : TotalSpec ret body req ens frame)
    (e : body.runR = body'.runR := by rfl) : TotalSpec ret body' req ens frame := by
  have hr : ∀ σ, Prog.run σ body = Prog.run σ body' := fun σ => congrFun e σ
  refine ⟨fun σ hσ => ?_, fun σ hσ => hr _ ▸ h.revert σ hσ⟩
  have := h.normal σ hσ
  rw [hr, Subsingleton.elim body.ext body'.ext] at this
  exact this

/-- `TotalSpec.at` at the call of a `spec!` obligation, which binds an empty list of
returns. -/
theorem _root_.Solidity.TotalSpec.atSpec {body body' : Prog C ps Γf} {req : Fml C ps}
    {ens frame : Fml C (Olds ++ ps)}
    (h : TotalSpec (rs := []) (CallRet.none (Γ := Γ)) body req ens frame)
    (e : body.runR = body'.runR := by rfl) :
    TotalSpec (rs := []) (CallRet.rets (Γ := Γ) .nil) body' req ens frame :=
  ⟨(h.at e).normal, (h.at e).revert⟩

/-- A diamond over a `Quiet` program that holds somewhere reaches its postcondition. -/
theorem Quiet.exists_of_diamond {P : Prog C [] Γ} {φ : Fml C Γ} (hP : Quiet P.runR)
    (σ : State C []) (h : holds σ (.modal .diamond P .nil φ)) : ∃ τ, holds τ φ := by
  rw [holds_modal_iff] at h
  have hr : (Prog.run σ P).RevertOnly := hP σ
  unfold Prog.runSt at h
  revert h hr
  cases Prog.run σ P with
  | ok o => exact fun h _ => ⟨o.st, h.1⟩
  | error e => exact fun h hr => nomatch (hr e rfl).symm.trans h.1

end Quiet

/-- A body of declarations, writes, checked arithmetic, reverts, branches, blocks and
calls is `Quiet`. -/
local macro "quiet_body" : tactic => `(tactic| repeat' first
  | exact fun _ => TRes.RevertOnly.ok _
  | refine Quiet.cons ?_ ?_
  | refine Quiet.ite ?_ ?_
  | exact Quiet.assign _ _
  | exact Quiet.decl _ _
  | exact Stmt.run_revertOnly _ rfl
  | refine Quiet.block ?_
  | refine Quiet.call ?_)

/-! ## The leaves -/

open Lean Elab Tactic Meta in
/-- A leaf read one update at a time (`CloseJ.peel`), its step equations dropped. -/
local elab "leaf_steps" : tactic => do
  evalTactic (← `(tactic| (sol_close_unwrap; intro σ)))
  let some (g, _, _) ← CloseJ.peel (← getMainGoal) {} #[] 0 | setGoals []; return
  let isFml (e : Expr) := e.isAppOf ``Fml
  let g ← g.withContext do
    let ds := (← getLCtx).decls.toArray.filterMap id
    g.tryClearMany <| (ds.filter fun d => !d.isImplementationDetail &&
      (isFml d.type || d.type.isAppOf ``Eq && isFml (d.type.getArg! 0))).map (·.fvarId)
  replaceMainGoal [g]

/-- A leaf read by steps and exported to integers. -/
local macro "export_leaf" : tactic => `(tactic| (
  leaf_steps
  sol_close_eval
  try sol_close_landed
  sol_close_clear_landed
  sol_export))

/-- A leaf that writes a wrapped difference: `sol_close` runs out of heartbeats on it.
Each difference is read by its guard (`wrapped_sub`). -/
local macro "wrapped_leaf" : tactic => `(tactic| (
  export_leaf
  try simp (disch := omega) only [wrapped_sub] at *
  sol_plain))

/-! ## The callees -/

/-- A call of `_approve`. -/
def approveCall : Fml ERC20Burnable [] := dl!{ [ _approve(owner, spender, value); ] true }
/-- A call of `_spendAllowance`. -/
def spendCall : Fml ERC20Burnable [] := dl!{ [ _spendAllowance(owner, spender, value); ] true }
/-- A call of `_burn`. -/
def burnCoreCall : Fml ERC20Burnable [] := dl!{ [ _burn(account, value); ] true }
/-- A call of `burn`. -/
def burnCall : Fml ERC20Burnable [] := dl!{ [ burn(value); ] true }
/-- A call of `burnFrom`. -/
def burnFromCall : Fml ERC20Burnable [] := dl!{ [ burnFrom(account, value); ] true }

/-- Arguments that only name the parameters of an obligation (`Fml.allArgs`). -/
abbrev lits1 : Args ERC20Burnable [] [.val .uint] :=
  .snoc .nil .uint (.fresh "se" 1) (.simple (.lit 0 rfl))
@[inherit_doc lits1] abbrev lits2 : Args ERC20Burnable [] [.val .uint, .val .uint] :=
  .snoc lits1 .uint (.fresh "se" 2) (.simple (.lit 0 rfl))
@[inherit_doc lits1] abbrev lits3 : Args ERC20Burnable [] [.val .uint, .val .uint, .val .uint] :=
  .snoc lits2 .uint (.fresh "se" 3) (.simple (.lit 0 rfl))

/-- `requires owner != address(0) && spender != address(0);
ensures _allowances[owner][spender] == value; assignable _allowances[owner][spender];` -/
theorem approve_total {Γ : Ctx} : TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 approveCall)
      cdlIn![uint se1, uint se2, uint se3]{
        se1 != 0 ∧ se2 != 0 }
      cdlIn![uint se1, uint se2, uint se3, old, oldNet]{
        se1 != 0 ∧ se2 != 0 ∧ find(storage, _allowances[se1][se2]) = se3 }
      cdlIn![uint se1, uint se2, uint se3, old, oldNet]{
        find(storage, _totalSupply) = find(old, _totalSupply) ∧
        (∀ uint k; find(storage, _balances[k]) = find(old, _balances[k])) ∧
        (∀ uint k; ∀ uint j; (k != se1 ∨ j != se2 →
          find(storage, _allowances[k][j]) = find(old, _allowances[k][j]))) } := by
  suffices h : TotalSpec (CallRet.none (Γ := [])) _ _ _ _ from ⟨h.normal, h.revert⟩
  refine total_of_valid (args := lits3) ?_ ?_ (by quiet_body)
  · sol_prove; all_goals (sol_leaf_keep; wrapped_leaf)
  · sol_prove; all_goals (sol_leaf_keep; wrapped_leaf)

/-- `_spendAllowance` does not return where `requires` fails. -/
private theorem spendAllowance_reverts : Fml.Valid (Fml.allArgs lits3 (FunContract.obligation
    (CallRet.none (Γ := [])) (call_part% 2 spendCall) (.not
      cdlIn![uint se1, uint se2, uint se3]{
        (_allowances[se1][se2] == 115792089237316195423570985008687907853269984665640564039457584007913129639935 ∨
          (se3 <= _allowances[se1][se2] ∧ se1 != 0 ∧ se2 != 0)) }) .ff .box)) := by
  sol_prove; all_goals (sol_leaf_keep; wrapped_leaf)

/-- `requires _allowances[owner][spender] == type(uint).max ||
  value <= _allowances[owner][spender] && owner != address(0) && spender != address(0);`
The maximal allowance is kept, any other one falls by `value`;
`assignable _allowances[owner][spender];` -/
theorem spendAllowance_total {Γ : Ctx} : TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 spendCall)
      cdlIn![uint se1, uint se2, uint se3]{
        (_allowances[se1][se2] == 115792089237316195423570985008687907853269984665640564039457584007913129639935 ∨
          (se3 <= _allowances[se1][se2] ∧ se1 != 0 ∧ se2 != 0)) }
      cdlIn![uint se1, uint se2, uint se3, old, oldNet]{
        (find(old, _allowances[se1][se2]) = 115792089237316195423570985008687907853269984665640564039457584007913129639935 ∨
          (se3 <= find(old, _allowances[se1][se2]) ∧ se1 != 0 ∧ se2 != 0)) ∧
        (find(old, _allowances[se1][se2]) = 115792089237316195423570985008687907853269984665640564039457584007913129639935 →
          find(storage, _allowances[se1][se2]) = 115792089237316195423570985008687907853269984665640564039457584007913129639935) ∧
        (¬ find(old, _allowances[se1][se2]) = 115792089237316195423570985008687907853269984665640564039457584007913129639935 →
          find(storage, _allowances[se1][se2]) = find(old, _allowances[se1][se2]) - se3) }
      cdlIn![uint se1, uint se2, uint se3, old, oldNet]{
        find(storage, _totalSupply) = find(old, _totalSupply) ∧
        (∀ uint k; find(storage, _balances[k]) = find(old, _balances[k])) ∧
        (∀ uint k; ∀ uint j; (k != se1 ∨ j != se2 →
          find(storage, _allowances[k][j]) = find(old, _allowances[k][j]))) } := by
  suffices h : TotalSpec (CallRet.none (Γ := [])) _ _ _ _ from ⟨h.normal, h.revert⟩
  refine total_of_valid (args := lits3) ?_ spendAllowance_reverts (by quiet_body)
  sol_prove; all_goals (sol_leaf_keep; wrapped_leaf)

/-- `_burn` does not return where `requires` fails. -/
private theorem burnCore_reverts : Fml.Valid (Fml.allArgs lits2 (FunContract.obligation
    (CallRet.none (Γ := [])) (call_part% 2 burnCoreCall) (.not
      cdlIn![uint se1, uint se2]{
        se1 != 0 ∧ se2 <= _balances[se1] }) .ff .box)) := by
  sol_prove; all_goals (sol_leaf_keep; wrapped_leaf)

/-- `requires account != address(0) && value <= _balances[account];`
The balance falls by `value`, the supply by `value` modulo the word;
`assignable _balances[account], _totalSupply;` -/
theorem burnCore_total {Γ : Ctx} : TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 burnCoreCall)
      cdlIn![uint se1, uint se2]{
        se1 != 0 ∧ se2 <= _balances[se1] }
      cdlIn![uint se1, uint se2, old, oldNet]{
        se1 != 0 ∧ se2 <= find(old, _balances[se1]) ∧
        find(storage, _balances[se1]) = find(old, _balances[se1]) - se2 ∧
        (find(old, _totalSupply) >= se2 → find(storage, _totalSupply) = find(old, _totalSupply) - se2) ∧
        (find(old, _totalSupply) < se2 → find(storage, _totalSupply) =
          115792089237316195423570985008687907853269984665640564039457584007913129639935 - (se2 - find(old, _totalSupply)) + 1) }
      cdlIn![uint se1, uint se2, old, oldNet]{
        (∀ uint k; (k != se1 → find(storage, _balances[k]) = find(old, _balances[k]))) ∧
        (∀ uint k; ∀ uint j; find(storage, _allowances[k][j]) = find(old, _allowances[k][j])) } := by
  suffices h : TotalSpec (CallRet.none (Γ := [])) _ _ _ _ from ⟨h.normal, h.revert⟩
  refine total_of_valid (args := lits2) ?_ burnCore_reverts (by quiet_body)
  sol_prove; all_goals (sol_leaf_keep; wrapped_leaf)

/-- `requires msg.sender != address(0) && value <= _balances[msg.sender];`, as `_burn` of
the caller, by `burnCore_total` at its call. -/
theorem burn_total {Γ : Ctx} : TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 burnCall)
      cdlIn![uint se1]{
        msg.sender != 0 ∧ se1 <= _balances[msg.sender] }
      cdlIn![uint se1, old, oldNet]{
        msg.sender != 0 ∧ se1 <= find(old, _balances[msg.sender]) ∧
        find(storage, _balances[msg.sender]) = find(old, _balances[msg.sender]) - se1 ∧
        (find(old, _totalSupply) >= se1 → find(storage, _totalSupply) = find(old, _totalSupply) - se1) ∧
        (find(old, _totalSupply) < se1 → find(storage, _totalSupply) =
          115792089237316195423570985008687907853269984665640564039457584007913129639935 - (se1 - find(old, _totalSupply)) + 1) }
      cdlIn![uint se1, old, oldNet]{
        (∀ uint k; (k != msg.sender → find(storage, _balances[k]) = find(old, _balances[k]))) ∧
        (∀ uint k; ∀ uint j; find(storage, _allowances[k][j]) = find(old, _allowances[k][j])) } := by
  suffices h : TotalSpec (CallRet.none (Γ := [])) _ _ _ _ from ⟨h.normal, h.revert⟩
  refine total_of_valid (args := lits1) ?_ ?_ (by quiet_body)
  · iterate 3 sol_step
    total_contract .nonpayable burnCore_total.at
    all_goals (sol_symex; sol_close)
  · iterate 3 sol_step
    total_contract .nonpayable burnCore_total.at
    all_goals (sol_symex; sol_close)

/-- `requires` of `burnFrom(account, value)`: that of `_spendAllowance` for the caller as
spender, with that of `_burn`. -/
def burnFromRequires : Fml ERC20Burnable [.val .uint, .val .uint] :=
      cdlIn![uint se1, uint se2]{
        (_allowances[se1][msg.sender] == 115792089237316195423570985008687907853269984665640564039457584007913129639935 ∨
          (se2 <= _allowances[se1][msg.sender] ∧ se1 != 0 ∧ msg.sender != 0)) ∧
        se1 != 0 ∧ se2 <= _balances[se1] }
/-- `ensures` of `burnFrom`: the clauses of `_spendAllowance` and `_burn`. -/
def burnFromEnsures : Fml ERC20Burnable ([] ++ (Olds ++ [.val .uint, .val .uint])) :=
      cdlIn![uint se1, uint se2, old, oldNet]{
        (find(old, _allowances[se1][msg.sender]) = 115792089237316195423570985008687907853269984665640564039457584007913129639935 ∨
          (se2 <= find(old, _allowances[se1][msg.sender]) ∧ se1 != 0 ∧ msg.sender != 0)) ∧
        (find(old, _allowances[se1][msg.sender]) = 115792089237316195423570985008687907853269984665640564039457584007913129639935 →
          find(storage, _allowances[se1][msg.sender]) = 115792089237316195423570985008687907853269984665640564039457584007913129639935) ∧
        (¬ find(old, _allowances[se1][msg.sender]) = 115792089237316195423570985008687907853269984665640564039457584007913129639935 →
          find(storage, _allowances[se1][msg.sender]) = find(old, _allowances[se1][msg.sender]) - se2) ∧
        se1 != 0 ∧ se2 <= find(old, _balances[se1]) ∧
        find(storage, _balances[se1]) = find(old, _balances[se1]) - se2 ∧
        (find(old, _totalSupply) >= se2 → find(storage, _totalSupply) = find(old, _totalSupply) - se2) ∧
        (find(old, _totalSupply) < se2 → find(storage, _totalSupply) =
          115792089237316195423570985008687907853269984665640564039457584007913129639935 - (se2 - find(old, _totalSupply)) + 1) }
/-- The frame of `burnFrom`: the other balances and the other allowances. -/
def burnFromFrame : Fml ERC20Burnable ([] ++ (Olds ++ [.val .uint, .val .uint])) :=
      cdlIn![uint se1, uint se2, old, oldNet]{
        (∀ uint k; (k != se1 → find(storage, _balances[k]) = find(old, _balances[k]))) ∧
        (∀ uint k; ∀ uint j; (k != se1 ∨ j != msg.sender →
          find(storage, _allowances[k][j]) = find(old, _allowances[k][j]))) }

/-- The walk of `burnFrom` to its calls, the last leaf handed back: with it the
declaration would run out of heartbeats. -/
def burnFromLeaf : (L : Prop) ×' (L → Fml.Valid (Fml.allArgs lits2 (FunContract.obligation
    (CallRet.none (Γ := [])) (call_part% 2 burnFromCall) burnFromRequires
    (.and burnFromEnsures burnFromFrame) .diamond))) := by
  unfold burnFromRequires burnFromEnsures burnFromFrame
  apply PSigma.mk; intro l
  iterate 3 sol_step
  total_contract .nonpayable spendAllowance_total.at
  · sol_symex; sol_close
  iterate 7 sol_step
  total_contract .nonpayable burnCore_total.at
  · sol_symex; sol_close
  · sol_symex; exact l

/-- `burnFrom` returns where `requires` holds. -/
private theorem burnFrom_returns : burnFromLeaf.1 := by
  show Fml.Valid _
  export_leaf
  subst_vars
  repeat' (first | intro _ | apply And.intro)
  all_goals first | assumption | grind

/-- `burnFromLeaf` for the revert half. -/
def burnFromBoxLeaf : (L : Prop) ×' (L → Fml.Valid (Fml.allArgs lits2 (FunContract.obligation
    (CallRet.none (Γ := [])) (call_part% 2 burnFromCall) (.not burnFromRequires) .ff .box))) := by
  unfold burnFromRequires
  apply PSigma.mk; intro l
  iterate 3 sol_step
  total_contract .nonpayable spendAllowance_total.at
  · sol_symex; sol_close
  iterate 7 sol_step
  total_contract .nonpayable burnCore_total.at
  · sol_symex; sol_close
  · sol_symex; exact l

/-- `burnFrom` does not return where `requires` fails. -/
private theorem burnFrom_reverts : burnFromBoxLeaf.1 := by
  show Fml.Valid _
  export_leaf
  sol_plain

/-- `burnFrom`, by `spendAllowance_total` and `burnCore_total` at its calls. -/
theorem burnFrom_total {Γ : Ctx} : TotalSpec (CallRet.none (Γ := Γ)) (call_part% 2 burnFromCall)
    burnFromRequires burnFromEnsures burnFromFrame :=
  have h := total_of_valid (burnFromLeaf.2 burnFrom_returns) (burnFromBoxLeaf.2 burnFrom_reverts) (by quiet_body)
  ⟨h.normal, h.revert⟩

/-! ## The port's unknown obligations -/

/-- The port's `_spendAllowance` obligation is valid. -/
theorem spendAllowance_obligation_valid : ⊨ᶠ spendAllowance_obligation := by
  unfold spendAllowance_obligation
  total_contract .nonpayable spendAllowance_total.atSpec
  all_goals (sol_symex; sol_close)

/-- The port's `_burn` obligation is valid. -/
theorem burnCore_obligation_valid : ⊨ᶠ burnCore_obligation := by
  unfold burnCore_obligation
  total_contract .nonpayable burnCore_total.atSpec
  all_goals (sol_symex; sol_close)

/-- The port's `burn` obligation is valid. -/
theorem burn_obligation_valid : ⊨ᶠ burn_obligation := by
  unfold burn_obligation
  total_contract .nonpayable burn_total.atSpec
  all_goals (sol_symex; sol_close)

/-- The port's `burnFrom` obligation is valid. -/
theorem burnFrom_obligation_valid : ⊨ᶠ burnFrom_obligation := by
  unfold burnFrom_obligation
  have h := @burnFrom_total
  unfold burnFromRequires burnFromEnsures burnFromFrame at h
  total_contract .nonpayable h.atSpec
  all_goals (sol_symex; sol_close)

/-! ## The allowance condition -/

/-- Account 1 holds 1 and allows the caller nothing. -/
private theorem uncovered : ⊨ᶠ (dl!{
    ⟨ uint a = 1; uint v = 1; _balances[a] = 1; _allowances[a][msg.sender] = 0; ⟩
      ((a != 0 ∧ v <= _balances[a]) ∧
        ¬ ((_allowances[a][msg.sender] == 115792089237316195423570985008687907853269984665640564039457584007913129639935 ∨
          (v <= _allowances[a][msg.sender] ∧ a != 0 ∧ msg.sender != 0)) ∧
        a != 0 ∧ v <= _balances[a])) } : Fml ERC20Burnable []) := by
  sol_symex; sol_close

/-- The allowance condition of `burnFrom_total` is needed: with the conditions of `_burn`
alone there is no total specification, whatever it ensures. -/
theorem burnFrom_needs_allowance {ens frame : Fml ERC20Burnable ([] ++ (Olds ++ [.val .uint, .val .uint]))} :
    ¬ TotalSpec (CallRet.none (Γ := [])) (call_part% 2 burnFromCall)
      cdlIn![uint se1, uint se2]{ se1 != 0 ∧ se2 <= _balances[se1] } ens frame := by
  obtain ⟨τ, hq, hn⟩ := Quiet.exists_of_diamond (by quiet_body) _ (uncovered (State.init _))
  exact TotalSpec.not_of_reverts τ hq (burnFrom_total.revert τ hn)

/-- The caller is address 0, with a maximal allowance over account 1. -/
private theorem maximal : ⊨ᶠ (dl!{
    msg.sender == 0 → ⟨ uint a = 1; uint v = 0;
      _allowances[a][msg.sender] = 115792089237316195423570985008687907853269984665640564039457584007913129639935; ⟩
      (((_allowances[a][msg.sender] == 115792089237316195423570985008687907853269984665640564039457584007913129639935 ∨
          (v <= _allowances[a][msg.sender] ∧ a != 0 ∧ msg.sender != 0)) ∧
          a != 0 ∧ v <= _balances[a]) ∧
        ¬ ((v <= _allowances[a][msg.sender] ∧ a != 0 ∧ msg.sender != 0) ∧
          a != 0 ∧ v <= _balances[a])) } : Fml ERC20Burnable []) := by
  sol_symex; sol_close

/-- Asking the covering clause of the maximal allowance too is too strong: `burnFrom`
returns from address 0 at a maximal allowance.  Every value is below the maximum, so the
two conditions differ in the caller alone. -/
theorem burnFrom_maximal_apart {ens frame : Fml ERC20Burnable ([] ++ (Olds ++ [.val .uint, .val .uint]))} :
    ¬ TotalSpec (CallRet.none (Γ := [])) (call_part% 2 burnFromCall)
      cdlIn![uint se1, uint se2]{
        (se2 <= _allowances[se1][msg.sender] ∧ se1 != 0 ∧ msg.sender != 0) ∧
        se1 != 0 ∧ se2 <= _balances[se1] } ens frame := by
  intro h
  obtain ⟨τ, hq, hn⟩ := Quiet.exists_of_diamond (by quiet_body) _ (maximal (State.init _) rfl)
  exact TotalSpec.not_of_reverts τ hq (h.revert τ hn) burnFrom_total

/-! ## Axioms -/

/-- info: 'Solidity.Examples.TotalSpecs.Burnable.wrapped_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms wrapped_sub
/-- info: 'Solidity.Examples.TotalSpecs.Burnable.subW_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms subW_val
/-- info: 'Solidity.Examples.TotalSpecs.Burnable.approve_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms approve_total
/-- info: 'Solidity.Examples.TotalSpecs.Burnable.spendAllowance_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms spendAllowance_total
/-- info: 'Solidity.Examples.TotalSpecs.Burnable.burnCore_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms burnCore_total
/-- info: 'Solidity.Examples.TotalSpecs.Burnable.burn_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms burn_total
/-- info: 'Solidity.Examples.TotalSpecs.Burnable.burnFrom_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms burnFrom_total
/-- info: 'Solidity.Examples.TotalSpecs.Burnable.spendAllowance_obligation_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms spendAllowance_obligation_valid
/-- info: 'Solidity.Examples.TotalSpecs.Burnable.burnCore_obligation_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms burnCore_obligation_valid
/-- info: 'Solidity.Examples.TotalSpecs.Burnable.burn_obligation_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms burn_obligation_valid
/-- info: 'Solidity.Examples.TotalSpecs.Burnable.burnFrom_obligation_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms burnFrom_obligation_valid
/-- info: 'Solidity.Examples.TotalSpecs.Burnable.burnFrom_needs_allowance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms burnFrom_needs_allowance
/-- info: 'Solidity.Examples.TotalSpecs.Burnable.burnFrom_maximal_apart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms burnFrom_maximal_apart

end Solidity.Examples.TotalSpecs.Burnable
