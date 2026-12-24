import Solidity.Examples.Benchmark.Tokens.ERC20
import Solidity.Examples.TotalSpecs.Support

/-!
# Total specifications of the ERC20 accounting port

The functions of `Examples/Benchmark/Tokens/ERC20.lean`, each with the exact condition
under which it returns: where `requires` holds the call returns with `ensures` and the
frame, otherwise it reverts (`TotalSpec`).

* `mintCore_total`, `burnCore_total`: `_mint` and `_burn`; `mint_total`, `burn_total`:
  their public wrappers.
* `transfer_total`, `transferFrom_total`: a self-transfer needs no headroom, since the
  credit reads the balance the debit wrote.
* `approve_total`: `requires true`.

The port's six open diamonds follow from them (`transfer_noOverflow`,
`transferFrom_noOverflow`, `mintCore_noOverflow`, `burnCore_noOverflow`,
`mint_noOverflow`, `burn_noOverflow`), and its two open boxes are valid
(`approve_obligation`, `transferFrom_obligation_valid`).  `credit_reverts` is a state in
which `transfer` passes the balance check and reverts at the recipient's addition.

`TotalSpec.ofValid'` asks for a body of statements that halt only by a revert
(`Stmt.revOnly`), which has no case for an internal call (`mint`, `burn`: the revert half
is the callee's, `revertSpec_single`) nor for a storage assignment (`approve`: the revert
half is empty).
-/

namespace Solidity.Examples.TotalSpecs.TokenERC20

open Solidity.Examples.Benchmark.Tokens.ERC20
open scoped Scoped
local instance : InContract := ⟨ERC20⟩

/-! ## Total specifications by cases -/

section
variable {C : Contract} {Γ Γ' Δ Δ' rs ps Γf : Ctx} {ret : CallRet Γ rs Γ'}
  {body : Prog C (rs ++ ps) Γf} {req : Fml C ps} {ens frame : Fml C (rs ++ (Olds ++ ps))}

/-- A contract from its cases on `c`, such as `msg.sender == recipient`. -/
theorem funContract_cases {m : Modality} (c : Fml C ps)
    (h₁ : FunContract ret body (.and req c) ens m)
    (h₂ : FunContract ret body (.and req (.not c)) ens m) : FunContract ret body req ens m :=
  fun σ hq => (Classical.em (holds σ c)).elim (fun h => h₁ σ ⟨hq, h⟩) (fun h => h₂ σ ⟨hq, h⟩)

/-- A diamond contract and its frame formula, the frame proved once at the box, which owes
no `requires`. -/
theorem funContract_frame (h₁ : FunContract ret body req ens .diamond)
    (h₂ : FunContract ret body .tt frame .box) :
    FunContract ret body req (.and ens frame) .diamond := by
  intro σ hq
  have h₁ := h₁ σ hq
  have h₂ := h₂ σ trivial
  revert h₁ h₂
  cases Prog.run (ret.enterT σ).st body with
  | ok o => exact fun h₁ h₂ => ⟨⟨h₁.1, h₂.1⟩, h₁.2⟩
  | error e => exact fun h₁ _ => h₁

/-- `TotalSpec.ofValid'` from the two contracts instead of their obligations, so that each
may be proved by cases. -/
theorem totalSpec_of_contracts (hn : FunContract ret body req (.and ens frame) .diamond)
    (hr : FunContract ret body (.not req) .ff .box) (hb : body.revOnly = true := by rfl) :
    TotalSpec ret body req ens frame := by
  refine ⟨hn, fun σ hq => ?_⟩
  have h := hr σ hq
  have hb := Prog.run_revertOnly body hb (ret.enterT σ).st
  revert h hb
  cases Prog.run (ret.enterT σ).st body with
  | ok o => exact fun h _ => absurd h.1 (fun hf => hf trivial)
  | error e => exact fun _ hb => ⟨e, rfl, .inl (hb e rfl)⟩

/-- A total specification does not depend on where the caller leaves the result. -/
theorem recast {ret' : CallRet Δ rs Δ'} (h : TotalSpec ret body req ens frame)
    (he : ∀ σ : State C ps, ret'.enterT σ = ret.enterT σ := by intro _; rfl) :
    TotalSpec ret' body req ens frame :=
  ⟨fun σ hσ => he σ ▸ h.normal σ hσ, fun σ hσ => he σ ▸ h.revert σ hσ⟩

/-- A body of one statement reverts where its statement does. -/
theorem revertSpec_single {s : Stmt C (rs ++ ps) Γf}
    (h : ∀ σ : State C ps, ¬ holds σ req → ∃ e, Stmt.run (ret.enterT σ).st s = .error e ∧
      (e = .revert ∨ ∃ d, e = .revertWith d)) : RevertSpec ret (.cons s .nil) req := fun σ hq => by
  obtain ⟨e, he, hr⟩ := h σ hq
  refine ⟨e, ?_, hr⟩
  show TRun.seq s.runR _ _ = _
  unfold TRun.seq
  rw [show s.runR _ = .error e from he]

/-- A body reverts where its second statement does, after its first returned. -/
theorem run_second_reverts {Γ₁ Γ₂ Γ₃ : Ctx} {σ : State C Γ} {s₁ : Stmt C Γ Γ₁} {s₂ : Stmt C Γ₁ Γ₂}
    {P : Prog C Γ₂ Γ₃} {o : Out C σ.H Γ₁} {e : THalt} (h₁ : s₁.run σ = .ok o)
    (h₂ : s₂.run o.st = .error e) : Prog.run σ (.cons s₁ (.cons s₂ P)) = .error e := by
  rw [Prog.run_cons_ok h₁]
  show Except.map _ (TRun.seq s₂.runR P.runR o.st) = _
  unfold TRun.seq
  rw [show s₂.runR o.st = _ from h₂]
  rfl

/-- A valid formula under three declared parameters, its premise dropped. -/
theorem valid_of_conclusion {m₁ m₂ m₃ : Modality} {x₁ x₂ x₃ : Var} {t₁ t₂ t₃ : LTy}
    {p φ : Fml C [t₃, t₂, t₁]}
    (h : Fml.Valid (.bind m₁ x₁ t₁ (.bind m₂ x₂ t₂ (.bind m₃ x₃ t₃ φ)))) :
    Fml.Valid (.bind m₁ x₁ t₁ (.bind m₂ x₂ t₂ (.bind m₃ x₃ t₃ (.imp p φ)))) :=
  fun σ a b c _ => h σ a b c

end

/-- A word rebuilt from its integer, as `recipient` is once it equals `msg.sender`. -/
theorem uint_rebuild (w : PrimTy.uint.Denote) (h) : (⟨w.val, h⟩ : PrimTy.uint.Denote) = w := rfl

/-- `sol_symex; sol_close` with the equations between keys substituted after the
evaluation: a key equal to `msg.sender` is then read as `msg.sender`. -/
local macro "symex_close_keys" : tactic => `(tactic|
  (sol_symex; sol_close_unwrap; intro σ; sol_close_eval
   all_goals (repeat' (first | intro _ | apply And.intro))
   all_goals subst_vars
   all_goals (try simp only [uint_rebuild] at *)
   all_goals (try sol_close_reads_all)
   all_goals (repeat' (first | intro _ | apply And.intro))
   all_goals (try sol_close_finish)))

/-! ## `_mint`, `_burn` and their wrappers -/

def mintCoreCall : Fml ERC20 [] := dl!{ [ _mint(t, amount); ] true }
def burnCoreCall : Fml ERC20 [] := dl!{ [ _burn(h, amount); ] true }
def mintCall : Fml ERC20 [] := dl!{ [ mint(t, amount); ] true }
def burnCall : Fml ERC20 [] := dl!{ [ burn(h, amount); ] true }

set_option hygiene false in
/-- Both additions fit in a word. -/
local macro "mintReq" : term => `(cdlIn![uint se1, uint se2]{
  balanceOf[se1] + se2 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 ∧
    totalSupply + se2 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 })

set_option hygiene false in
local macro "mintEns" : term => `(cdlIn![uint se1, uint se2, old, oldNet]{
  find(storage, balanceOf[se1]) = find(old, balanceOf[se1]) + se2 ∧
    find(storage, totalSupply) = find(old, totalSupply) + se2 })

set_option hygiene false in
/-- Neither subtraction goes below zero. -/
local macro "burnReq" : term => `(cdlIn![uint se1, uint se2]{
  se2 <= balanceOf[se1] ∧ se2 <= totalSupply })

set_option hygiene false in
local macro "burnEns" : term => `(cdlIn![uint se1, uint se2, old, oldNet]{
  find(storage, balanceOf[se1]) = find(old, balanceOf[se1]) - se2 ∧
    find(storage, totalSupply) = find(old, totalSupply) - se2 })

set_option hygiene false in
/-- `assignable balanceOf[se1], totalSupply;` -/
local macro "supplyFrame" : term => `(cdlIn![uint se1, uint se2, old, oldNet]{
  (∀ uint k; (k != se1 → find(storage, balanceOf[k]) = find(old, balanceOf[k]))) ∧
    (∀ uint k; ∀ uint j; find(storage, allowance[k][j]) = find(old, allowance[k][j])) })

/-- `function _mint(address to, uint amount) { balanceOf[to] += amount; totalSupply += amount; }`
returns exactly where both additions fit. -/
theorem mintCore_total : TotalSpec (call_part% 1 mintCoreCall) (call_part% 2 mintCoreCall)
    mintReq mintEns supplyFrame := by
  refine TotalSpec.ofValid' (args := call_part% 0 mintCoreCall) ?_ ?_ <;> (sol_symex; sol_close)

/-- `function _burn(address holder, uint amount) { balanceOf[holder] -= amount;
totalSupply -= amount; }` returns exactly where neither subtraction underflows. -/
theorem burnCore_total : TotalSpec (call_part% 1 burnCoreCall) (call_part% 2 burnCoreCall)
    burnReq burnEns supplyFrame := by
  refine TotalSpec.ofValid' (args := call_part% 0 burnCoreCall) ?_ ?_ <;> (sol_symex; sol_close)

/-- `function mint(address to, uint amount) { _mint(to, amount); }` as `_mint`; its revert
half is the internal call's. -/
theorem mint_total : TotalSpec (call_part% 1 mintCall) (call_part% 2 mintCall)
    mintReq mintEns supplyFrame :=
  ⟨FunContract.ofValid' (args := call_part% 0 mintCall) (by sol_symex; sol_close),
    revertSpec_single fun σ h => mintCore_total.revert.call_reverts _ (a := σ.env) rfl h⟩

/-- `function burn(address holder, uint amount) { _burn(holder, amount); }` as `_burn`; its
revert half is the internal call's. -/
theorem burn_total : TotalSpec (call_part% 1 burnCall) (call_part% 2 burnCall)
    burnReq burnEns supplyFrame :=
  ⟨FunContract.ofValid' (args := call_part% 0 burnCall) (by sol_symex; sol_close),
    revertSpec_single fun σ h => burnCore_total.revert.call_reverts _ (a := σ.env) rfl h⟩

/-! ## `transfer` -/

def transferCall : Fml ERC20 [] := dl!{ [ bool ok = transfer(r, amount); ] true }

set_option hygiene false in
/-- The sender has the funds, and the recipient's new balance fits; the credit of a
self-transfer only restores the balance, so it needs no headroom. -/
local macro "transferReq" : term => `(cdlIn![uint se1, uint se2]{
  se2 <= balanceOf[msg.sender] ∧ (msg.sender == se1 ∨
    balanceOf[se1] + se2 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935) })

set_option hygiene false in
local macro "transferEns" : term => `(cdlIn![uint se1, uint se2, old, oldNet, bool r]{ r == true ∧
  (msg.sender != se1 → find(storage, balanceOf[msg.sender]) = find(old, balanceOf[msg.sender]) - se2 ∧
    find(storage, balanceOf[se1]) = find(old, balanceOf[se1]) + se2) ∧
  (msg.sender == se1 → find(storage, balanceOf[msg.sender]) = find(old, balanceOf[msg.sender])) })

set_option hygiene false in
/-- `assignable balanceOf[msg.sender], balanceOf[recipient];` -/
local macro "transferFrame" : term => `(cdlIn![uint se1, uint se2, old, oldNet, bool r]{
  find(storage, totalSupply) = find(old, totalSupply) ∧
  (∀ uint k; (k != msg.sender ∧ k != se1 → find(storage, balanceOf[k]) = find(old, balanceOf[k]))) ∧
  (∀ uint k; ∀ uint j; find(storage, allowance[k][j]) = find(old, allowance[k][j])) })

set_option hygiene false in
local macro "selfTransfer" : term => `(cdlIn![uint se1, uint se2]{ msg.sender == se1 })

/-- A funded self-transfer returns: the credit reads the debited balance. -/
theorem transfer_self : FunContract (call_part% 1 transferCall) (call_part% 2 transferCall)
    (.and transferReq selfTransfer) (.and transferEns transferFrame) .diamond := by
  refine FunContract.ofValid' (args := call_part% 0 transferCall) ?_
  symex_close_keys

/-- A funded transfer to another account with headroom returns. -/
theorem transfer_other : FunContract (call_part% 1 transferCall) (call_part% 2 transferCall)
    (.and transferReq (.not selfTransfer)) (.and transferEns transferFrame) .diamond := by
  refine FunContract.ofValid' (args := call_part% 0 transferCall) ?_
  sol_symex; sol_close

/-- Where `requires` fails, `transfer` does not return. -/
theorem transfer_fails : FunContract (call_part% 1 transferCall) (call_part% 2 transferCall)
    (.not transferReq) .ff .box := by
  refine funContract_cases selfTransfer ?_ ?_ <;>
    (refine FunContract.ofValid' (args := call_part% 0 transferCall) ?_; sol_symex; sol_close)

/-- `function transfer(address recipient, uint amount) returns (bool)` returns `true` exactly
where the sender has the funds and, unless it pays itself, the recipient's balance fits. -/
theorem transfer_total : TotalSpec (call_part% 1 transferCall) (call_part% 2 transferCall)
    transferReq transferEns transferFrame :=
  totalSpec_of_contracts (funContract_cases selfTransfer transfer_self transfer_other) transfer_fails

/-! ## `transferFrom` and `approve` -/

def transferFromCall : Fml ERC20 [] := dl!{ [ bool ok = transferFrom(s, r, amount); ] true }

set_option hygiene false in
/-- `transfer`'s condition for `sender`, and enough allowance for `msg.sender`. -/
local macro "transferFromReq" : term => `(cdlIn![uint se1, uint se2, uint se3]{
  se3 <= allowance[se1][msg.sender] ∧ se3 <= balanceOf[se1] ∧ (se1 == se2 ∨
    balanceOf[se2] + se3 <= 115792089237316195423570985008687907853269984665640564039457584007913129639935) })

set_option hygiene false in
local macro "transferFromEns" : term => `(cdlIn![uint se1, uint se2, uint se3, old, oldNet, bool r]{
  r == true ∧ find(storage, allowance[se1][msg.sender]) = find(old, allowance[se1][msg.sender]) - se3 ∧
  (se1 != se2 → find(storage, balanceOf[se1]) = find(old, balanceOf[se1]) - se3 ∧
    find(storage, balanceOf[se2]) = find(old, balanceOf[se2]) + se3) ∧
  (se1 == se2 → find(storage, balanceOf[se1]) = find(old, balanceOf[se1])) })

set_option hygiene false in
/-- `assignable allowance[sender][msg.sender], balanceOf[sender], balanceOf[recipient];`, the
two-key frame split at the owner. -/
local macro "transferFromFrame" : term => `(cdlIn![uint se1, uint se2, uint se3, old, oldNet, bool r]{
  find(storage, totalSupply) = find(old, totalSupply) ∧
  (∀ uint k; (k != se1 ∧ k != se2 → find(storage, balanceOf[k]) = find(old, balanceOf[k]))) ∧
  (∀ uint k; ∀ uint j; (k != se1 → find(storage, allowance[k][j]) = find(old, allowance[k][j]))) ∧
  (∀ uint j; (j != msg.sender → find(storage, allowance[se1][j]) = find(old, allowance[se1][j]))) })

set_option hygiene false in
local macro "selfTransferFrom" : term => `(cdlIn![uint se1, uint se2, uint se3]{ se1 == se2 })

/-- `transferFrom` from an account to itself, with funds and allowance, returns. -/
theorem transferFrom_self : FunContract (call_part% 1 transferFromCall) (call_part% 2 transferFromCall)
    (.and transferFromReq selfTransferFrom) transferFromEns .diamond := by
  refine FunContract.ofValid' (args := call_part% 0 transferFromCall) ?_
  symex_close_keys

/-- `transferFrom` between two accounts, with funds, allowance and headroom, returns. -/
theorem transferFrom_other : FunContract (call_part% 1 transferFromCall) (call_part% 2 transferFromCall)
    (.and transferFromReq (.not selfTransferFrom)) transferFromEns .diamond := by
  refine FunContract.ofValid' (args := call_part% 0 transferFromCall) ?_
  sol_symex; sol_close

/-- Where `transferFrom` returns, it wrote nothing outside its `assignable` clause. -/
theorem transferFrom_frame : FunContract (call_part% 1 transferFromCall) (call_part% 2 transferFromCall)
    .tt transferFromFrame .box := by
  refine FunContract.ofValid' (args := call_part% 0 transferFromCall) ?_
  sol_symex; sol_close

/-- Where `requires` fails, `transferFrom` from an account to itself does not return. -/
theorem transferFrom_self_fails : FunContract (call_part% 1 transferFromCall)
    (call_part% 2 transferFromCall) (.and (.not transferFromReq) selfTransferFrom) .ff .box := by
  refine FunContract.ofValid' (args := call_part% 0 transferFromCall) ?_
  symex_close_keys

/-- Where `requires` fails, `transferFrom` between two accounts does not return. -/
theorem transferFrom_other_fails : FunContract (call_part% 1 transferFromCall)
    (call_part% 2 transferFromCall) (.and (.not transferFromReq) (.not selfTransferFrom)) .ff .box := by
  refine FunContract.ofValid' (args := call_part% 0 transferFromCall) ?_
  sol_symex; sol_close

/-- `function transferFrom(address sender, address recipient, uint amount) returns (bool)`
returns `true` exactly where the allowance and `transfer`'s condition for `sender` hold. -/
theorem transferFrom_total : TotalSpec (call_part% 1 transferFromCall) (call_part% 2 transferFromCall)
    transferFromReq transferFromEns transferFromFrame :=
  totalSpec_of_contracts
    (funContract_frame (funContract_cases selfTransferFrom transferFrom_self transferFrom_other)
      transferFrom_frame)
    (funContract_cases selfTransferFrom transferFrom_self_fails transferFrom_other_fails)

def approveCall : Fml ERC20 [] := dl!{ [ bool ok = approve(s, amount); ] true }

/-- `function approve(address spender, uint amount) returns (bool)` always returns `true`,
and writes `allowance[msg.sender][spender]` only. -/
theorem approve_total : TotalSpec (call_part% 1 approveCall) (call_part% 2 approveCall)
    cdlIn![uint se1, uint se2]{ true }
    cdlIn![uint se1, uint se2, old, oldNet, bool r]{
      r == true ∧ find(storage, allowance[msg.sender][se1]) = se2 }
    cdlIn![uint se1, uint se2, old, oldNet, bool r]{
      find(storage, totalSupply) = find(old, totalSupply) ∧
      (∀ uint k; find(storage, balanceOf[k]) = find(old, balanceOf[k])) ∧
      (∀ uint k; ∀ uint j; (k != msg.sender → find(storage, allowance[k][j]) = find(old, allowance[k][j]))) ∧
      (∀ uint j; (j != se1 → find(storage, allowance[msg.sender][j]) = find(old, allowance[msg.sender][j]))) } := by
  refine ⟨FunContract.ofValid' (args := call_part% 0 approveCall) ?_, fun _ h => absurd trivial h⟩
  sol_symex; sol_close

/-! ## The port's open diamonds -/

/-- `transfer` returns `true` on valid words with funds and headroom. -/
theorem transfer_noOverflow : ⊨ᶠ transfer_noOverflow_obligation := by
  unfold transfer_noOverflow_obligation
  sol_step
  total_contract .nonpayable (recast transfer_total)
  all_goals (sol_symex; sol_close)

/-- `transferFrom` returns `true` on valid words with allowance, funds and headroom. -/
theorem transferFrom_noOverflow : ⊨ᶠ transferFrom_noOverflow_obligation := by
  unfold transferFrom_noOverflow_obligation
  sol_step
  total_contract .nonpayable (recast transferFrom_total)
  all_goals (sol_symex; sol_close)

/-- `_mint` returns on valid words with headroom. -/
theorem mintCore_noOverflow : ⊨ᶠ mintCore_noOverflow_obligation := by
  unfold mintCore_noOverflow_obligation
  total_contract .nonpayable mintCore_total
  all_goals (sol_symex; sol_close)

/-- `_burn` returns on valid words with funds. -/
theorem burnCore_noOverflow : ⊨ᶠ burnCore_noOverflow_obligation := by
  unfold burnCore_noOverflow_obligation
  total_contract .nonpayable burnCore_total
  all_goals (sol_symex; sol_close)

/-- `mint` returns on valid words with headroom. -/
theorem mint_noOverflow : ⊨ᶠ mint_noOverflow_obligation := by
  unfold mint_noOverflow_obligation
  total_contract .nonpayable mint_total
  all_goals (sol_symex; sol_close)

/-- `burn` returns on valid words with funds. -/
theorem burn_noOverflow : ⊨ᶠ burn_noOverflow_obligation := by
  unfold burn_noOverflow_obligation
  total_contract .nonpayable burn_total
  all_goals (sol_symex; sol_close)

/-! ## The port's open boxes -/

/-- `approve`'s full clauses, the two-key allowance frame by cases on the owner. -/
theorem approve_obligation : ⊨ᶠ spec_approve := by
  unfold spec_approve
  symex_close_keys
  rename_i k _ _ j _ _ hne
  rename State ERC20 [] => σ
  refine Classical.byCases (p := k = σ.tx.msgSender.val) (fun hk => ?_) (fun hk => ?_)
  · subst hk
    have := hne rfl
    simp only [uint_rebuild]
    sol_close_reads_all
  · sol_close_reads_all

/-- `transferFrom`'s full clauses, by `transferFrom_total` at the box; the two-key allowance
frame by cases on the owner. -/
theorem transferFrom_obligation_valid : ⊨ᶠ transferFrom_obligation := by
  unfold transferFrom_obligation
  refine valid_of_conclusion ?_
  sol_step
  total_contract .nonpayable (recast transferFrom_total)
  · sol_symex; sol_close
  sol_symex; sol_merge; sol_close_unwrap; intro σ; sol_close_eval
  repeat intro _
  rename_i hAllow hAllow' hOther hSelf hSupply hBal hOwner hSpender _
  refine ⟨hSupply, hAllow, hAllow', hOther, hSelf, hBal, hSupply, hBal,
    fun k hk hk' j hj hj' hne => ?_⟩
  refine Classical.byCases ?_ (hOwner k hk hk' j hj hj')
  intro h; subst h; exact hSpender j hj hj' (hne rfl)

/-! ## Control: funds do not suffice -/

/-- Account `5` holds the largest word, and `msg.sender` (`0`) holds `1`. -/
def fullStorage : Option (Storage ERC20) := do
  let s ← (State.init ERC20).storage.save ⟨"balanceOf", rfl, .key ⟨5, rfl⟩ .nil⟩
    (.prim ⟨115792089237316195423570985008687907853269984665640564039457584007913129639935, by decide⟩)
  s.save ⟨"balanceOf", rfl, .key (State.init ERC20).tx.msgSender .nil⟩ (.prim ⟨1, by decide⟩)

theorem fullStorage_isSome : fullStorage.isSome = true := by decide +kernel

/-- `transfer(5, 1)` over that storage, its parameters bound. -/
def full : State ERC20 [.val .uint, .val .uint] :=
  (((State.init ERC20).withStorage (fullStorage.get fullStorage_isSome)).push
    (t := .val .uint) ⟨5, rfl⟩).push (t := .val .uint) ⟨1, rfl⟩

/-- The balance check passes there, and the recipient is another account. -/
theorem full_funded : holds full cdlIn![uint se1, uint se2]{
    se2 <= balanceOf[msg.sender] ∧ msg.sender != se1 } := by
  constructor
  · show _ = _
    decide +kernel
  · show ¬ (_ = _)
    decide +kernel

/-- The frame of `transfer`'s body. -/
abbrev TransferFrame : Ctx := [.val .bool, .val .uint, .val .uint]

/-- `s₁` returns from `σ`, and `s₂` reverts after it. -/
def okThenRevert (σ : State ERC20 TransferFrame) (s₁ s₂ : Stmt ERC20 TransferFrame TransferFrame) : Bool :=
  match s₁.run σ with
  | .ok o => match s₂.run o.st with
    | .error .revert => true
    | _ => false
  | .error _ => false

theorem of_okThenRevert {σ : State ERC20 TransferFrame} {s₁ s₂ : Stmt ERC20 TransferFrame TransferFrame}
    (h : okThenRevert σ s₁ s₂ = true) : ∃ o, s₁.run σ = .ok o ∧ s₂.run o.st = .error .revert := by
  unfold okThenRevert at h
  split at h
  · rename_i o ho
    split at h
    · exact ⟨o, ho, by assumption⟩
    · cases h
  · cases h

/-- From `full`, `transfer`'s first statement `s₁` (the debit) returns and its second `s₂` (the
recipient's addition) reverts, and so does the body. -/
theorem credit_reverts : ∃ (s₁ s₂ : Stmt ERC20 TransferFrame TransferFrame)
    (rest : Prog ERC20 TransferFrame TransferFrame) (o : _),
    (call_part% 2 transferCall) = Prog.cons s₁ (.cons s₂ rest) ∧
      s₁.run ((call_part% 1 transferCall).enterT full).st = .ok o ∧
      s₂.run o.st = .error .revert ∧
      Prog.run ((call_part% 1 transferCall).enterT full).st (call_part% 2 transferCall) =
        .error .revert :=
  have ⟨o, h₁, h₂⟩ := of_okThenRevert (σ := ((call_part% 1 transferCall).enterT full).st)
    (by decide +kernel)
  ⟨_, _, _, o, rfl, h₁, h₂, run_second_reverts h₁ h₂⟩

/-! ## Axiom pins -/

/-- info: 'Solidity.Examples.TotalSpecs.TokenERC20.mintCore_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mintCore_total

/-- info: 'Solidity.Examples.TotalSpecs.TokenERC20.burnCore_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms burnCore_total

/-- info: 'Solidity.Examples.TotalSpecs.TokenERC20.mint_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mint_total

/-- info: 'Solidity.Examples.TotalSpecs.TokenERC20.burn_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms burn_total

/-- info: 'Solidity.Examples.TotalSpecs.TokenERC20.transfer_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms transfer_total

/-- info: 'Solidity.Examples.TotalSpecs.TokenERC20.transferFrom_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms transferFrom_total

/-- info: 'Solidity.Examples.TotalSpecs.TokenERC20.approve_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms approve_total

/-- info: 'Solidity.Examples.TotalSpecs.TokenERC20.transfer_noOverflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms transfer_noOverflow

/-- info: 'Solidity.Examples.TotalSpecs.TokenERC20.transferFrom_noOverflow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms transferFrom_noOverflow

/-- info: 'Solidity.Examples.TotalSpecs.TokenERC20.mintCore_noOverflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mintCore_noOverflow

/-- info: 'Solidity.Examples.TotalSpecs.TokenERC20.burnCore_noOverflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms burnCore_noOverflow

/-- info: 'Solidity.Examples.TotalSpecs.TokenERC20.mint_noOverflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms mint_noOverflow

/-- info: 'Solidity.Examples.TotalSpecs.TokenERC20.burn_noOverflow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms burn_noOverflow

/-- info: 'Solidity.Examples.TotalSpecs.TokenERC20.approve_obligation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms approve_obligation

/-- info: 'Solidity.Examples.TotalSpecs.TokenERC20.transferFrom_obligation_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms transferFrom_obligation_valid

/-- info: 'Solidity.Examples.TotalSpecs.TokenERC20.credit_reverts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms credit_reverts

end Solidity.Examples.TotalSpecs.TokenERC20
