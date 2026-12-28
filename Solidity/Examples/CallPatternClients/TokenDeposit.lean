import Solidity.Examples.SumInvariants.Burnable

/-!
# A vault that books token deposits

A client of `Solidity.Goals.externalCallPatterns`: `TokenVault.deposit(v)` pulls `v` tokens with
the SafeERC20 `transferFrom` pattern and adds `v` to `booked`.

**The ledger is an assumption about the token, not state of the model.** The semantics keeps no
state of another contract, so a `TokenMove` (balances before and after, the amount, the credit)
is a ghost the theorems quantify over: that the token moved so is assumed, never derived.

* `deposit_result`: without callbacks `deposit` runs as SafeERC20's call followed by the checked
  `booked += v`, under `standardERC20` alone; `deposit_result_needs_standard`: not without it.
* `deposit_backed`: without callbacks, a successful `deposit` keeps `booked` at most the vault's
  token balance (`Backed`), under `balanceAccounting` and `noFeeOnTransfer`. `standardERC20` is
  not used: a run that succeeds in the model had a `true` return. Nothing is claimed of `deposit`
  with callbacks.
* `deposit_backed_denied`: the goal's policy refuses that proof when `noFeeOnTransfer` is denied.
* `fee_breaks_backing`: a fee-charging move that keeps the accounting, after which `booked`
  exceeds the balance.
* `depositMeasured` books the difference of two `balanceOf` reads, in two readings of the calls:
  * Callback runs (`ExecP`) of its body, whose end state holds the reads; each call may return
    anything. `measured_backed`: `Backed` is kept if the reads are the ledger's balances, whatever
    the fee, under `noCallbackDuringCall`; `measured_needs_quiet`: not without it.
    `measured_fee_run`: a run with a fee. That the reads are the ledger's is a further assumption
    about the token; no `ProtocolAssumption` names it, so it stands in the conclusion.
  * The call without callbacks (`Prog.run`). `measured_run_backed`: `Backed` is kept under
    `balanceAccounting`. There identical calls of one transaction have one recorded outcome, so both
    reads agree and nothing is booked (`measured_body_run`): with a nonzero credit they are not both
    the ledger's balances, and this run does not describe an honest token.

A run that reverts has no end state; `Backed` is stated of the runs that succeed.
-/

namespace Solidity.Examples.CallPatternClients.TokenDeposit

open Solidity.CallPatterns MappingSum
open Semantics hiding Word
open SumInvariants.Accounting (checked)
open SumInvariants.Burnable (declValue)

/-- The vault: `deposit` books the amount, `depositMeasured` the measured difference. -/
def TokenVault : Contract := contract!{
  address asset;
  uint booked;
  function deposit(uint v) {
    try I(asset).transferFrom(msg.sender, address(this), v) returns (bool ok) {
      require(ok);
    } catch { revert(); }
    booked += v;
  }
  function depositMeasured(uint v) {
    uint pre = 0;
    uint post = 0;
    try I(asset).balanceOf(address(this)) returns (uint b) { pre = b; } catch { revert(); }
    try I(asset).transferFrom(msg.sender, address(this), v) returns (bool ok) {
      require(ok);
    } catch { revert(); }
    try I(asset).balanceOf(address(this)) returns (uint b) { post = b; } catch { revert(); }
    booked += post - pre;
  }
}
local instance : InContract := ⟨TokenVault⟩

/-- `booked`. -/
abbrev booked : SRef TokenVault (.prim .uint) := .ofRoot "booked" rfl
/-- The address `asset` holds. -/
def token (s : Storage TokenVault) : Word :=
  SVal.view (s.get (f := "asset") (T := .prim .uint) rfl)

/-! ## `deposit` without callbacks -/

/-- A state `deposit(v)` or `depositMeasured(v)` is called in, `v` its one local. -/
abbrev DepositState := State TokenVault [.val .uint]
/-- `v`. -/
abbrev amount (σ : DepositState) : Word := σ.env.1
/-- The state of the token call: `asset` is read into a fresh local first. -/
def calling (σ : DepositState) : State TokenVault [.val .uint, .val .uint] :=
  σ.push (t := .val .uint) (token σ.storage)
/-- `I(asset).transferFrom(msg.sender, address(this), v)` as the SafeERC20 pattern. -/
def pull : SafeCall TokenVault [.val .uint, .val .uint] :=
  ⟨.local .here, .transferFrom (.env .msgSender rfl) (.env .selfAddress rfl) (.local (.there .here))⟩

/-- `deposit(v)` by what the token call accepts: revert where it is refused or `booked + v` is no
`uint`, else the same state with `booked` that sum (the `getD` is never used, `deposit_books`). -/
def depositBy (accepts : Option ExtResult → Bool) (σ : DepositState) :
    TRes (Out TokenVault σ.H [.val .uint]) :=
  if accepts (pull.outcome (calling σ)) then
    match PrimTy.uint.ofInt? (readWord σ.storage booked + (amount σ).val) with
    | some b => .ok ⟨σ.withStorage ((σ.storage.save booked (.prim b)).getD σ.storage),
        List.prefix_refl _⟩
    | none => .error .revert
  else .error .revert

/-- `booked += v;`. -/
def depositRest : Prog TokenVault [.val .uint, .val .uint] [.val .uint, .val .uint] :=
  .cons (.opAssign .add rfl rfl (.root "booked" rfl) (.simple (.local (.there .here)))) .nil
/-- A last statement's run is the program's. -/
theorem seq_nil {Γ Δ : Ctx} {X : TStep TokenVault Γ Δ} {σ : State TokenVault Γ}
    {r : TRes (Out TokenVault σ.H Δ)} (h : X σ = r) : TRun.seq X TRun.nil σ = r := by
  unfold TRun.seq; rw [h]; cases r <;> rfl
/-- `booked += v;` is the checked sum. -/
theorem rest_run (τ : State TokenVault [.val .uint, .val .uint]) :
    depositRest.run τ = match PrimTy.uint.ofInt? (readWord τ.storage booked + τ.env.2.1.val) with
      | some b => .ok ⟨τ.withStorage ((τ.storage.save booked (.prim b)).getD τ.storage),
          List.prefix_refl _⟩
      | none => .error .revert := by
  have store : depositRest.run τ =
      TRun.seq (fun τ : State TokenVault [.val .uint, .val .uint] =>
        opStoreT τ .add booked τ.env.2.1) TRun.nil τ := rfl
  have hf : τ.storage.find booked = some (τ.storage.get booked.hroot) := rfl
  rw [store]; apply seq_nil; dsimp only; unfold opStoreT readWord; rw [hf]
  cases τ.storage.get booked.hroot with | prim old =>
  have hc : compoundT .add .uint (PrimTy.key (p := .uint) (SVal.view (.prim old)))
      (PrimTy.key (p := .uint) τ.env.2.1) = PrimTy.uint.ofInt? (old.val + τ.env.2.1.val) := rfl
  simp only [TRes.ofOpt, bind, Except.bind, hc]
  cases PrimTy.uint.ofInt? (old.val + τ.env.2.1.val) <;> rfl

/-- `deposit(v);` runs as `depositBy` of whatever acceptance describes its token call. -/
theorem run_by {accepts : Option ExtResult → Bool} {σ : DepositState}
    (h : pull.stmt.runR (calling σ) = SafeCall.resultBy accepts pull (calling σ)) :
    Prog.run σ sumCall[TokenVault]{ deposit } = depositBy accepts σ := by
  let body : TStep TokenVault [.val .uint] [.val .uint, .val .uint] :=
    TRun.seq (TRun.declLocal .uint (some (.read (.root "asset" rfl))))
      (TRun.seq pull.stmt.runR depositRest.runR)
  have source : Prog.run σ sumCall[TokenVault]{ deposit } = TRun.seq (fun σ : DepositState =>
      TRun.callFrom (.rets .nil) (.push .refl) body σ ⟨σ, List.prefix_refl _⟩) TRun.nil σ := rfl
  have enter : body σ = ((TRun.seq pull.stmt.runR depositRest.runR) (calling σ)).map
      fun o => ⟨o.st, (List.prefix_refl _).trans o.ext⟩ := rfl
  have rest := rest_run (calling σ)
  change depositRest.runR (calling σ) = _ at rest
  rw [source]; apply seq_nil; unfold TRun.callFrom; dsimp only; rw [enter]
  unfold depositBy TRun.seq; rw [h]; unfold SafeCall.resultBy
  cases accepts (pull.outcome (calling σ))
  · rfl
  · simp only [if_true]; rw [rest]
    show _ = match PrimTy.uint.ofInt?
        (readWord (calling σ).storage booked + (calling σ).env.2.1.val) with
      | some b => _ | none => _
    cases PrimTy.uint.ofInt? (readWord (calling σ).storage booked + (calling σ).env.2.1.val) <;> rfl

/-- **`deposit(v);` without callbacks is SafeERC20's `safeTransferFrom` and `booked += v;`**, under
`standardERC20`, the only premise listed. -/
theorem deposit_result (σ : DepositState) :
    ProtocolProof (pull.safePremises (calling σ))
      (Prog.run σ sumCall[TokenVault]{ deposit } = depositBy safeAccepts σ) :=
  have ⟨safe, _⟩ := externalCallPatterns_sound
  fun premises => run_by (safe _ _ pull (calling σ) premises)
example (σ : DepositState) :
    ProtocolPremise.reportKeys (pull.safePremises (calling σ)) = ["standardERC20"] := rfl

/-! ## The ledger -/

/-- `booked` is at most the vault's token balance on the ledger. -/
def Backed {Γ : Ctx} (σ : State TokenVault Γ) (ledger : TokenLedger) : Prop :=
  readWord σ.storage booked ≤ ledger σ.tx.selfAddress.1.toNat
/-- A successful `deposit(v);` adds exactly `v` to `booked`. -/
theorem deposit_books {σ : DepositState} {o}
    (hr : Prog.run σ sumCall[TokenVault]{ deposit } = .ok o) :
    readWord o.st.storage booked = readWord σ.storage booked + (amount σ).val ∧ o.st.tx = σ.tx := by
  rw [run_by (pull.run _)] at hr; unfold depositBy at hr
  split at hr
  case isFalse => cases hr
  split at hr <;> cases hr
  rename_i b hb
  exact ⟨(read_save (p := booked) (s := σ.storage) (v := b) rfl).trans (checked hb), rfl⟩
/-- The premises of `deposit_backed`: the token keeps its books and takes no fee. -/
def ledgerPremises (m : TokenMove) : List ProtocolPremise := [m.accountingPremise, m.feePremise]

/-- **Without callbacks a successful `deposit(v);` keeps `booked` at most the vault's token balance**,
when the token moved as the call's arguments say (`hm`), under `balanceAccounting` and
`noFeeOnTransfer`. The first includes `src ≠ dst`: a deposit by the vault itself is not covered. -/
theorem deposit_backed (σ : DepositState) (o) (m : TokenMove)
    (hr : Prog.run σ sumCall[TokenVault]{ deposit } = .ok o)
    (hm : pull.move (calling σ) m.pre m.post m.credit = some m) (h : Backed σ m.pre) :
    ProtocolProof (ledgerPremises m) (Backed o.st m.post) := by
  intro premises
  obtain ⟨_, _, _, _, gains, _⟩ := externalCallPatterns_sound
  simp only [SafeCall.move, pull, Option.some.injEq] at hm
  have hd : m.dst = σ.tx.selfAddress.1.toNat := by rw [← hm]; rfl
  have ha : m.amount = (amount σ).1.toNat := by rw [← hm]; rfl
  have gain := gains m _ hd premises
  have := PrimTy.uint_nonneg (amount σ)
  unfold Backed at h ⊢
  rw [(deposit_books hr).1, (deposit_books hr).2, gain, ha]
  omega

/-- **Denying `noFeeOnTransfer` refuses the proof of `deposit_backed`**, by the goal's policy. -/
theorem deposit_backed_denied (m : TokenMove) :
    ProtocolAssumption.allows [] [.noFeeOnTransfer]
      ((ledgerPremises m).map ProtocolPremise.assumption) = false :=
  have ⟨_, _, _, _, _, _, _, _, _, deny, _⟩ := externalCallPatterns_sound
  deny _ _ (.tail _ (.head _))
/-- Denying only keys that proof does not list admits it. -/
example (m : TokenMove) : ProtocolAssumption.allows [] [.standardERC20, .noCallbackDuringCall]
    ((ledgerPremises m).map ProtocolPremise.assumption) = true := rfl

/-! ## Controls on `deposit` -/

/-- The token at address `7` and `booked` at `n`. -/
def vault (n : Word) : Storage TokenVault :=
  ((Storage.init TokenVault).save (.ofRoot "asset" rfl) (.prim ⟨7, rfl⟩)
    |>.bind (·.save booked (.prim n))).getD (Storage.init TokenVault)
/-- Address `0` enters the vault (address `1`) with `v = 2`, `booked` at `10`; the token call ends
as `r`. -/
def entering (r : ExtResult) : DepositState :=
  { storage := vault ⟨10, rfl⟩, H := [], heap := Heap.empty, env := (⟨2, rfl⟩, ()),
    tx := { selfAddress := ⟨1, rfl⟩
            ext := [(⟨⟨7, rfl⟩, "transferFrom", [.uint ⟨0, rfl⟩, .uint ⟨1, rfl⟩, .uint ⟨2, rfl⟩]⟩, r)] } }
/-- `standardERC20` is needed: on an empty return SafeERC20 goes on and the model reverts. -/
theorem deposit_result_needs_standard :
    ∃ σ, pull.outcome (calling σ) = some (.ok []) ∧
      Prog.run σ sumCall[TokenVault]{ deposit } ≠ depositBy safeAccepts σ :=
  ⟨entering (.ok []), rfl, fun h => absurd (congrArg Except.isOk h) (by decide +kernel)⟩

/-- **A fee breaks the backing**: `2` are sent and booked, `1` arrives (`feeMove`). The token keeps
its books, `booked` starts at the balance `10` and ends at `12` with a balance of `11`. -/
theorem fee_breaks_backing : ∃ (σ : DepositState) (o : Out TokenVault σ.H [.val .uint]),
    Prog.run σ sumCall[TokenVault]{ deposit } = .ok o ∧
    pull.move (calling σ) feeMove.pre feeMove.post feeMove.credit = some feeMove ∧
    feeMove.Accounting ∧ ¬ feeMove.FeeFree ∧ Backed σ feeMove.pre ∧
    (feeMove.post o.st.tx.selfAddress.1.toNat : Int) < readWord o.st.storage booked := by
  refine ⟨entering (.ok [⟨1, rfl⟩]), ⟨(entering (.ok [⟨1, rfl⟩])).withStorage
      (((vault ⟨10, rfl⟩).save booked (.prim ⟨12, rfl⟩)).getD (vault ⟨10, rfl⟩)), List.prefix_refl _⟩,
    (run_by (pull.run _)).trans rfl, rfl, feeMove_accounting, by unfold TokenMove.FeeFree; decide, ?_, ?_⟩
  · unfold Backed; decide +kernel
  · decide +kernel

/-! ## Booking the measured difference -/

/-- `into = I(asset).balanceOf(address(this))` as the goal's `balanceOf` pattern. -/
def balanceOfSelf {Γ : Ctx} (into : Idx (.val .uint :: Γ) (.val .uint)) :
    BalanceOf TokenVault (.val .uint :: Γ) := ⟨.local .here, .env .selfAddress rfl, into⟩
/-- `try I(asset).balanceOf(address(this)) returns (uint b) { into = b; } catch { revert(); }`: as
elaborated, `balanceOfSelf`'s statement but for the recorded mode and the binder's name. -/
def readBalance {Γ : Ctx} (x : Var) (into : Idx (.val .uint :: Γ) (.val .uint)) :
    Stmt TokenVault (.val .uint :: Γ) (.val .uint :: Γ) :=
  .tryCall { (balanceOfSelf into).ext with mode := .call } (Binders.nil.snoc .uint x)
    (balanceOfSelf into).assign SafeCall.revertProg .none SafeCall.revertProg SafeCall.revertProg
    .nil .nil false
/-- The locals `depositMeasured` ends with: three reads of `asset`, `post`, `pre`, `v`. -/
abbrev Measured : Ctx := [.val .uint, .val .uint, .val .uint, .val .uint, .val .uint, .val .uint]
/-- Those at the token call: `asset` twice, `post`, `pre`, `v`. -/
abbrev Measuring : Ctx := [.val .uint, .val .uint, .val .uint, .val .uint, .val .uint]
/-- The token call of `depositMeasured`. -/
def measuredCall : SafeCall TokenVault Measuring :=
  ⟨.local .here, .transferFrom (.env .msgSender rfl) (.env .selfAddress rfl)
    (.local (.there (.there (.there (.there .here)))))⟩
/-- The pattern call at `measuredCall`. -/
def takeTokens (x : Var) : Stmt TokenVault Measuring Measuring := safeTry measuredCall.ext x
/-- The capture of `asset` before a call. -/
def readAsset {Γ : Ctx} (n : Nat) : Stmt TokenVault Γ (.val .uint :: Γ) :=
  .declLocal .uint (.fresh "se" n) (some (.read (.root "asset" rfl)))
/-- `booked += post - pre;`. -/
def bookMeasured : Prog TokenVault Measured Measured :=
  .cons (.opAssign .add rfl rfl (.root "booked" rfl) (.binop .sub rfl rfl
    (.simple (.local (.there (.there (.there .here)))))
    (.simple (.local (.there (.there (.there (.there .here)))))))) .nil
/-- The body of `depositMeasured`, whose end state still holds what the two reads returned. -/
def measuredBody : Prog TokenVault [.val .uint] Measured :=
  .cons (.declLocal .uint (.fresh "se" 2) (some (.simple (.lit 0 rfl)))) <|
  .cons (.declLocal .uint (.fresh "se" 3) (some (.simple (.lit 0 rfl)))) <|
  .cons (readAsset 7) <| .cons (readBalance (.fresh "se" 4) (.there (.there .here))) <|
  .cons (readAsset 8) <| .cons (takeTokens (.fresh "se" 5)) <|
  .cons (readAsset 9) <|
    .cons (readBalance (.fresh "se" 6) (.there (.there (.there .here)))) bookMeasured
/-- `depositMeasured(v);` is a call of `measuredBody`. -/
theorem measured_source : sumCall[TokenVault]{ depositMeasured } =
    .cons (.call "depositMeasured" (Args.nil.snoc .uint (.fresh "se" 1) (.simple (.local .here)))
      (.rets .nil) measuredBody) .nil := rfl
/-- What the first `balanceOf` call returned, `pre`. -/
def before (t : State TokenVault Measured) : Word :=
  TEnv.get (.there (.there (.there (.there .here)))) t.env
/-- What the second one returned, `post`. -/
def after (t : State TokenVault Measured) : Word := TEnv.get (.there (.there (.there .here))) t.env

section Rules
variable {Γ Δ : Ctx} {σ : State TokenVault Γ} {J : StateInv TokenVault} {x : Var}
  {i : Idx (.val .uint :: Γ) (.val .uint)} {τ : State TokenVault (.val .uint :: Γ)}
  {P : Prog TokenVault (.val .uint :: Γ) Δ} {Q : State TokenVault Δ → Prop}
/-- `booked += x - y;` for locals `x` and `y`. -/
theorem bookDifference {i j : Idx Γ (.val .uint)} {Q : State TokenVault Γ → Prop}
    (h : ∀ t : Storage TokenVault, readWord t booked = readWord σ.storage booked +
      ((TEnv.get i σ.env : Word).val - (TEnv.get j σ.env : Word).val) → Q (σ.withStorage t)) :
    After σ (TRun.opAssign .add (.root "booked" rfl)
      (.binop .sub rfl rfl (.simple (.local i)) (.simple (.local j)))) Q := by
  intro o hr; obtain ⟨d, hd, hr⟩ := tbind_ok_inv hr
  have hd := checked (x := (TEnv.get i σ.env : Word).val - (TEnv.get j σ.env : Word).val)
    (TRes.ofOpt_ok hd)
  refine SumInvariants.Operations.store (p := booked) (op := .add) (x := d)
    (fun v t hv ht => h t ?_) o hr
  rw [read_save ht, checked (x := readWord σ.storage booked + d.val) hv, hd]
/-- A callback run of a balance read: any word comes back, in any state `J` allows. -/
theorem afterC_balance (exit : J.at τ) (h : ∀ st nt sb w, J.at (τ.havoc st nt sb) →
      AfterC J ((τ.havoc st nt sb).setLocal i w) P Q) :
    AfterC J τ (.cons (readBalance x i) P) Q := by
  refine AfterC.cons fun o he => ?_
  generalize hs : readBalance x i = s at he
  unfold readBalance at hs
  cases he <;> (try cases hs) <;> (try (rename_i hf; simp [Stmt.forksIn] at hf; done))
  case tryRevert | tryDecode => trivial
  case tryViolated hJ => exact hJ exit
  case tryOk =>
    rename_i st nt sb _ _ _ resumed r _ _ hp _
    cases hp with
    | cons hs hp =>
      cases hs.eq_run_of_forksIn rfl; cases hp
      exact h st nt sb r.1 resumed
    | halt hs | violated hs => cases hs.eq_run_of_forksIn rfl
  case tryError hp _ | tryPanic hp _ | tryOther hp _ => rw [SafeCall.execP_revert hp]; trivial
/-- A balance read without callbacks, by the goal's `balanceOf` pattern: the recorded word. -/
theorem after_balance {R : State TokenVault (.val .uint :: Γ) → Prop}
    (h : ∀ w ws, (balanceOfSelf i).outcome τ = some (.ok (w :: ws)) → R (τ.setLocal i w)) :
    After τ (readBalance x i).runC R := by
  intro o hr
  obtain ⟨_, _, _, reads, _⟩ := externalCallPatterns_sound
  rw [← Stmt.runR_eq] at hr
  change (balanceOfSelf i).stmt.runR τ = _ at hr
  rw [reads] at hr; unfold BalanceOf.result at hr
  split at hr <;> cases hr
  exact h _ _ ‹_›
/-- A balance read may return `w` and leave the state. -/
theorem reaches_balance (w : Word) (exit : J.at τ) (h : Reaches J (τ.setLocal i w) P Q) :
    Reaches J τ (.cons (readBalance x i) P) Q :=
  .cons (.tryOk (st := τ.storage) (nt := τ.net) (sb := τ.selfBalance) (vs := [w])
    (r := show TEnv TokenVault τ.H [.val .uint] from (w, ())) (rest := []) exit exit rfl
    (.cons (.det rfl) .nil) nofun) h
end Rules

/-- The token call without callbacks changes nothing where it succeeds. -/
theorem after_token {x : Var} {σ : State TokenVault _} {R : State TokenVault _ → Prop} (h : R σ) :
    After σ (takeTokens x).runC R := by
  intro o hr
  rw [← Stmt.runR_eq] at hr
  change measuredCall.stmt.runR σ = _ at hr
  rw [measuredCall.run] at hr; unfold SafeCall.resultBy at hr
  split at hr <;> cases hr
  exact h

/-- Without callbacks the two reads are one recorded outcome, so `depositMeasured` books nothing. -/
theorem measured_body_run {σ : DepositState} {o} (hr : Prog.run σ measuredBody = .ok o) :
    readWord o.st.storage booked = readWord σ.storage booked ∧ o.st.tx = σ.tx ∧
      before o.st = after o.st := by
  unfold Prog.run at hr; rw [Prog.runR_eq] at hr; revert o
  change After σ _ fun t => readWord t.storage booked = readWord σ.storage booked ∧ t.tx = σ.tx ∧
    before t = after t
  simp only [measuredBody, bookMeasured, readAsset, Prog.runC, Stmt.runC]
  iterate 3 (apply seq; apply declValue; intro _ h; cases h)
  apply seq; apply after_balance; intro w ws hw
  apply seq; apply declValue; intro _ h; cases h
  apply seq; apply after_token
  apply seq; apply declValue; intro _ h; cases h
  apply seq; apply after_balance; intro w' ws' hw'
  cases hw.symm.trans hw'
  apply seq; apply bookDifference; intro t ht
  apply MappingSum.done
  change readWord t booked = readWord σ.storage booked + (w.val - w.val) at ht
  exact ⟨by change readWord t booked = _; omega, rfl, rfl⟩
/-- `Backed` after the move, where the two reads were the ledger's balances before and after it. -/
def BackedIfRead (m : TokenMove) (t : State TokenVault Measured) : Prop :=
  (before t).val = m.pre t.tx.selfAddress.1.toNat →
    (after t).val = m.post t.tx.selfAddress.1.toNat → Backed t m.post

/-- **Booking the measured difference keeps `booked` at most the balance, whatever the fee**: `m` need
not satisfy `noFeeOnTransfer` nor `balanceAccounting`. It needs `noCallbackDuringCall`, and as in
the goal the invariant holds where control leaves (`exit`). `BackedIfRead` adds what no key names:
that the two reads are the ledger's balances. -/
theorem measured_backed (J : StateInv TokenVault) (σ : DepositState) (m : TokenMove)
    (exit : J.at σ) (h : Backed σ m.pre) :
    ProtocolProof [⟨.noCallbackDuringCall, SafeCall.NoCallback J σ⟩]
      (AfterC J σ measuredBody (BackedIfRead m)) := by
  intro premises
  have same : ∀ st nt sb, J.at (σ.havoc st nt sb) →
      st = σ.storage ∧ nt = σ.net ∧ sb = σ.selfBalance := fun st nt sb hj =>
    have e := (premises _ (.head _) : SafeCall.NoCallback J σ) st nt sb hj
    ⟨congrArg State.storage e, congrArg State.net e, congrArg State.selfBalance e⟩
  unfold measuredBody bookMeasured
  iterate 3 (refine .det rfl (declValue fun _ e => ?_); cases e)
  refine afterC_balance exit fun st nt sb w hj => ?_
  obtain ⟨rfl, rfl, rfl⟩ := same st nt sb hj
  refine .det rfl (declValue fun _ e => ?_); cases e
  refine .tokenCall exit fun st nt sb hj => ?_
  obtain ⟨rfl, rfl, rfl⟩ := same st nt sb hj
  refine .det rfl (declValue fun _ e => ?_); cases e
  refine afterC_balance exit fun st nt sb w' hj => ?_
  obtain ⟨rfl, rfl, rfl⟩ := same st nt sb hj
  refine .det rfl (bookDifference fun t ht => .nil fun hb ha => ?_)
  change w.val = _ at hb
  change w'.val = _ at ha
  change readWord t booked = readWord σ.storage booked + (w'.val - w.val) at ht
  unfold Backed at h ⊢
  change readWord t booked ≤ _
  change _ = (m.pre σ.tx.selfAddress.1.toNat : Int) at hb
  rw [ht, ha, hb]; omega

/-- `depositMeasured(v);` leaves the storage and transaction its body does. -/
theorem measured_call_run {σ : DepositState} {o}
    (hr : Prog.run σ sumCall[TokenVault]{ depositMeasured } = .ok o) : ∃ u,
    Prog.run σ measuredBody = .ok u ∧ o.st.storage = u.st.storage ∧ o.st.tx = u.st.tx := by
  have source : Prog.run σ sumCall[TokenVault]{ depositMeasured } = TRun.seq (fun σ : DepositState =>
    TRun.callFrom (.rets .nil) measuredBody.ext measuredBody.runR σ ⟨σ, List.prefix_refl _⟩)
    TRun.nil σ := rfl
  rw [source, seq_nil rfl] at hr; obtain ⟨u, hu, he⟩ := tbind_ok_inv hr
  cases he; exact ⟨u, hu, rfl, rfl⟩

/-- `depositMeasured(v);` without callbacks keeps `Backed` under `balanceAccounting` alone: nothing
is booked (`measured_body_run`) and a credit does not lower the balance. -/
theorem measured_run_backed {σ : DepositState} {o} (m : TokenMove)
    (hr : Prog.run σ sumCall[TokenVault]{ depositMeasured } = .ok o)
    (hd : m.dst = σ.tx.selfAddress.1.toNat) (h : Backed σ m.pre) :
    ProtocolProof [m.accountingPremise] (Backed o.st m.post) := by
  intro premises
  obtain ⟨_, _, credited, _⟩ : m.Accounting := premises _ (.head _)
  obtain ⟨u, hu, hs, ht⟩ := measured_call_run hr
  have run := measured_body_run hu
  unfold Backed at h ⊢
  rw [← hd] at h
  rw [hs, ht, run.1, run.2.1, ← hd, credited]; omega

/-! ### Controls on `depositMeasured` -/

/-- The invariant that pins what a callee could change to `σ`'s. -/
def pinned (σ : DepositState) : StateInv TokenVault :=
  ⟨fun g => g.storage = σ.storage ∧ g.net = σ.net ∧ g.selfBalance = σ.selfBalance, true⟩
/-- `noCallbackDuringCall` holds of it. -/
theorem pinned_quiet (σ : DepositState) : SafeCall.NoCallback (pinned σ) σ := by
  rintro st nt sb ⟨hs, hn, hb⟩; cases hs; cases hn; cases hb; rfl
/-- Where `booked += post - pre;` starts after reads of `w` and `w'`, the token call leaving `st`. -/
def booking (σ : DepositState) (st : Storage TokenVault) (w w' : Word) : State TokenVault Measured :=
  { σ with storage := st, env := (token st, token σ.storage, token σ.storage, w', w, σ.env) }
/-- `depositMeasured` may read `w`, then `w'`, the token call leaving `st`. -/
theorem measured_reaches {J : StateInv TokenVault} (σ : DepositState) (st : Storage TokenVault)
    (w w' : Word) (exit : J.at σ) (resume : J.at (σ.withStorage st))
    {Q : State TokenVault Measured → Prop}
    (h : Reaches J (booking σ st w w') bookMeasured Q) : Reaches J σ measuredBody Q :=
  .det rfl rfl <| .det rfl rfl <| .det rfl rfl <| reaches_balance w exit <| .det rfl rfl <|
    .tokenCall st exit resume <| .det rfl rfl <| reaches_balance w' resume h

/-- `measured_backed` is not vacuous: with `feeMove`'s fee and no callback the reads are `10` and
`11`, and `booked` ends at the balance `11`. -/
theorem measured_fee_run :
    Reaches (pinned (entering (.ok []))) (entering (.ok [])) measuredBody fun t =>
      (before t).val = feeMove.pre feeMove.dst ∧ (after t).val = feeMove.post feeMove.dst ∧
        readWord t.storage booked = feeMove.post feeMove.dst :=
  measured_reaches (J := pinned (entering (.ok []))) (entering (.ok []))
    (vault ⟨10, rfl⟩) ⟨10, rfl⟩ ⟨11, rfl⟩ ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
    (.rest rfl (by decide +kernel) fun _ h => h)
/-- `3` tokens from `0` to `1`, no fee: the balance of `1` goes from `10` to `13`. -/
def wholeMove : TokenMove :=
  ⟨fun _ => 10, fun a => if a = 0 then 7 else if a = 1 then 13 else 10, 0, 1, 3, 3⟩

/-- **`noCallbackDuringCall` is needed**, even for a token without a fee: a callback during the token
call may leave `booked` at `11`, as a nested deposit of `1` would. `wholeMove` is that deposit and
the outer one of `2` together; the outer call books all of `13 - 10`, so `booked` ends at `14`, the
balance at `13`. That a reachable run leaves `booked` at `11` is not shown. -/
theorem measured_needs_quiet : ∃ (J : StateInv TokenVault) (σ : DepositState) (m : TokenMove),
    J.at σ ∧ Backed σ m.pre ∧ m.Accounting ∧ m.FeeFree ∧
      ¬ AfterC J σ measuredBody (BackedIfRead m) := by
  refine ⟨⟨fun _ => True, true⟩, entering (.ok []), wholeMove, trivial, ?_, ?_, rfl, ?_⟩
  · unfold Backed; decide +kernel
  · exact ⟨by decide, rfl, rfl, fun a h0 h1 => by
      simp [wholeMove, show a ≠ 0 from h0, show a ≠ 1 from h1]⟩
  · refine Reaches.refutes (Q := fun t => t.tx.selfAddress.1.toNat = 1 ∧ (before t).val = 10 ∧
      (after t).val = 13 ∧ readWord t.storage booked = 14)
      (measured_reaches (J := ⟨fun _ => True, true⟩) (entering (.ok []))
        (vault ⟨11, rfl⟩) ⟨10, rfl⟩ ⟨13, rfl⟩ trivial trivial
        (.rest rfl (by decide +kernel) fun _ h => h)) ?_
    rintro t ⟨hs, hb, ha, hbooked⟩ backed
    have : readWord t.storage booked ≤ (wholeMove.post t.tx.selfAddress.1.toNat : Int) :=
      backed hb (by rw [ha, hs]; rfl)
    rw [hbooked, hs] at this; exact absurd this (by decide)

/-- info: 'Solidity.Examples.CallPatternClients.TokenDeposit.deposit_result' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms deposit_result
/-- info: 'Solidity.Examples.CallPatternClients.TokenDeposit.deposit_backed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms deposit_backed
/-- info: 'Solidity.Examples.CallPatternClients.TokenDeposit.deposit_backed_denied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms deposit_backed_denied
/-- info: 'Solidity.Examples.CallPatternClients.TokenDeposit.fee_breaks_backing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fee_breaks_backing
/-- info: 'Solidity.Examples.CallPatternClients.TokenDeposit.measured_backed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms measured_backed
/-- info: 'Solidity.Examples.CallPatternClients.TokenDeposit.measured_run_backed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms measured_run_backed
/-- info: 'Solidity.Examples.CallPatternClients.TokenDeposit.measured_needs_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms measured_needs_quiet
/-- info: 'Solidity.Examples.CallPatternClients.TokenDeposit.measured_fee_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms measured_fee_run
/-- info: 'Solidity.Examples.CallPatternClients.TokenDeposit.deposit_result_needs_standard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms deposit_result_needs_standard

end Solidity.Examples.CallPatternClients.TokenDeposit
