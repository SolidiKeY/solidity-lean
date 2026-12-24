import Solidity.Examples.Benchmark.Defi.FixedRateVault
import Solidity.Examples.TotalSpecs.Support
import Solidity.Examples.LabelledOld.Programs
import Solidity.Examples.SumInvariants.WrappedEther
import Solidity.Calculus.PaymentConditions
import Solidity.Calculus.LifetimeMachine

/-!
# FixedRateVault: total specifications, and a round trip that returns

`Benchmark/Defi/FixedRateVault.lean` proves its specifications and `roundTrip` at the box, which
a reverting run satisfies. Here, of the same contract, from any typed entry state:

* `deposit_total`, `withdraw_total`: each function returns with its effects where `requires`
  holds, and reverts elsewhere. `withdraw` requires its transfer as
  `⟨ msg.sender.transfer(assets); ⟩ true`: funded and accepted (`withdraw_returns_iff`).
* `withdraw_after_deposit`, `withdraw_after_entered`: after a returning `deposit`,
  `withdraw(msg.value)` meets its bounds.
* `roundTrip_returns_iff`, `roundTrip_restores`, `roundTrip_entered`: when
  `deposit(); withdraw(msg.value);` returns, and that it restores every holder's accounts.
* `withdraw_short`: the caller's shares alone do not make `withdraw` return.

**Reading.** `Prog.run`: a payment changes the funds and the ledger and calls nobody back;
a payee accepts unless the transaction's oracle refuses (`PaymentConditions.recipient_iff`).
The calculus has no diamond rule for a transfer that succeeds (`LeanTaclet.transferDiamond`
leaves `false`), and "post" of a contract forgets the funds. So `withdraw_total` is put together
at run level, from the total specification of its three debits, its box contract and
the meaning of a transfer; the round trip is at run level too.
-/

namespace Solidity.Examples.TotalSpecs.FixedRateVault

open Solidity.Examples.Benchmark.Defi.FixedRateVault (FixedRateVault)
open MappingSum SumInvariants.Operations
open SumInvariants.Accounting (checked)
open PaymentConditions (RecipientAccepts canPay_iff)
open scoped Scoped
local instance : InContract := ⟨FixedRateVault⟩

/-- A call of `deposit`, for its body. -/
def depositCall : Fml FixedRateVault [] := dl!{ [ deposit(); ] true }
/-- A call of `withdraw`, for its body and argument. -/
def withdrawCall : Fml FixedRateVault [] := dl!{ [ withdraw(assets); ] true }

/-- The body of `deposit`. -/
abbrev depositBody : Prog FixedRateVault [] [] := call_part% 2 depositCall
/-- The body of `withdraw`. -/
abbrev withdrawBody : Prog FixedRateVault [.val .uint] [.val .uint] := call_part% 2 withdrawCall
/-- The states `withdraw`'s body is entered in. -/
abbrev Entry := State FixedRateVault [.val .uint]
/-- The state `σ` with the argument `a` of `withdraw`. -/
abbrev entry (σ : State FixedRateVault []) (a : PrimTy.uint.Denote) : Entry :=
  σ.withEnv (Δ := [.val .uint]) (a, ())

/-! ## `deposit` -/

/-- The three sums stay within `uint`, written so that the bound cannot overflow. -/
abbrev depositReq : Fml FixedRateVault [] := cdlIn![]{
  shares[msg.sender] <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - msg.value ∧
    totalAssets <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - msg.value ∧
    totalSupply <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - msg.value }

/-- `ensures`: the three accounts gain `msg.value`. -/
abbrev depositEns : Fml FixedRateVault (Olds ++ []) := cdlIn![old, oldNet]{
  find(storage, shares[msg.sender]) = find(old, shares[msg.sender]) + msg.value ∧
  find(storage, totalAssets) = find(old, totalAssets) + msg.value ∧
  find(storage, totalSupply) = find(old, totalSupply) + msg.value }

/-- The frame: the shares of every other account. -/
abbrev depositFrame : Fml FixedRateVault (Olds ++ []) := cdlIn![old, oldNet]{
  (∀ uint k; (k != msg.sender → find(storage, shares[k]) = find(old, shares[k]))) }

/-- **`deposit` returns, with its effects, where the three sums fit, and reverts elsewhere.** -/
theorem deposit_total {Γ : Ctx} :
    TotalSpec (CallRet.none (Γ := Γ)) depositBody depositReq depositEns depositFrame := by
  refine TotalSpec.ofValid' (args := Args.nil (Γ := Γ)) ?_ ?_ <;> (sol_symex; sol_close)

/-! ## `withdraw` -/

/-- The three debits of `withdraw`, before its transfer. -/
def debits : Prog FixedRateVault [.val .uint] [.val .uint] :=
  (LabelledOld.programOf cdlIn![uint assets]{
    [ shares[msg.sender] -= assets; totalAssets -= assets; totalSupply -= assets; ] true }).2

/-- The three accounts cover the amount. -/
abbrev covers : Fml FixedRateVault [.val .uint] := cdlIn![uint se1]{
  se1 <= shares[msg.sender] ∧ se1 <= totalAssets ∧ se1 <= totalSupply }

/-- `requires`: the accounts cover the amount and the payment succeeds. -/
abbrev withdrawReq : Fml FixedRateVault [.val .uint] :=
  .and covers cdlIn![uint se1]{ ⟨ msg.sender.transfer(se1); ⟩ true }

/-- `ensures`: the three accounts lose the amount. -/
abbrev withdrawEns : Fml FixedRateVault (Olds ++ [.val .uint]) := cdlIn![uint se1, old, oldNet]{
  find(storage, shares[msg.sender]) = find(old, shares[msg.sender]) - se1 ∧
  find(storage, totalAssets) = find(old, totalAssets) - se1 ∧
  find(storage, totalSupply) = find(old, totalSupply) - se1 }

/-- The frame: the shares of every other account. -/
abbrev withdrawFrame : Fml FixedRateVault (Olds ++ [.val .uint]) := cdlIn![uint se1, old, oldNet]{
  (∀ uint k; (k != msg.sender → find(storage, shares[k]) = find(old, shares[k]))) }

/-- The debits return where the accounts cover the amount and revert elsewhere. -/
theorem debits_total {Γ : Ctx} : TotalSpec (Γ := Γ) (rs := []) .none debits covers
    cdlIn![uint se1, old, oldNet]{ true } cdlIn![uint se1, old, oldNet]{ true } := by
  refine (fun h => ⟨h.normal, h.revert⟩ : TotalSpec (Γ := [.val .uint]) (rs := []) .none .. → _) ?_
  refine TotalSpec.ofValid' (rs := []) (args := call_part% 0 withdrawCall) ?_ ?_ <;>
    (sol_symex; sol_close)

/-- What `withdraw` ensures if it returns. -/
theorem withdraw_box {Γ : Ctx} :
    FunContract (Γ := Γ) (rs := []) .none withdrawBody .tt (.and withdrawEns withdrawFrame) .box := by
  refine (id : FunContract (Γ := [.val .uint]) (rs := []) .none .. → _) ?_
  refine FunContract.ofValid' (rs := []) (args := call_part% 0 withdrawCall) ?_
  sol_symex; sol_close

/-- `withdraw` is its debits, then a payment to the caller or a revert. -/
theorem withdraw_split (σ : Entry) : Prog.runSt σ withdrawBody =
    (Prog.runSt σ debits).bind fun τ =>
      if τ.canPay τ.tx.msgSender τ.env.1 then .ok (τ.pay τ.tx.msgSender τ.env.1.1)
      else .error .revert := by
  have pays (τ : Entry) : Prog.runSt τ (.cons (.transfer (.simple (.env .msgSender rfl))
      (.simple (.local .here))) .nil) =
      if τ.canPay τ.tx.msgSender τ.env.1 then .ok (τ.pay τ.tx.msgSender τ.env.1.1)
      else .error .revert := by
    rw [Prog.runSt_single]; show Except.map _ (TRun.transfer _ _ τ) = _
    rw [PaymentWitness.transfer_run]
    change Except.map _ (if τ.canPay τ.tx.msgSender τ.env.1 then _ else _) = _
    split <;> rfl
  have assoc {α β γ : Type} (x : TRes α) (f : α → TRes β) (g : β → TRes γ) :
      (x.bind f).bind g = x.bind fun a => (f a).bind g := by cases x <;> rfl
  simp only [← pays]
  unfold debits; dsimp only [LabelledOld.programOf]
  simp only [Prog.runSt_cons, assoc]
  rfl

/-- `⟨ msg.sender.transfer(a); ⟩ true` says the payment is funded and accepted. -/
theorem transfers_iff (σ : Entry) : holds σ cdlIn![uint se1]{ ⟨ msg.sender.transfer(se1); ⟩ true } ↔
    σ.canPay σ.tx.msgSender σ.env.1 = true := by
  rw [holds_modal_iff, Prog.runSt_single]
  refine Iff.trans ?_ ((PaymentWitness.transferNoCallbackDiamond σ (.env .msgSender rfl)
    (.local .here) fun _ => True).trans (and_iff_left trivial))
  change Modality.diamond.afterRunTR _ (((TRun.transfer _ _ σ).map _).bind _) ↔ _
  rw [PaymentWitness.transfer_run]
  cases σ.canPay (Simple.evalT σ (.env .msgSender rfl)) (Simple.evalT σ (.local .here))
  · constructor <;> (intro h; exact nomatch h.1)
  · constructor <;> (intro _; exact ⟨trivial, nofun⟩)

/-- The three updates of `deposit`, and of `withdraw`, change the storage only. -/
theorem storage_only {Γ : Ctx} {op : BinOp} {k a : Simple FixedRateVault Γ .uint} {m n₁ n₂ : Name}
    {h h' hm h₁ h₂} {σ τ : State FixedRateVault Γ}
    (hr : Prog.runSt σ (.cons (.opAssign op h h' (.index .map (.loc (.root m hm)) k) (.simple a))
      (.cons (.opAssign op h h' (.root n₁ h₁) (.simple a))
        (.cons (.opAssign op h h' (.root n₂ h₂) (.simple a)) .nil))) = .ok τ) :
    ∃ s, τ = σ.withStorage s := by
  obtain ⟨o, ho, rfl⟩ := tmap_ok_inv hr
  refine Runs.runs (Q := fun τ => ∃ s, τ = σ.withStorage s) ?_ ho
  apply seq; apply mapOp; intro _ s₁ _ _
  apply seq; apply rootOp; intro _ s₂ _ _
  apply seq; apply rootOp; intro _ s₃ _ _
  exact done ⟨s₃, rfl⟩

/-- A call without a result, from no locals, runs its body. -/
theorem call_run {ps : Ctx} {f : Name} {args : Args FixedRateVault [] ps}
    {body : Prog FixedRateVault ps ps} {σ : State FixedRateVault []} {a : TEnv FixedRateVault σ.H ps}
    (ha : args.evalT σ = .ok a) : Stmt.runSt σ (.call (rs := []) f args .none body) =
      (Prog.runSt (σ.withEnv a) body).map (·.withEnv (Δ := []) ()) := by
  show Except.map _ (TRun.call _ _ _ _ σ) = Except.map _ (Except.map _ (Prog.run _ body))
  rw [TRun.call_eq, ha]
  show Except.map _ (Except.bind (Prog.run (σ.withEnv a) body) _) = _
  cases Prog.run (σ.withEnv a) body <;> rfl

/-- `deposit(); withdraw(msg.value);` -/
abbrev trip : Prog FixedRateVault [] [] := sol{ deposit(); withdraw(msg.value); }

/-- The round trip runs the two bodies, the second entered with `msg.value`. -/
theorem trip_run (σ : State FixedRateVault []) : Prog.runSt σ trip =
    (Prog.runSt σ depositBody).bind fun τ =>
      (Prog.runSt (entry τ τ.tx.msgValue) withdrawBody).map (·.withEnv (Δ := []) ()) := by
  rw [Prog.runSt_cons]
  refine (congrArg (Except.bind · _) (call_run (ps := []) (σ := σ) (a := ()) rfl)).trans ?_
  show Except.bind (Except.map _ (Prog.runSt σ depositBody)) _ = _
  cases Prog.runSt σ depositBody with
  | error => rfl
  | ok τ =>
    exact (Prog.runSt_single ..).trans
      (call_run (ps := [.val .uint]) (σ := τ) (a := (τ.tx.msgValue, ())) rfl)

section
variable {Γ ps : Ctx} {body : Prog FixedRateVault ps ps} {req : Fml FixedRateVault ps}
  {ens frame : Fml FixedRateVault (Olds ++ ps)} {σ τ : State FixedRateVault ps}

/-- A body with a total specification that can only revert returns where `requires` holds. -/
theorem returns (h : TotalSpec (Γ := Γ) (rs := []) .none body req ens frame)
    (hb : body.revOnly = true) (hq : holds σ req) : ∃ τ, Prog.runSt σ body = .ok τ := by
  have hn := h.normal σ hq
  cases hr : Prog.run σ body with
  | ok o => exact ⟨o.st, by unfold Prog.runSt; rw [hr]; rfl⟩
  | error e =>
    cases Prog.run_revertOnly body hb σ e hr
    unfold FunContract at hn
    rw [show Prog.run (CallRet.enterT (Γ := Γ) (rs := []) .none σ).st body = _ from hr] at hn
    exact nomatch hn.1

/-- Where `requires` fails no run returns. -/
theorem requires_of_ok (h : TotalSpec (Γ := Γ) (rs := []) .none body req ens frame)
    (hr : Prog.runSt σ body = .ok τ) : holds σ req := by
  refine Classical.byContradiction fun hq => ?_
  obtain ⟨e, he, -⟩ := h.revert σ hq
  change Prog.run σ body = _ at he
  unfold Prog.runSt at hr; rw [he] at hr; cases hr

/-- What `ensures` and the frame say of a state a run returned. -/
theorem ensures_of_ok (h : TotalSpec (Γ := Γ) (rs := []) .none body req ens frame)
    (hr : Prog.runSt σ body = .ok τ)
    (hd : ∀ υ : State FixedRateVault ps, State.drop (Γ := ps) body.ext υ = υ := by exact fun _ => rfl) :
    holds (τ.withOlds (ps := ps) [] σ.net σ.storage) (.and ens frame) := by
  obtain ⟨o, ho, rfl⟩ := tmap_ok_inv (show (Prog.run σ body).map (·.st) = _ from hr)
  have hb := h.boxTrue σ trivial
  unfold FunContract at hb
  rw [show Prog.run (CallRet.enterT (Γ := Γ) (rs := []) .none σ).st body = .ok o from ho] at hb
  exact hd o.st ▸ hb.1
end

/-! ## The storage read as numbers -/

/-- The shares of `k`. -/
abbrev sharesOf (s : Storage FixedRateVault) (k : Word) : Int :=
  readWord s ((MapSlot.mk "shares" rfl).cell k)
/-- `totalAssets`. -/
abbrev assetsOf (s : Storage FixedRateVault) : Int := readWord s (.ofRoot "totalAssets" rfl)
/-- `totalSupply`. -/
abbrev supplyOf (s : Storage FixedRateVault) : Int := readWord s (.ofRoot "totalSupply" rfl)

/-- The accounts of `t` are those of `s`, `d` added to the shares of `k`, the assets and the
supply; every other account keeps its shares. -/
structure Changed (k : Word) (d : Int) (s t : Storage FixedRateVault) : Prop where
  own : sharesOf t k = sharesOf s k + d
  assets : assetsOf t = assetsOf s + d
  supply : supplyOf t = supplyOf s + d
  others : ∀ j, j ≠ k → sharesOf t j = sharesOf s j

section
variable {C : Contract} {Γ : Ctx} {ρ : State C Γ} {s t : Storage C} {p : SRef C (.prim .uint)}
  {z : Word} {now was : Tm C Γ .st} {q : Tm C Γ (.path (.prim .uint))} {c : Tm C Γ (.val .uint)}

/-- A word read by a formula is the one `readWord` reads. -/
theorem read_cell (hs : now.eval ρ = some s) (hq : q.eval ρ = some p) (ht : p.path.total = true) :
    ∃ w : Word, (Tm.app2 .find now q).eval ρ = some w ∧
      Tm.denote ρ (.app2 .find now q) = some w ∧ readWord s p = w.val := by
  obtain ⟨w, e, h⟩ := Runs.eval_find hs hq
    (Option.isSome_iff_ne_none.2 (Storage.find_ne_none_total s p ht))
  exact ⟨w, e, Tm.denote_eval (s := .val .uint) ρ _ w e, h.symm⟩

/-- `c <= find(now, q)`. -/
theorem read_le (hn : now.eval ρ = some t) (hq : q.eval ρ = some p) (hc : c.eval ρ = some z)
    (ht : p.path.total = true) : holds ρ (.eq (.app2 (.binop (p := .uint) .le rfl) c
      (.app2 .find now q)) (.app0 (.lit true))) ↔ z.val ≤ readWord t p := by
  obtain ⟨x, hx, -, ex⟩ := read_cell hn hq ht
  have e : (Tm.app2 (.binop (p := .uint) .le rfl) c (.app2 .find now q)).eval ρ =
      some (decide (z.val ≤ x.val)) := by
    change (Op2.binop (C := C) (p := .uint) .le rfl).eval ρ.glob (c.eval ρ)
      (Tm.eval ρ (.app2 .find now q)) = _
    rw [hc, hx]; rfl
  rw [ex]; exact (holds_eq_of_eval (p := .bool) e rfl).trans decide_eq_true_iff

/-- `find(now, q) = find(was, q)`. -/
theorem read_same (h : holds ρ (.eq (.app2 .find now q) (.app2 .find was q)))
    (hn : now.eval ρ = some t) (hw : was.eval ρ = some s) (hq : q.eval ρ = some p)
    (ht : p.path.total = true) : readWord t p = readWord s p := by
  obtain ⟨x, hx, -, ex⟩ := read_cell hn hq ht
  obtain ⟨y, hy, -, ey⟩ := read_cell hw hq ht
  rw [ex, ey]; exact congrArg (·.1) ((holds_eq_of_eval hx hy).1 h)

/-- `find(now, q) = c` where `c` is the checked `find(was, q) + d`: it did not overflow. -/
theorem read_add {d : Int} {f : Word → Option Word} (h : holds ρ (.eq (.app2 .find now q) c))
    (hc : c.denote ρ = (Tm.denote ρ (.app2 .find was q)).bind f)
    (hn : now.eval ρ = some t) (hw : was.eval ρ = some s) (hq : q.eval ρ = some p)
    (ht : p.path.total = true) (hf : ∀ y, f y = PrimTy.uint.ofInt? (y.val + d)) :
    readWord t p = readWord s p + d := by
  obtain ⟨x, -, dx, ex⟩ := read_cell hn hq ht
  obtain ⟨y, -, dy, ey⟩ := read_cell hw hq ht
  rw [holds_eq, dx, hc, dy, Option.bind_some, hf] at h
  rw [ex, ey]; exact checked h.symm
end

section
attribute [local semireducible] Path.append Path.index

/-- A postcondition `h` of the three accounts and the frame, read as `Changed`. -/
local macro "read_accounts " h:ident : tactic => `(tactic| (
  obtain ⟨⟨h₁, h₂, h₃⟩, hf⟩ := $h
  exact ⟨read_add (was := .pvS (.there .here)) h₁ rfl rfl rfl rfl rfl fun _ => rfl,
    read_add (was := .pvS (.there .here)) h₂ rfl rfl rfl rfl rfl fun _ => rfl,
    read_add (was := .pvS (.there .here)) h₃ rfl rfl rfl rfl rfl fun _ => rfl,
    fun j hj => read_same (hf j fun e => hj (Option.some.inj e)) rfl rfl rfl rfl⟩))

/-- `deposit`'s postcondition, read as numbers. -/
theorem deposit_reads {n : Ledger} {s : Storage FixedRateVault} {τ : State FixedRateVault []}
    (h : holds (τ.withOlds (ps := []) [] n s) (.and depositEns depositFrame)) :
    Changed τ.tx.msgSender τ.tx.msgValue.val s τ.storage := by
  read_accounts h

/-- `withdraw`'s postcondition, read as numbers. -/
theorem withdraw_reads {n : Ledger} {s : Storage FixedRateVault} {τ : Entry}
    (h : holds (τ.withOlds (ps := [.val .uint]) [] n s) (.and withdrawEns withdrawFrame)) :
    Changed τ.tx.msgSender (-τ.env.1.val) s τ.storage := by
  read_accounts h

/-- The three bounds of `withdraw`, read as numbers. -/
theorem covers_iff (σ : Entry) : holds σ covers ↔ σ.env.1.val ≤ sharesOf σ.storage σ.tx.msgSender ∧
    σ.env.1.val ≤ assetsOf σ.storage ∧ σ.env.1.val ≤ supplyOf σ.storage :=
  and_congr (read_le rfl rfl rfl rfl) (and_congr (read_le rfl rfl rfl rfl) (read_le rfl rfl rfl rfl))

end

/-- Where `requires` holds `withdraw` returns; beyond the storage it changes what the payment
to the caller changes, the funds and the ledger (`State.pay`). -/
theorem withdraw_runs {σ : Entry} (h : holds σ withdrawReq) :
    ∃ s, Prog.runSt σ withdrawBody = .ok ((σ.withStorage s).pay σ.tx.msgSender σ.env.1.val) := by
  obtain ⟨τ, hτ⟩ := returns (debits_total (Γ := [])) rfl h.1
  obtain ⟨s, rfl⟩ := storage_only hτ
  have hp : (σ.withStorage s).canPay σ.tx.msgSender σ.env.1 = true := (transfers_iff σ).1 h.2
  exact ⟨s, by rw [withdraw_split, hτ]; exact if_pos hp⟩

/-- **`withdraw` returns, with its effects, where the accounts cover the amount and the payment
succeeds, and reverts elsewhere.** -/
theorem withdraw_total {Γ : Ctx} : TotalSpec (Γ := Γ) (rs := []) .none withdrawBody
    withdrawReq withdrawEns withdrawFrame where
  normal σ h := by
    obtain ⟨s, hs⟩ := withdraw_runs h
    obtain ⟨o, ho, -⟩ := tmap_ok_inv (show (Prog.run σ withdrawBody).map (·.st) = _ from hs)
    have hb := withdraw_box (Γ := Γ) σ trivial
    rw [show Prog.run (CallRet.enterT (Γ := Γ) (rs := []) .none σ).st withdrawBody = .ok o from ho] at hb ⊢
    exact hb
  revert σ h := by
    suffices hs : Prog.runSt σ withdrawBody = .error .revert by
      refine ⟨.revert, ?_, .inl rfl⟩
      change Prog.run σ withdrawBody = _
      unfold Prog.runSt at hs; revert hs
      cases Prog.run σ withdrawBody <;> (intro hs; cases hs; try rfl)
    rw [withdraw_split]
    by_cases hc : holds σ covers
    · obtain ⟨τ, hτ⟩ := returns (debits_total (Γ := [])) rfl hc
      obtain ⟨s, rfl⟩ := storage_only hτ
      rw [hτ]
      exact if_neg fun hp : (σ.withStorage s).canPay σ.tx.msgSender σ.env.1 = true =>
        h ⟨hc, (transfers_iff σ).2 hp⟩
    · obtain ⟨e, he, -⟩ := (debits_total (Γ := [])).revert σ hc
      cases Prog.run_revertOnly debits rfl σ e he
      unfold Prog.runSt
      rw [show Prog.run σ debits = _ from he]; rfl

/-- **`withdraw` returns exactly when** the shares, the assets and the supply cover the amount,
the contract has the funds and the caller accepts the payment. -/
theorem withdraw_returns_iff (σ : Entry) : (∃ τ, Prog.runSt σ withdrawBody = .ok τ) ↔
    (σ.env.1.val ≤ sharesOf σ.storage σ.tx.msgSender ∧ σ.env.1.val ≤ assetsOf σ.storage ∧
      σ.env.1.val ≤ supplyOf σ.storage) ∧
    σ.env.1.val ≤ σ.selfBalance.val ∧ RecipientAccepts σ σ.tx.msgSender σ.env.1 :=
  Iff.trans ⟨fun ⟨_, h⟩ => requires_of_ok (withdraw_total (Γ := [])) h,
      fun h => (withdraw_runs h).elim fun _ h => ⟨_, h⟩⟩
    (and_congr (covers_iff σ) ((transfers_iff σ).trans (canPay_iff ..)))

/-- What a returning `withdraw` did to the accounts. -/
theorem withdraw_leaves {σ τ : Entry} (h : Prog.runSt σ withdrawBody = .ok τ) :
    Changed σ.tx.msgSender (-σ.env.1.val) σ.storage τ.storage := by
  obtain ⟨s, hs⟩ := withdraw_runs (requires_of_ok (withdraw_total (Γ := [])) h)
  cases hs.symm.trans h
  exact withdraw_reads (ensures_of_ok (withdraw_total (Γ := [])) h)

/-! ## The round trip -/

/-- What a returning `deposit` leaves: only the storage is new, the accounts credited. -/
theorem deposit_leaves {σ τ : State FixedRateVault []} (h : Prog.runSt σ depositBody = .ok τ) :
    ∃ s, τ = σ.withStorage s ∧ Changed σ.tx.msgSender σ.tx.msgValue.val σ.storage s := by
  obtain ⟨s, rfl⟩ := storage_only h
  exact ⟨s, rfl, deposit_reads (ensures_of_ok (deposit_total (Γ := [])) h)⟩

/-- **After a successful `deposit`, `withdraw(msg.value)` meets the three bounds**, so it succeeds
exactly when the contract's funds, the entry credit among them (`withdraw_after_entered`), cover
the value and the caller accepts it. -/
theorem withdraw_after_deposit {σ τ : State FixedRateVault []}
    (h : Prog.runSt σ depositBody = .ok τ) :
    holds (entry τ τ.tx.msgValue) covers ∧
    (holds (entry τ τ.tx.msgValue) withdrawReq ↔ σ.tx.msgValue.val ≤ σ.selfBalance.val ∧
      RecipientAccepts σ σ.tx.msgSender σ.tx.msgValue) := by
  obtain ⟨s, rfl, hc⟩ := deposit_leaves h
  have cov : holds (entry (σ.withStorage s) σ.tx.msgValue) covers := by
    have h₁ : 0 ≤ sharesOf σ.storage σ.tx.msgSender := (bounds ..).1
    have h₂ : 0 ≤ assetsOf σ.storage := (bounds ..).1
    have h₃ : 0 ≤ supplyOf σ.storage := (bounds ..).1
    have := hc.own; have := hc.assets; have := hc.supply
    refine (covers_iff _).2 ⟨?_, ?_, ?_⟩
    · show σ.tx.msgValue.val ≤ sharesOf s σ.tx.msgSender; omega
    · show σ.tx.msgValue.val ≤ assetsOf s; omega
    · show σ.tx.msgValue.val ≤ supplyOf s; omega
  exact ⟨cov, (and_iff_right cov).trans ((transfers_iff _).trans (canPay_iff ..))⟩

/-- The same with the credit explicit: entered as a transaction, `deposit` leaves the world's
balance plus `msg.value`, which is what the withdrawal draws on. -/
theorem withdraw_after_entered {w : Lifetime.World FixedRateVault} {tx : TTx}
    {σ τ : State FixedRateVault []} (h : w.enter tx = .ok σ) (hd : Prog.runSt σ depositBody = .ok τ) :
    τ.selfBalance.val = w.balance.val + tx.msgValue.val ∧
    (holds (entry τ τ.tx.msgValue) withdrawReq ↔
      tx.msgValue.val ≤ w.balance.val + tx.msgValue.val ∧
        RecipientAccepts σ tx.msgSender tx.msgValue) := by
  have hw := (withdraw_after_deposit hd).2
  obtain ⟨b, hb, rfl⟩ := Lifetime.World.enter_ok h
  obtain ⟨s, rfl, -⟩ := deposit_leaves hd
  exact ⟨hb, hb ▸ hw⟩

/-- **The round trip returns exactly when** the three sums fit, the contract's funds cover the
value and the caller accepts it. -/
theorem roundTrip_returns_iff (σ : State FixedRateVault []) :
    (∃ τ, Prog.runSt σ trip = .ok τ) ↔ holds σ depositReq ∧
      σ.tx.msgValue.val ≤ σ.selfBalance.val ∧ RecipientAccepts σ σ.tx.msgSender σ.tx.msgValue := by
  rw [trip_run]
  constructor
  · rintro ⟨υ, h⟩
    cases hd : Prog.runSt σ depositBody with
    | error => rw [hd] at h; cases h
    | ok τ =>
      rw [hd] at h
      obtain ⟨υ', hw, -⟩ := tmap_ok_inv h
      exact ⟨requires_of_ok (deposit_total (Γ := [])) hd,
        (withdraw_after_deposit hd).2.1 (requires_of_ok (withdraw_total (Γ := [])) hw)⟩
  · rintro ⟨hb, hf⟩
    obtain ⟨τ, hd⟩ := returns (deposit_total (Γ := [])) rfl hb
    obtain ⟨s, hw⟩ := withdraw_runs ((withdraw_after_deposit hd).2.2 hf)
    exact ⟨_, by rw [hd]; exact congrArg (Except.map _) hw⟩

/-- **…and then it restores the accounts**: every holder's shares, the caller's among them, the
total assets and the total supply. -/
theorem roundTrip_restores {σ υ : State FixedRateVault []} (h : Prog.runSt σ trip = .ok υ) :
    (∀ holder, sharesOf υ.storage holder = sharesOf σ.storage holder) ∧
      assetsOf υ.storage = assetsOf σ.storage ∧ supplyOf υ.storage = supplyOf σ.storage := by
  rw [trip_run] at h
  cases hd : Prog.runSt σ depositBody with
  | error => rw [hd] at h; cases h
  | ok τ =>
    rw [hd] at h
    obtain ⟨υ', hw, rfl⟩ := tmap_ok_inv h
    obtain ⟨s, rfl, hc⟩ := deposit_leaves hd
    have hg := withdraw_leaves hw
    change Changed σ.tx.msgSender (-σ.tx.msgValue.val) s υ'.storage at hg
    refine ⟨fun j => ?_, ?_, ?_⟩
    · by_cases hj : j = σ.tx.msgSender
      · subst hj; have := hc.own; have := hg.own; show sharesOf υ'.storage _ = _; omega
      · exact (hg.others j hj).trans (hc.others j hj)
    · have := hc.assets; have := hg.assets; show assetsOf υ'.storage = _; omega
    · have := hc.supply; have := hg.supply; show supplyOf υ'.storage = _; omega

/-- **Entered as a transaction**, the value is credited before the body runs
(`balance + msg.value`), so the funds always cover it: the round trip returns exactly when
the sums fit and the caller accepts the payment. -/
theorem roundTrip_entered {w : Lifetime.World FixedRateVault} {tx : TTx}
    {σ : State FixedRateVault []} (h : w.enter tx = .ok σ) :
    σ.selfBalance.val = w.balance.val + tx.msgValue.val ∧
    ((∃ τ, Prog.runSt σ trip = .ok τ) ↔
      holds σ depositReq ∧ RecipientAccepts σ tx.msgSender tx.msgValue) := by
  obtain ⟨b, hb, rfl⟩ := Lifetime.World.enter_ok h
  have := PrimTy.uint_nonneg w.balance
  refine ⟨hb, (roundTrip_returns_iff _).trans (and_congr_right fun _ => and_iff_right ?_)⟩
  show tx.msgValue.val ≤ b.val; omega

/-- `totalAssets` is `0`, `totalSupply` is `1` and `7` holds one share, which it withdraws from
a contract that has the funds. -/
def short : Entry :=
  { storage := .cons (.prim ⟨0, rfl⟩) (.cons (.prim ⟨1, rfl⟩)
      (.cons (.map (.cons ⟨7, rfl⟩ (.prim ⟨1, rfl⟩) .nil) (.prim ⟨0, rfl⟩)) .nil))
    H := [], heap := Heap.empty, env := (⟨1, rfl⟩, ()), selfBalance := ⟨1, rfl⟩,
    tx := { msgSender := ⟨7, rfl⟩, selfAddress := ⟨9, rfl⟩ } }

/-- **The caller's shares do not suffice**: they cover the amount, the supply does and the
payment would succeed, but the recorded total assets are smaller, and `withdraw` reverts
(`SumInvariants.Vault.withdraw_needs_solvent` reads the same case off the invariant). -/
theorem withdraw_short :
    short.env.1.val ≤ sharesOf short.storage short.tx.msgSender ∧
    short.env.1.val ≤ supplyOf short.storage ∧
    short.canPay short.tx.msgSender short.env.1 = true ∧
    assetsOf short.storage < short.env.1.val ∧
    ∃ e, Prog.run short withdrawBody = .error e ∧ (e = .revert ∨ ∃ d, e = .revertWith d) := by
  have ha : assetsOf short.storage < short.env.1.val := by decide +kernel
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, ha,
    (withdraw_total (Γ := [])).revert short fun h => by
      have := ((covers_iff short).1 h.1).2.1; omega⟩

-- The results rest on the standard axioms only.
open Lean Elab Command in run_elab do
  for decl in [``deposit_total, ``withdraw_total, ``withdraw_returns_iff, ``withdraw_runs,
      ``withdraw_after_deposit, ``withdraw_after_entered, ``roundTrip_returns_iff, ``roundTrip_restores,
      ``roundTrip_entered, ``withdraw_short] do
    let deps ← collectAxioms decl
    unless deps.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "unexpected logical dependencies of {decl}: {deps}"

end Solidity.Examples.TotalSpecs.FixedRateVault
