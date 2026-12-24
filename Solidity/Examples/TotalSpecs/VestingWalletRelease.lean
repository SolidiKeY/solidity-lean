import Solidity.Examples.TotalSpecs.VestingSchedule

/-!
# The vesting wallet's payment

`release` of `Examples/Benchmark/TokenExtensions/VestingWallet.lean`, on the runs of its schedule in
`VestingSchedule.lean`, which has that function's total specification.

* `release_ok`, `release_reverts`: `release` returns exactly where `Releases` holds, with the effects of
  `release_effects`.  They are about the run, not a `TotalSpec`: whether the payment succeeds is the
  callee's outcome, which no `requires` blind to it can state (`release_not_total`), and a contract
  snapshots the storage and the ledger (`Olds`), not the balance the payment lowers.
* `release_valid`: the port's obligation is valid (`⊨ᶠ`, not `⊢`).
* `early_reverts`: before the start `release` reverts where something was released.

In the typed run a payment moves the balance and the ledger and runs no code of the callee
(`State.pay`), so no premise about a callback is needed; the callback runs of `Semantics/Callback.lean`
are not covered.  `sol_prove` leaves two leaves of `release_obligation` open: past the start the schedule
is a ternary over the inlined returns, and the clauses read past the payment.
-/

namespace Solidity.Examples.TotalSpecs.VestingWalletRelease

open Solidity.Examples.Benchmark.TokenExtensions.VestingWallet
open VestingSchedule
open scoped Scoped

local instance : InContract := ⟨VestingWallet⟩

variable {C : Contract} {Γ rs Γ' ps Γf : Ctx}

/-- **`a * (t - s) / d <= a`** over `Nat`, for `t` between `s` and `s + d` and `d` positive; `schedule_le`
is the bound over `Int`, in every phase. -/
theorem vested_le_nat {a s d t : Nat} (_hs : s ≤ t) (ht : t ≤ s + d) (_hd : 0 < d) :
    a * (t - s) / d ≤ a :=
  Nat.div_le_of_le_mul (Nat.mul_comm d a ▸ Nat.mul_le_mul_left a (by omega))

/-! ## Runs -/

theorem find_prim (st : Storage VestingWallet) (n : Name) (h : VestingWallet.rootType n = some (.prim .uint)) :
    st.find (SRef.ofRoot n h) = some (.prim (word st n h)) := by
  cases hv : st.find (SRef.ofRoot n h) with
  | none => exact absurd hv (Storage.find_ne_none_total st _ rfl)
  | some v => rw [word, hv]; cases v; rfl

/-- A clause's checked comparison `n <= t`, where it is true. -/
theorem checked_le {n t : Int} (h : ((if 0 ≤ n ∧
    n < 115792089237316195423570985008687907853269984665640564039457584007913129639936 then
      some (CloseS.uintOf n) else none).bind fun b => some (decide (b.1 ≤ t))) = some true) : n ≤ t := by
  split at h
  · rename_i hn; rw [Option.bind_some, CloseS.uintOf_val hn] at h; exact of_decide_eq_true (Option.some.inj h)
  · cases h

theorem step_ok {s : Stmt C Γ Γ'} {P : Prog C Γ' Γf} {σ : State C Γ} {τ : State C Γ'}
    (h : Stmt.runSt σ s = .ok τ) : Prog.runSt σ (.cons s P) = Prog.runSt τ P := by
  rw [Prog.runSt_cons, h]; rfl

theorem step_error {s : Stmt C Γ Γ'} {P : Prog C Γ' Γf} {σ : State C Γ} {e : THalt}
    (h : Stmt.runSt σ s = .error e) : Prog.runSt σ (.cons s P) = .error e := by
  rw [Prog.runSt_cons, h]; rfl

/-- `uint x = l op r;` on evaluated operands whose checked result is `o`. -/
theorem decl_run {op : BinOp} {h : op.accepts .uint = true} {hr : op.ret .uint = .uint} {x : Var}
    {l r : Val C Γ .uint} {σ : State C Γ} {a b : UInt} {o : Option UInt} (hl : l.evalT σ = .ok a)
    (hb : r.evalT σ = .ok b) (hs : op.shortCircuits = false)
    (ho : cast (congrArg (fun p => Option p.Denote) hr) (op.evalT h a b) = o) :
    Stmt.runSt σ (.declLocal .uint x (some (.binop op h hr l r))) =
      (TRes.ofOpt o).map fun v => σ.push (t := .val .uint) v := by
  rw [Stmt.runSt_declLocal, ← ho]; simp only [Val.evalT, BinOp.shortT_none hs, hl, hb]
  clear ho; cases op <;> first | rfl | cases hr <;> rfl

theorem opt_map {α β : Type} {o o' : Option α} {f : α → β} (h : o = o') :
    (TRes.ofOpt o).map f = (TRes.ofOpt o').map f := congrArg (fun r => (TRes.ofOpt r).map f) h

/-- A call from its body's run, which leaves the storage `st`, the ledger `nt` and the balance `sb`. -/
theorem call_run_havoc {f : Name} {args : Args C Γ ps} {ret : CallRet Γ rs Γ'} {body : Prog C (rs ++ ps) Γf}
    {σ : State C Γ} {a : TEnv C σ.H ps} {α : Type} {res : TRes α} {st : Storage C} {nt : Ledger} {sb : UInt}
    {env : α → TEnv C σ.H Γf} (ha : args.evalT σ = .ok a) (h : Prog.runSt (ret.enterT (σ.withEnv a)).st body =
      res.map fun x => (σ.havoc st nt sb).withEnv (env x)) :
    Stmt.runSt σ (.call f args ret body) = res.map fun x => (σ.havoc st nt sb).withEnv
      (ret.leaveT σ.env (TEnv.take rs (TEnv.drop body.ext (env x)))) := by
  show (TRun.call args ret body.ext body.runR σ).map _ = _
  rw [TRun.call_eq, ha, ok_bind]
  unfold TRun.callFrom; unfold Prog.runSt Prog.run at h; revert h
  rcases body.runR (ret.enterT (σ.withEnv a)).st with _ | ⟨τ, e⟩ <;> cases res <;> intro h
  · cases h; rfl
  iterate 2 exact nomatch h
  · cases (Except.ok.inj h : τ = _)
    exact congrArg Except.ok (by simp only [State.withEnv, State.havoc, TEnv.wk_self])

/-- `scheduleBody` up to the fresh names `x` and `y` an inlining picks. -/
abbrev inlined (x y : Var) : Prog VestingWallet Frame Frame :=
  .cons (.ite (.binop (p := .uint) .lt rfl rfl (var (.there .here)) startV)
    (.cons (.assignLocal .here (.simple (.lit 0 rfl))) .nil)
    (.cons (.declLocal .uint x none)
      (.cons (.call "end_" .nil (.val .uint y (some .here)) endBody)
        (.cons (.ite (.binop (p := .uint) .ge rfl rfl (var (.there (.there .here))) (var .here))
          (.cons (.assignLocal (.there .here) (var (.there (.there (.there .here))))) .nil)
          (.cons (.assignLocal (.there .here) proRata) .nil)) .nil)))) .nil

/-- `schedule_run`: a run does not depend on the names. -/
theorem inlined_run (x y : Var) (σ : State VestingWallet Γ) (a t r : UInt) :
    Prog.runSt (σ.withEnv (Δ := Frame) (r, t, a, ())) (inlined x y) =
      (value (startOf σ.storage) (durationOf σ.storage) a t).map
        fun v => σ.withEnv (Δ := Frame) (v, t, a, ()) :=
  schedule_run σ a t r

/-! ## `release` -/

def releaseCall : Fml VestingWallet [] := dl!{ [ release(); ] true }
/-- `release();`, in any context. -/
abbrev releaseStmt : Stmt VestingWallet Γ Γ := .call "release" .nil .none (call_part% 2 releaseCall)

/-- The amount vested now: the schedule at the balance plus what was released. -/
abbrev vestedNow (σ : State VestingWallet Γ) : Int := schedule (startOf σ.storage).1
  (durationOf σ.storage).1 (σ.selfBalance.1 + (word σ.storage "_released" rfl).1) σ.tx.timestamp.1
/-- What `release` pays. -/
abbrev amountNow (σ : State VestingWallet Γ) : Int := vestedNow σ - (word σ.storage "_released" rfl).1
/-- The payment of `n` to the owner succeeds: funded, and accepted in the callee's outcome (`TTx.ext`). -/
abbrev PaymentSucceeds (σ : State VestingWallet Γ) (n : UInt) : Prop := σ.canPay (word σ.storage "_owner" rfl) n = true

/-- Where `release` returns. -/
structure Releases (σ : State VestingWallet Γ) : Prop where
  total : σ.selfBalance.1 + (word σ.storage "_released" rfl).1 ≤ maxUint
  schedule : Returns (startOf σ.storage).1 (durationOf σ.storage).1
    (σ.selfBalance.1 + (word σ.storage "_released" rfl).1) σ.tx.timestamp.1
  covered : (word σ.storage "_released" rfl).1 ≤ vestedNow σ
  paid : PaymentSucceeds σ (CloseS.uintOf (amountNow σ))

/-- What `pv = a.send(v)` leaves: the payment and `true`, or only `false`. -/
theorem sendT_st (σ : State C Γ) (i : Idx Γ (.val .bool)) (addr amt : UInt) : (sendT σ i addr amt).st =
    if σ.canPay addr amt = true then (σ.pay addr amt.1).setLocal i true else σ.setLocal i false := by
  unfold sendT; cases σ.canPay addr amt <;> rfl

/-- A write of `_released` and what it keeps. -/
theorem word_save {st st' : Storage VestingWallet} {v : UInt}
    (h : st.save (SRef.ofRoot (T := .prim .uint) "_released" rfl) (.prim (p := .uint) v) = some st') :
    word st' "_released" rfl = v ∧ word st' "_owner" rfl = word st "_owner" rfl ∧
      word st' "_start" rfl = word st "_start" rfl ∧ word st' "_duration" rfl = word st "_duration" rfl := by
  unfold word
  refine ⟨by rw [Storage.find_save_same h]; rfl, ?_, ?_, ?_⟩ <;>
    rw [Storage.find_save_frame (by decide +kernel) h]

/-- The body of `release`: `_released` becomes the vested amount and the difference is paid to the
owner, or it reverts. -/
theorem body_run (σ : State VestingWallet Γ) :
    (Releases σ → ∃ (amount v : UInt) (st : Storage VestingWallet) (env : _), amount.1 = amountNow σ ∧
      v.1 = vestedNow σ ∧
      σ.storage.save (SRef.ofRoot (T := .prim .uint) "_released" rfl) (.prim (p := .uint) v) = some st ∧
      Prog.runSt (σ.withEnv (Δ := []) ()) (call_part% 2 releaseCall) =
        .ok (((σ.withStorage st).pay (word σ.storage "_owner" rfl) amount.1).withEnv env)) ∧
    (¬ Releases σ → Prog.runSt (σ.withEnv (Δ := []) ()) (call_part% 2 releaseCall) = .error .revert) := by
  have hb := uint_le σ.selfBalance; have hr := uint_le (word σ.storage "_released" rfl)
  have hf : Stmt.runSt (σ.withEnv (Δ := []) ()) (.declLocal .uint (.fresh "se" 1) (some (.binop (p := .uint) .add
      rfl rfl (.simple (.env .selfBalance rfl)) (.read (.root "_released" rfl))))) = _ :=
    decl_run (a := σ.selfBalance) rfl (read_eval _ _ _) rfl rfl
  by_cases hT : σ.selfBalance.1 + (word σ.storage "_released" rfl).1 ≤ maxUint
  case neg => exact ⟨fun h => absurd h.total hT, fun _ => step_error (hf.trans (opt_map
    (ofInt_none (Int.not_le.1 hT))))⟩
  obtain ⟨ht', ht⟩ := ofInt_some (Int.add_nonneg hb.1 hr.1) hT
  generalize CloseS.uintOf _ = total at ht ht'
  let ρ (v : UInt) := σ.withEnv (Δ := [.val .uint, .val .uint]) (v, total, ())
  rw [step_ok (τ := σ.withEnv (Δ := [.val .uint]) (total, ())) (hf.trans (opt_map ht')),
    step_ok (τ := ρ (PrimTy.dflt .uint)) rfl]
  have hc := call_run (f := "_vestingSchedule") (σ := ρ (PrimTy.dflt .uint)) (args := .snoc (.snoc .nil .uint
      (.fresh "se" 5) (var (.there .here))) .uint (.fresh "se" 6) (.simple (.env .timestamp rfl)))
    (ret := .val .uint (.fresh "se" 7) (some .here)) rfl
    (inlined_run (.fresh "se" 8) (.fresh "se" 9) _ total σ.tx.timestamp (PrimTy.dflt .uint))
  by_cases hS : Returns (startOf σ.storage).1 (durationOf σ.storage).1 total.1 σ.tx.timestamp.1
  case neg => exact ⟨fun h => absurd (ht ▸ h.schedule) hS,
    fun _ => step_error (hc.trans (congrArg (Except.map _) (value_error hS)))⟩
  obtain ⟨v, hv, hv'⟩ := value_ok hS
  rw [step_ok (τ := ρ v) (hc.trans (congrArg (Except.map _) hv'))]
  clear hc hv'
  rw [ht] at hv hS
  change v.1 = vestedNow σ at hv
  have hv1 := uint_le v
  have hle : v.1 ≤ σ.selfBalance.1 + (word σ.storage "_released" rfl).1 := hv ▸
    schedule_le (Int.add_nonneg hb.1 hr.1)
  by_cases hC : (word σ.storage "_released" rfl).1 ≤ v.1
  case neg =>
    have hn : PrimTy.uint.ofInt? (v.1 - (word σ.storage "_released" rfl).1) = none := by
      rw [CloseS.ofInt?_uint, if_neg fun h => hC (by have := h.1; omega)]
    exact ⟨fun h => absurd (hv ▸ h.covered) hC, fun _ => step_error ((decl_run (op := .sub) (σ := ρ v) (a := v)
      rfl (read_eval _ _ _) rfl rfl).trans (opt_map hn))⟩
  obtain ⟨ha', ha⟩ := ofInt_some (n := v.1 - (word σ.storage "_released" rfl).1) (by omega) (by omega)
  generalize CloseS.uintOf _ = amount at ha ha'
  obtain ⟨st, hst⟩ := Option.ne_none_iff_exists'.1 (Storage.save_ne_none_total σ.storage
    (SRef.ofRoot (T := .prim .uint) "_released" rfl) rfl (.prim (p := .uint) v))
  have hadd : compoundT .add .uint (word σ.storage "_released" rfl).1 amount.1 = some v :=
    Decide.uint_ofInt?_of_val (by omega)
  let τ (b : Bool) := (σ.withStorage st).withEnv
    (Δ := [.val .bool, .val .uint, .val .uint, .val .uint]) (b, amount, v, total, ())
  rw [step_ok (τ := (ρ v).push (t := .val .uint) amount)
      ((decl_run (op := .sub) (σ := ρ v) (a := v) rfl (read_eval _ _ _) rfl rfl).trans (opt_map ha')),
    step_ok (τ := (τ false).drop (.push .refl)) (by
      show (opStoreT (p := .uint) ((ρ v).push (t := .val .uint) amount) .add (SRef.ofRoot "_released" rfl)
        amount).map _ = _
      unfold opStoreT
      show ((TRes.ofOpt (σ.storage.find _) >>= _ : TRes _)).map _ = _
      rw [find_prim]
      show ((TRes.ofOpt (compoundT .add .uint (word σ.storage "_released" rfl).1 amount.1) >>= _ : TRes _)).map _ = _
      rw [hadd]
      simp only [TRes.ofOpt, ok_bind, ρ, State.push, State.withEnv, hst]; rfl),
    Prog.runSt_require_true (by
      refine (binop_eval _ _ _ rfl).trans ?_
      exact congrArg Except.ok (decide_eq_true (show amount.1 ≤ σ.selfBalance.1 by omega))),
    step_ok (τ := τ false) rfl]
  have hN : amount.1 = amountNow σ := ha.trans (congrArg (· - _) hv)
  have hA : CloseS.uintOf (amountNow σ) = amount :=
    Subtype.ext (hN ▸ CloseS.uintOf_val (CloseS.uintRange amount))
  have send := sendT_st (τ false) .here (word σ.storage "_owner" rfl) amount
  have sent : Stmt.runSt (τ false) (.send .here (.read (.root "_owner" rfl)) (var (.there .here)) true) =
      .ok (sendT (τ false) .here (word σ.storage "_owner" rfl) amount).st := by
    show ((Val.read (.root "_owner" rfl)).evalT _ >>= _ : TRes _).map _ = _
    rw [read_eval, show word (τ false).storage "_owner" _ = _ from (word_save hst).2.1]; rfl
  cases hP : σ.canPay (word σ.storage "_owner" rfl) amount with
  | false =>
    refine ⟨fun h => absurd (hA ▸ h.paid) (by rw [PaymentSucceeds, hP]; nofun), fun _ => ?_⟩
    rw [step_ok (sent.trans (congrArg Except.ok (send.trans (if_neg (Bool.eq_false_iff.1 hP))))),
      Prog.runSt_require_false rfl]
  | true =>
    refine ⟨fun _ => ⟨amount, v, st, (true, amount, v, total, ()), hN, hv, hst, ?_⟩,
      fun h => absurd ⟨hT, hS, hv ▸ hC, hA ▸ hP⟩ h⟩
    rw [step_ok (sent.trans (congrArg Except.ok (send.trans (if_pos hP)))), Prog.runSt_require_true rfl]
    rfl

/-- **`release` returns where `Releases` holds**, `_released` written and the owner paid. -/
theorem release_ok {σ : State VestingWallet Γ} (h : Releases σ) :
    ∃ (amount v : UInt) (st : Storage VestingWallet), amount.1 = amountNow σ ∧ v.1 = vestedNow σ ∧
      σ.storage.save (SRef.ofRoot (T := .prim .uint) "_released" rfl) (.prim (p := .uint) v) = some st ∧
      Stmt.runSt σ releaseStmt = .ok ((σ.withStorage st).pay (word σ.storage "_owner" rfl) amount.1) := by
  obtain ⟨amount, v, st, env, ha, hv, hst, hr⟩ := (body_run σ).1 h
  let ρ := (σ.withStorage st).pay (word σ.storage "_owner" rfl) amount.1
  exact ⟨amount, v, st, ha, hv, hst, call_run_havoc (σ := σ) (res := .ok ()) (st := ρ.storage) (nt := ρ.net)
    (sb := ρ.selfBalance) (env := fun _ => env) rfl hr⟩

/-- **Elsewhere `release` reverts.** -/
theorem release_reverts {σ : State VestingWallet Γ} (h : ¬ Releases σ) :
    Stmt.runSt σ releaseStmt = .error .revert :=
  call_run_havoc (σ := σ) (α := Empty) (res := .error .revert) (st := σ.storage) (nt := σ.net)
    (sb := σ.selfBalance) (env := nofun) rfl ((body_run σ).2 h)

/-- **The effects of a `release` that returns.**  `_released` becomes the vested amount and never
falls; before the start it was and stays 0; the other variables keep their values.  An owner other than
the wallet receives the amount from its balance, which is 0 after the end; an owner equal to the wallet
leaves balance and ledger as they were. -/
theorem release_effects {σ τ : State VestingWallet Γ} (h : Stmt.runSt σ releaseStmt = .ok τ) : Releases σ ∧
    (word τ.storage "_released" rfl).1 = vestedNow σ ∧ word τ.storage "_owner" rfl = word σ.storage "_owner" rfl ∧
    word τ.storage "_start" rfl = startOf σ.storage ∧ word τ.storage "_duration" rfl = durationOf σ.storage ∧
    (σ.tx.timestamp.1 < (startOf σ.storage).1 →
      (word σ.storage "_released" rfl).1 = 0 ∧ (word τ.storage "_released" rfl).1 = 0) ∧
    ((word σ.storage "_owner" rfl).1 ≠ σ.tx.selfAddress.1 → τ.selfBalance.1 = σ.selfBalance.1 - amountNow σ ∧
      τ.net = Semantics.setBy (word σ.storage "_owner" rfl)
        ((Semantics.lookupBy (word σ.storage "_owner" rfl) σ.net).getD 0 - amountNow σ) σ.net ∧
      ((startOf σ.storage).1 + (durationOf σ.storage).1 ≤ σ.tx.timestamp.1 → τ.selfBalance.1 = 0)) ∧
    ((word σ.storage "_owner" rfl).1 = σ.tx.selfAddress.1 → τ.selfBalance = σ.selfBalance ∧ τ.net = σ.net) := by
  have hq : Releases σ := Classical.byContradiction fun h' => by rw [release_reverts h'] at h; cases h
  obtain ⟨amount, v, st, ha, hv, hst, h'⟩ := release_ok hq
  cases Except.ok.inj (h.symm.trans h')
  obtain ⟨h1, h2, h3, h4⟩ := word_save hst
  have hw : (word st "_released" rfl).1 = vestedNow σ := h1 ▸ hv
  have hc := hq.covered
  have hb := uint_le σ.selfBalance; have hr := uint_le (word σ.storage "_released" rfl)
  have hd := uint_le (durationOf σ.storage)
  have hle : vestedNow σ ≤ _ := schedule_le (Int.add_nonneg hb.1 hr.1)
  have hA : amountNow σ = vestedNow σ - (word σ.storage "_released" rfl).1 := rfl
  refine ⟨hq, hw, h2, h3, h4, fun ht => ?_, fun ho => ?_, fun ho => ⟨if_pos ho, if_pos ho⟩⟩
  · have h0 : vestedNow σ = 0 := if_pos ht
    exact ⟨by omega, hw.trans h0⟩
  · have he : (if _ then σ.selfBalance else uintOfNat (σ.selfBalance.1 - amount.1).toNat : UInt).1 =
        σ.selfBalance.1 - amountNow σ := (congrArg Subtype.val (if_neg ho)).trans
      ((uintOfNat_val (by unfold maxUint at hb; omega)).trans (by omega))
    refine ⟨he, ha ▸ if_neg ho, fun hs => he.trans ?_⟩
    have h0 : vestedNow σ = _ := (if_neg (by omega)).trans (if_pos hs)
    omega

/-- **The port's obligation of `release` is valid.** -/
theorem release_valid : ⊨ᶠ release_obligation := by
  unfold release_obligation
  intro σ _
  let ρ : State VestingWallet [.old] := σ.withEnv (σ.storage, ())
  refine Upd.afterT_intro (fun he => nomatch he) fun g ρ' hL => ?_
  obtain rfl : ρ' = ρ := Upd.Lands.eq (g := g) hL ⟨hL.1, congrArg Subtype.val (Option.some.inj hL.1),
    fun i => by cases i with | here => rfl | there i => exact nomatch i⟩
  rw [holds_modal_iff, Prog.runSt_single]
  by_cases hq : Releases ρ
  case neg => exact cast (congrArg (fun r => Modality.box.afterRunTR _ (Except.bind r _))
    (release_reverts hq)).symm ⟨trivial, nofun⟩
  obtain ⟨amount, v, st, _, _, _, h⟩ := release_ok hq
  refine cast (congrArg (fun r => Modality.box.afterRunTR _ (Except.bind r _)) h).symm ⟨?_, nofun⟩
  let τ := (ρ.withStorage st).pay (word ρ.storage "_owner" rfl) amount.1
  obtain ⟨-, h1, h2, h3, h4, h5, h6, -⟩ := release_effects h
  have h1 : _ ≤ (word τ.storage "_released" rfl).1 := h1 ▸ hq.covered
  change word τ.storage "_owner" rfl = _ at h2; change word τ.storage "_start" rfl = _ at h3
  change word τ.storage "_duration" rfl = _ at h4
  show holds τ _
  simp only [close_rw_s, find_denote τ (s := .app0 .storage) rfl, find_denote τ (s := .pvS .here) rfl, h2, h3, h4]
  exact ⟨fun h => (h5 (of_decide_eq_true h)).2.trans (h5 (of_decide_eq_true h)).1.symm, decide_eq_true h1,
    fun h h' => (h6 h').2.2 (checked_le h)⟩

/-- A total specification of `release` requires exactly `Releases`. -/
theorem requires_releases {req : Fml VestingWallet []} {ens frame : Fml VestingWallet ([] ++ (Olds ++ []))}
    (ht : TotalSpec (.none (Γ := Γ)) (call_part% 2 releaseCall) req ens frame) (σ : State VestingWallet []) :
    holds σ req ↔ Releases σ := by
  have hb := body_run σ
  unfold Prog.runSt at hb
  refine ⟨fun hq => Classical.byContradiction fun h => TotalSpec.not_of_reverts σ hq
    ⟨_, error_of_map (hb.2 h), .inl rfl⟩ ht, fun h => Classical.byContradiction fun hq => ?_⟩
  obtain ⟨e, he, _⟩ := ht.revert σ hq
  obtain ⟨_, _, _, _, _, _, _, h'⟩ := hb.1 h
  rw [show Prog.run (σ.withEnv (Δ := []) ()) _ = _ from he] at h'
  cases h'

/-- **Why `release` has no `TotalSpec` here.**  A `requires` that does not depend on the callees'
outcomes `TTx.ext` is none, whatever `ensures` and frame: from the initial state `release` returns, and
with its payment refused it reverts. -/
theorem release_not_total {req : Fml VestingWallet []} {ens frame : Fml VestingWallet ([] ++ (Olds ++ []))}
    (blind : ∀ (σ : State VestingWallet []) x, holds { σ with tx := { σ.tx with ext := x } } req ↔ holds σ req) :
    ¬ TotalSpec (.none (Γ := Γ)) (call_part% 2 releaseCall) req ens frame := by
  intro ht
  let σ := State.init VestingWallet
  let σ' : State VestingWallet [] := { σ with tx := { σ.tx with ext := [(sendKey ⟨0, rfl⟩ ⟨0, rfl⟩, .other [])] } }
  have hok : Releases σ := ⟨by decide +kernel, .inr (by decide +kernel), by decide +kernel, by
    show _ = _; decide +kernel⟩
  have hno : ¬ Releases σ' := fun h => absurd h.paid (by show ¬ _ = _; decide +kernel)
  exact hno ((requires_releases ht σ').1 ((blind σ _).2 ((requires_releases ht σ).2 hok)))

/-! ## Control: something released before the start -/

/-- `_start == 1`, `_released == 1`, a balance of 5, at time 0: a typed state, not claimed reachable. -/
def early : State VestingWallet [] := { State.init VestingWallet with
  storage := (((Storage.init VestingWallet).save (SRef.ofRoot (T := .prim .uint) "_start" rfl)
    (.prim (p := .uint) ⟨1, rfl⟩)).bind fun st => st.save (SRef.ofRoot (T := .prim .uint) "_released" rfl)
      (.prim (p := .uint) ⟨1, rfl⟩)).getD (Storage.init _)
  selfBalance := ⟨5, rfl⟩ }

/-- **Control**: `release` reverts at `early`, before the start, where the sum is a `uint`, the schedule
returns and a payment of 0 succeeds: only the released amount is not covered. -/
theorem early_reverts : early.tx.timestamp.1 < (word early.storage "_start" rfl).1 ∧
    early.selfBalance.1 + (word early.storage "_released" rfl).1 ≤ maxUint ∧ PaymentSucceeds early ⟨0, rfl⟩ ∧
    ¬ (word early.storage "_released" rfl).1 ≤ vestedNow early ∧ Stmt.runSt early releaseStmt = .error .revert :=
  have hc : ¬ (word early.storage "_released" rfl).1 ≤ vestedNow early := by decide +kernel
  ⟨by decide +kernel, by decide +kernel, by show _ = _; decide +kernel, hc, release_reverts fun h => hc h.covered⟩

/-! ## Axioms -/

/-- info: 'Solidity.Examples.TotalSpecs.VestingWalletRelease.vested_le_nat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms vested_le_nat
/-- info: 'Solidity.Examples.TotalSpecs.VestingWalletRelease.release_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms release_ok
/-- info: 'Solidity.Examples.TotalSpecs.VestingWalletRelease.release_reverts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms release_reverts
/-- info: 'Solidity.Examples.TotalSpecs.VestingWalletRelease.release_effects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms release_effects
/-- info: 'Solidity.Examples.TotalSpecs.VestingWalletRelease.release_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms release_valid
/-- info: 'Solidity.Examples.TotalSpecs.VestingWalletRelease.requires_releases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms requires_releases
/-- info: 'Solidity.Examples.TotalSpecs.VestingWalletRelease.release_not_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms release_not_total
/-- info: 'Solidity.Examples.TotalSpecs.VestingWalletRelease.early_reverts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms early_reverts

end Solidity.Examples.TotalSpecs.VestingWalletRelease
