import Solidity.Calculus.PaymentConditions
import Solidity.Examples.Benchmark.Defi.VestingWallet
import Solidity.Examples.TotalSpecs.Support

/-!
# OpenZeppelin 4.9.6 `VestingWallet`: where the vested amounts return

Exact success conditions of the port `Examples/Benchmark/Defi/VestingWallet.lean`,
read off its runs (`bodySt`), both halves.  In these functions every halt is a revert,
division by zero included, so a run is a partial value (`scheduleM`, `vestedM`, `releasableM`).

* `schedule_returns`, `schedule_reverts`: `_vestingSchedule(A, t)` returns
  exactly where `ScheduleOk` holds, and then `schedule`.  The end test is
  strict, so a zero duration at the start time reaches the division.
* `vestedAmount_returns`, `vestedAmount_reverts`: `vestedAmount(t)` returns exactly
  where balance plus `_released` is a `uint256` and the schedule of it returns.
* `releasable_returns`, `releasable_reverts`: `releasable()` returns exactly
  where `vestedAmount(uint64(block.timestamp))` does and is at least `_released`.
* `vestedAmount_total`, `releasable_total`: the same conditions and results as
  clauses, each a `TotalSpec`.
* `release_ok`, `release_reverts`: `release()` returns exactly where `releasable()`
  does and the beneficiary accepts the difference (`ReleaseOk`); what it writes and pays.
  No clause reads the recipient's answer, so this stays at run level.
* `vestedAmount_proved`: the port's first unknown obligation, derived in the calculus (`⊢`).
* `vestedAmount_valid`, `releasable_valid`, `release_valid`: the port's three unknown
  obligations are valid (`⊨ᶠ`).  Validity is not a derivation: for `releasable` and
  `release` none is given here, and their census rows stay unknown.
* `atStart_reverts`: a state with zero duration at the start time; `beforeStart_returns`:
  before the start it returns zero for any duration.

A `uint64` is a word below `2^256` in a typed state, so `_start + _duration`
can overflow here (`ScheduleOk`); the parameter ranges over every word.
-/
namespace Solidity.Examples.TotalSpecs.VestingWallet

open scoped Scoped
open Solidity.Examples.Benchmark.Defi.VestingWallet
open Solidity.PaymentConditions (RecipientAccepts canPay_iff)
open Semantics (lookupBy)

local instance : InContract := ⟨VestingWallet⟩

/-! ## Runs of straight-line code -/

abbrev W : Type := PrimTy.uint.Denote
/-- The largest `uint256`. -/
local notation "MAX" => (115792089237316195423570985008687907853269984665640564039457584007913129639935 : Int)
/-- An integer as a `uint256`, `none` out of range. -/
def toW (n : Int) : Option W := PrimTy.ofInt? .uint n

theorem toW_def (n : Int) :
    toW n = if h : PrimTy.uint.inRange n = true then some (⟨n, h⟩ : W) else none := rfl

theorem toW_eq {n : Int} {v : W} : toW n = some v ↔ v.1 = n := by
  rw [toW_def]
  constructor
  · intro h; split at h <;> cases h; rfl
  · rintro rfl; rw [dif_pos v.2]; rfl

theorem toW_none {n : Int} : toW n = none ↔ n < 0 ∨ MAX < n := by
  rw [toW_def]
  split <;> rename_i h <;> simp only [PrimTy.inRange, decide_eq_true_eq] at h
  · simp only [reduceCtorEq, false_iff]; omega
  · simp only [true_iff]; omega

theorem toW_some {n : Int} (h0 : 0 ≤ n) (h1 : n ≤ MAX) : ∃ v : W, toW n = some v ∧ v.1 = n :=
  Decide.uint_ofInt?_some h0 (by omega)

section Runs

variable {C : Contract} {Γ Γ₁ Γ₂ rs Γ' ps Γf : Ctx}

/-- A callee's run from its parameters, its own locals dropped. -/
def bodySt (ret : CallRet Γ rs Γ') (body : Prog C (rs ++ ps) Γf) (σ : State C ps) :
    TRes (State C (rs ++ ps)) :=
  (Prog.runSt (ret.enterT σ).st body).map (State.drop body.ext)

/-- A state with other storage, ledger and balance. -/
def glob (σ : State C Γ) (k : Storage C × Ledger × W) : State C Γ :=
  { σ with storage := k.1, net := k.2.1, selfBalance := k.2.2 }

/-- A call of a callee without memory: its globals kept, its results assigned. -/
theorem call_run {f : Name} {args : Args C Γ ps} {ret : CallRet Γ rs Γ'}
    {body : Prog C (rs ++ ps) Γf} {σ : State C Γ} {a : TEnv C σ.H ps}
    (ha : args.evalT σ = .ok a) {α : Type} {m : Option α} {k : α → Storage C × Ledger × W}
    {e : α → TEnv C σ.H (rs ++ ps)} (h : bodySt ret body (σ.withEnv a) =
      (TRes.ofOpt m).map fun v => (glob σ (k v)).withEnv (e v)) :
    Stmt.runSt σ (.call f args ret body) =
      (TRes.ofOpt m).map fun v => (glob σ (k v)).withEnv (ret.leaveT σ.env (TEnv.take rs (e v))) := by
  show (TRun.call args ret body.ext body.runR σ).map (·.st) = _
  rw [TRun.call_eq, ha]
  show (TRun.callFrom _ body.ext body.runR σ _).map _ = _
  unfold TRun.callFrom
  unfold bodySt Prog.runSt Prog.run at h
  revert h
  cases body.runR (ret.enterT (σ.withEnv a)).st with
  | error e => cases m <;> intro h <;> cases h; rfl
  | ok o =>
    cases m with
    | none => intro h; cases h
    | some v =>
      intro h
      obtain ⟨τ, i⟩ := o
      have key : ∀ (τ' : State C (rs ++ ps)) (i' : σ.H <+: τ'.H),
          τ' = (glob σ (k v)).withEnv (e v) →
          τ'.withEnv (ret.leaveT (TEnv.wk i' Γ σ.env) (TEnv.take rs τ'.env)) =
            (glob σ (k v)).withEnv (ret.leaveT σ.env (TEnv.take rs (e v))) := by
        rintro _ i' rfl
        show (glob σ (k v)).withEnv (ret.leaveT (TEnv.wk i' Γ σ.env) _) = _
        rw [show TEnv.wk i' Γ σ.env = σ.env from TEnv.wk_self i' Γ _]
        rfl
      exact congrArg Except.ok (key _ _ (Except.ok.inj h : τ.drop body.ext = _))

/-- A call of a callee that only computes `m`: the result assigned. -/
theorem call_val {f : Name} {args : Args C Γ ps} {ret : CallRet Γ [.val .uint] Γ'}
    {body : Prog C ([.val .uint] ++ ps) Γf} {σ : State C Γ} {a : TEnv C σ.H ps}
    (ha : args.evalT σ = .ok a) {m : Option W} (h : bodySt ret body (σ.withEnv a) =
      (TRes.ofOpt m).map fun v => (σ.withEnv a).push (t := .val .uint) v) :
    Stmt.runSt σ (.call f args ret body) =
      (TRes.ofOpt m).map fun v => σ.withEnv (ret.leaveT σ.env (v, ())) :=
  call_run (rs := [.val .uint]) (k := fun _ => (σ.storage, σ.net, σ.selfBalance)) (e := fun v => (v, a)) ha h

theorem cons_ok {σ : State C Γ} {s : Stmt C Γ Γ₁} {P : Prog C Γ₁ Γ₂} {τ : State C Γ₁}
    (h : Stmt.runSt σ s = .ok τ) : Prog.runSt σ (.cons s P) = Prog.runSt τ P := by
  rw [Prog.runSt_cons, h]; rfl

theorem cons_error {σ : State C Γ} {s : Stmt C Γ Γ₁} {P : Prog C Γ₁ Γ₂} {e : THalt}
    (h : Stmt.runSt σ s = .error e) : Prog.runSt σ (.cons s P) = .error e := by
  rw [Prog.runSt_cons, h]; rfl

variable {σ : State C Γ} {c : Val C Γ .bool} {thn : Prog C Γ Γ₁} {els : Prog C Γ Γ₂}

theorem ite_true (h : c.evalT σ = .ok true) :
    Stmt.runSt σ (.ite c thn els) = (Prog.runSt σ thn).map (State.drop thn.ext) := by
  rw [Stmt.runSt_ite, h]; rfl
theorem ite_false (h : c.evalT σ = .ok false) :
    Stmt.runSt σ (.ite c thn els) = (Prog.runSt σ els).map (State.drop els.ext) := by
  rw [Stmt.runSt_ite, h]; rfl
theorem ite_error {e : THalt} (h : c.evalT σ = .error e) :
    Stmt.runSt σ (.ite c thn els) = .error e := by
  rw [Stmt.runSt_ite, h]; rfl

theorem assign_run {p : PrimTy} {i : Idx Γ (.val p)} {v : Val C Γ p} {r : TRes p.Denote}
    (h : v.evalT σ = r) : Stmt.runSt σ (.assignLocal i v) = r.map (σ.setLocal i) := by
  rw [Stmt.runSt_assignLocal, h]

/-- A total specification from the callee's run as a partial function `m`:
`requires` says where `m` is defined. -/
theorem total_of_run {r : Var} {res : Option (Idx Γ (.val .uint))}
    {body : Prog C ([.val .uint] ++ ps) Γf} {req : Fml C ps}
    {ens frame : Fml C ([.val .uint] ++ (Olds ++ ps))} {m : State C ps → Option W}
    {P : State C ps → Prop} (hr : ∀ σ, bodySt (.val .uint r res : CallRet Γ _ _) body σ =
      (TRes.ofOpt (m σ)).map fun v => σ.push (t := .val .uint) v)
    (hq : ∀ σ, holds σ req ↔ P σ) (hn : ∀ σ, ¬ P σ → m σ = none)
    (hs : ∀ σ, P σ → ∃ v, m σ = some v ∧
      holds ((σ.push (t := .val .uint) v).withOlds [.val .uint] σ.net σ.storage) (.and ens frame)) :
    TotalSpec (.val .uint r res : CallRet Γ _ _) body req ens frame := by
  constructor
  · intro σ h
    obtain ⟨v, hv, he⟩ := hs σ ((hq σ).1 h)
    have h' := hr σ
    rw [hv] at h'
    unfold bodySt Prog.runSt at h'
    revert h'
    cases Prog.run ((CallRet.val .uint r res : CallRet Γ _ _).enterT σ).st body with
    | error => intro h'; cases h'
    | ok o =>
      intro h'
      refine ⟨?_, nofun⟩
      show holds ((o.st.drop body.ext).withOlds _ _ _) _
      rw [show o.st.drop body.ext = σ.push v from Except.ok.inj h']
      exact he
  · intro σ h
    have h' := hr σ
    rw [hn σ (mt (hq σ).2 h)] at h'
    unfold bodySt Prog.runSt at h'
    revert h'
    cases Prog.run ((CallRet.val .uint r res : CallRet Γ _ _).enterT σ).st body with
    | ok => intro h'; cases h'
    | error e => intro h'; cases h'; exact ⟨_, rfl, .inl rfl⟩

end Runs

/-! ## The functions as run -/

/-- The state variable `n` of a storage. -/
def rd (s : Storage VestingWallet) (n : Name)
    (h : VestingWallet.rootType n = some (.prim .uint) := by rfl) : W := (SFields.get s h).view

/-- `_vestingSchedule(A, t)` at start `S` and duration `D`, operation by
operation; `none` where one halts. -/
def scheduleM (A t S D : W) : Option W :=
  if t.1 < S.1 then some (PrimTy.dflt .uint) else
  (toW (S.1 + D.1)).bind fun e => if t.1 > e.1 then some A else
  (toW (t.1 - S.1)).bind fun x => (toW (A.1 * x.1)).bind fun y =>
  if D.1 = 0 then none else toW (Int.tdiv y.1 D.1)

/-- `vestedAmount(t)`. -/
def vestedM {Γ : Ctx} (σ : State VestingWallet Γ) (t : W) : Option W :=
  (toW (σ.selfBalance.1 + (rd σ.storage "_released").1)).bind fun A =>
    scheduleM A t (rd σ.storage "_start") (rd σ.storage "_duration")

/-- `uint64(x)`. -/
def low64 (x : W) : W :=
  ⟨x.1 % 18446744073709551616, by
    have h := x.2; simp only [PrimTy.inRange, decide_eq_true_eq] at h ⊢; omega⟩

/-- `releasable()`. -/
def releasableM {Γ : Ctx} (σ : State VestingWallet Γ) : Option W :=
  (vestedM σ (low64 σ.tx.timestamp)).bind fun v => toW (v.1 - (rd σ.storage "_released").1)

def scheduleCall : Fml VestingWallet [] := dl!{ [ _vestingSchedule(a, uint64(t)); ] true }
def vestedCall : Fml VestingWallet [] := dl!{ [ vestedAmount(uint64(t)); ] true }
def releasableCall : Fml VestingWallet [] := dl!{ [ releasable(); ] true }

def releaseCall : Fml VestingWallet [] := dl!{ [ release(); ] true }

abbrev u : LTy := .val .uint
abbrev U3 : Ctx := [u, u, u]
abbrev U4 : Ctx := u :: U3
abbrev U5 : Ctx := u :: U4
abbrev U6 : Ctx := u :: U5
abbrev U7 : Ctx := u :: U6
abbrev U8 : Ctx := u :: U7

theorem schedule_run (σ : State VestingWallet [u, u]) :
    bodySt (call_part% 1 scheduleCall) (call_part% 2 scheduleCall) σ =
      (TRes.ofOpt (scheduleM σ.env.2.1 σ.env.1 (rd σ.storage "_start") (rd σ.storage "_duration"))).map
        fun v => σ.push (t := u) v := by
  obtain ⟨s, H, hp, ⟨t, A, ⟨⟩⟩, net, bal, tx⟩ := σ
  let E {Δ : Ctx} (e : TEnv VestingWallet H Δ) : State VestingWallet Δ := ⟨s, H, hp, e, net, bal, tx⟩
  let S := rd s "_start"
  let D := rd s "_duration"
  let o : W := PrimTy.dflt .uint
  simp only [bodySt]
  rw [cons_ok (τ := E (Δ := U4) (o, o, t, A, ())) rfl,
    cons_ok (τ := E (Δ := U4) (S, o, t, A, ())) rfl, Prog.runSt_single]
  unfold scheduleM
  by_cases h1 : t.1 < S.1
  · rw [ite_true ?_, if_pos h1]; rfl
    exact congrArg Except.ok (decide_eq_true h1)
  rw [ite_false ?_, if_neg h1]
  rotate_left
  · exact congrArg Except.ok (decide_eq_false h1)
  rw [cons_ok (τ := E (Δ := U5) (o, S, o, t, A, ())) rfl,
    cons_ok (τ := E (Δ := U5) (D, S, o, t, A, ())) rfl,
    cons_ok (τ := E (Δ := U6) (o, D, S, o, t, A, ())) rfl,
    cons_ok (τ := E (Δ := U6) (S, D, S, o, t, A, ())) rfl, Prog.runSt_single]
  have hc : ∀ r, toW (S.1 + D.1) = r →
      (Val.binop BinOp.gt rfl rfl
        (Val.simple (Simple.local (.there (.there (.there (.there .here))))))
        (Val.binop BinOp.add rfl rfl (Val.simple (Simple.local .here))
          (Val.simple (Simple.local (.there .here)))) : Val VestingWallet _ .bool).evalT
          (E (Δ := U6) (S, D, S, o, t, A, ())) =
        (TRes.ofOpt r).bind fun e => .ok (decide (t.1 > e.1)) := by
    rintro _ rfl; rfl
  show Except.map _ (Except.map _ _) = Except.map _ (TRes.ofOpt ((toW (S.1 + D.1)).bind _))
  cases h2 : toW (S.1 + D.1) with
  | none => rw [ite_error (hc _ h2)]; rfl
  | some e =>
    show _ = Except.map _ (TRes.ofOpt (if t.1 > e.1 then _ else _))
    by_cases h3 : t.1 > e.1
    · rw [ite_true ((hc _ h2).trans (congrArg Except.ok (decide_eq_true h3))), if_pos h3]; rfl
    rw [ite_false ((hc _ h2).trans (congrArg Except.ok (decide_eq_false h3))), if_neg h3,
      cons_ok (τ := E (Δ := U7) (o, S, D, S, o, t, A, ())) rfl,
      cons_ok (τ := E (Δ := U7) (D, S, D, S, o, t, A, ())) rfl,
      cons_ok (τ := E (Δ := U8) (o, D, S, D, S, o, t, A, ())) rfl,
      cons_ok (τ := E (Δ := U8) (S, D, S, D, S, o, t, A, ())) rfl, Prog.runSt_single,
      assign_run (r := TRes.ofOpt ((toW (t.1 - S.1)).bind fun x => (toW (A.1 * x.1)).bind fun y =>
        if D.1 = 0 then none else toW (Int.tdiv y.1 D.1)))]
    · generalize (toW (t.1 - S.1)).bind _ = r
      cases r <;> rfl
    · change Except.bind (Except.bind (TRes.ofOpt (toW (t.1 - S.1)))
        fun x => TRes.ofOpt (toW (A.1 * x.1))) (fun y => TRes.ofOpt (BinOp.div.evalT rfl y D)) = _
      cases toW (t.1 - S.1) with
      | none => rfl
      | some x =>
        show Except.bind (TRes.ofOpt (toW (A.1 * x.1))) _ = TRes.ofOpt ((toW (A.1 * x.1)).bind _)
        cases toW (A.1 * x.1) with
        | none => rfl
        | some y =>
          change TRes.ofOpt (Option.bind (if D.1 = 0 then none else some (Int.tdiv y.1 D.1)) toW) =
            TRes.ofOpt (if _ then _ else _)
          split <;> rfl

theorem vested_run (σ : State VestingWallet [u]) :
    bodySt (call_part% 1 vestedCall) (call_part% 2 vestedCall) σ =
      (TRes.ofOpt (vestedM σ σ.env.1)).map fun v => σ.push (t := u) v := by
  obtain ⟨s, H, hp, ⟨t, ⟨⟩⟩, net, bal, tx⟩ := σ
  let E {Δ : Ctx} (e : TEnv VestingWallet H Δ) : State VestingWallet Δ := ⟨s, H, hp, e, net, bal, tx⟩
  let R := rd s "_released"
  let o : W := PrimTy.dflt .uint
  simp only [bodySt]
  rw [cons_ok (τ := E (Δ := U3) (o, o, t, ())) rfl, cons_ok (τ := E (Δ := U3) (R, o, t, ())) rfl]
  have ha : ∀ r, toW (bal.1 + R.1) = r → ∀ x, Stmt.runSt (E (Δ := U3) (R, o, t, ()))
      (.declLocal .uint x (some (.binop .add rfl rfl (.simple (.env .selfBalance rfl))
        (.simple (.local .here))))) = (TRes.ofOpt r).map fun A => E (Δ := U4) (A, R, o, t, ()) := by
    rintro _ rfl x
    exact Stmt.runSt_declLocal _ _ _ _
  show _ = Except.map _ (TRes.ofOpt ((toW (bal.1 + R.1)).bind _))
  cases h1 : toW (bal.1 + R.1) with
  | none => rw [cons_error (ha _ h1 _)]; rfl
  | some A =>
    rw [cons_ok (ha _ h1 _), Prog.runSt_single, call_val (ps := [u, u])
      (m := scheduleM A t (rd s "_start") (rd s "_duration")) (a := (t, A, ())) ?_ ?_]
    · show _ = Except.map _ (TRes.ofOpt (scheduleM A t (rd s "_start") (rd s "_duration")))
      cases scheduleM A t (rd s "_start") (rd s "_duration") <;> rfl
    · rfl
    · exact schedule_run (E (Δ := [u, u]) (t, A, ()))

theorem releasable_run (σ : State VestingWallet []) :
    bodySt (call_part% 1 releasableCall) (call_part% 2 releasableCall) σ =
      (TRes.ofOpt (releasableM σ)).map fun v => σ.push (t := u) v := by
  obtain ⟨s, H, hp, ⟨⟩, net, bal, tx⟩ := σ
  let E {Δ : Ctx} (e : TEnv VestingWallet H Δ) : State VestingWallet Δ := ⟨s, H, hp, e, net, bal, tx⟩
  let R := rd s "_released"
  let T := low64 tx.timestamp
  let o : W := PrimTy.dflt .uint
  simp only [bodySt]
  rw [cons_ok (τ := E (Δ := [u, u]) (o, o, ())) rfl, cons_ok (τ := E (Δ := [u, u]) (R, o, ())) rfl,
    cons_ok (τ := E (Δ := U3) (T, R, o, ())) ?_, cons_ok (τ := E (Δ := U4) (o, T, R, o, ())) rfl]
  rotate_left
  · rw [Stmt.runSt_declLocal]
    show Except.map _ (TRes.ofOpt (toW (Int.tmod tx.timestamp.1 18446744073709551616))) = _
    rw [show toW (Int.tmod tx.timestamp.1 18446744073709551616) = some T from ?_]
    · rfl
    · have h := CloseS.uintRange tx.timestamp
      rw [Int.tmod_eq_emod_of_nonneg h.1]
      exact toW_eq.2 rfl
  rw [Prog.runSt_cons, call_val (ps := [u]) (m := vestedM (E (Δ := [u]) (T, ())) T) (a := (T, ())) ?_ ?_]
  · show _ = Except.map _ (TRes.ofOpt ((vestedM (E (Δ := [u]) (T, ())) T).bind _))
    cases vestedM (E (Δ := [u]) (T, ())) T with
    | none => rfl
    | some V =>
      show Except.map _ (Prog.runSt (E (Δ := U4) (V, T, R, o, ())) _) = Except.map _ (TRes.ofOpt (toW (V.1 - R.1)))
      rw [Prog.runSt_single, assign_run (r := TRes.ofOpt (toW (V.1 - R.1))) rfl]
      cases toW (V.1 - R.1) <;> rfl
  · rfl
  · exact vested_run (E (Δ := [u]) (T, ()))

/-- The storage with `_released` set. -/
def setRel (s : Storage VestingWallet) (v : W) : Storage VestingWallet :=
  SFields.set (T := .prim .uint) s (f := "_released") rfl (.prim v)

/-- `release()`: the amount booked, then paid. -/
def releaseM (σ : State VestingWallet []) : TRes (State VestingWallet []) :=
  (TRes.ofOpt (releasableM σ)).bind fun m =>
  (TRes.ofOpt (toW ((rd σ.storage "_released").1 + m.1))).bind fun v =>
  if σ.canPay (rd σ.storage "_beneficiary") m then
    .ok ((σ.withStorage (setRel σ.storage v)).pay (rd σ.storage "_beneficiary") m.1)
  else .error .revert

theorem release_run (σ : State VestingWallet []) :
    bodySt (call_part% 1 releaseCall) (call_part% 2 releaseCall) σ = releaseM σ := by
  obtain ⟨s, H, hp, ⟨⟩, net, bal, tx⟩ := σ
  let E {Δ : Ctx} (s : Storage VestingWallet) (e : TEnv VestingWallet H Δ) :
    State VestingWallet Δ := ⟨s, H, hp, e, net, bal, tx⟩
  let R := rd s "_released"
  let B := rd s "_beneficiary"
  let o : W := PrimTy.dflt .uint
  simp only [bodySt]
  rw [cons_ok (τ := E (Δ := [u]) s (o, ())) rfl, Prog.runSt_cons, call_val (ps := [])
    (m := releasableM (E (Δ := []) s ())) (a := ()) ?_ ?_]
  · unfold releaseM
    show _ = Except.bind (TRes.ofOpt (releasableM (E (Δ := []) s ()))) _
    cases releasableM (E (Δ := []) s ()) with
    | none => rfl
    | some m =>
      show Except.map _ (Prog.runSt (E (Δ := [u]) s (m, ())) _) =
        Except.bind (TRes.ofOpt (toW (R.1 + m.1))) _
      have ha : ∀ r, toW (R.1 + m.1) = r → ∀ h1 h2, Stmt.runSt (E (Δ := [u]) s (m, ()))
          (.opAssign .add h1 h2 (.root "_released" rfl) (.simple (.local .here))) =
          (TRes.ofOpt r).map fun v => E (Δ := [u]) (setRel s v) (m, ()) := by
        rintro _ rfl _ _
        show Except.map _ (Except.bind (TRes.ofOpt (toW (R.1 + m.1))) _) = _
        cases toW (R.1 + m.1) <;> rfl
      cases h1 : toW (R.1 + m.1) with
      | none => rw [cons_error (ha _ h1 _ _)]; rfl
      | some v =>
        rw [cons_ok (ha _ h1 _ _), cons_ok (τ := E (Δ := [u, u]) (setRel s v) (o, m, ())) rfl,
          cons_ok (τ := E (Δ := [u, u]) (setRel s v) (rd (setRel s v) "_beneficiary", m, ())) rfl,
          Prog.runSt_single]
        have hb : rd (setRel s v) "_beneficiary" = B :=
          congrArg SVal.view (SFields.get_set_ne s _ _ (by decide) _)
        rw [hb]
        show Except.map _ (Except.map _ (if (E (Δ := [u, u]) (setRel s v) (B, m, ())).canPay B m
          then _ else _)) = (if (E (Δ := []) s ()).canPay B m then _ else _)
        rw [show (E (Δ := [u, u]) (setRel s v) (B, m, ())).canPay B m =
          (E (Δ := []) s ()).canPay B m from rfl]
        cases (E (Δ := []) s ()).canPay B m <;> rfl
  · rfl
  · exact releasable_run (E (Δ := []) s ())

/-! ## Where the runs return, and with what -/

/-- What the schedule vests of `A` at `t`, over the integers. -/
def schedule (A t S D : Int) : Int :=
  if t < S then 0 else if D < t - S then A else A * (t - S) / D

/-- Where `_vestingSchedule` returns. -/
def ScheduleOk (A t S D : Int) : Prop :=
  t < S ∨ D ≤ MAX - S ∧ (D < t - S ∨ D ≠ 0 ∧ (t = S ∨ A ≤ MAX / (t - S)))

theorem scheduleM_some {A t S D : W} (h : ScheduleOk A.1 t.1 S.1 D.1) :
    ∃ v, scheduleM A t S D = some v ∧ v.1 = schedule A.1 t.1 S.1 D.1 := by
  have hA := CloseS.uintRange A; have ht := CloseS.uintRange t
  have hS := CloseS.uintRange S; have hD := CloseS.uintRange D
  unfold scheduleM schedule
  by_cases h1 : t.1 < S.1
  · exact ⟨_, if_pos h1, (if_pos h1).symm⟩
  rw [if_neg h1, if_neg h1]
  obtain ⟨h2, h3⟩ := h.resolve_left h1
  obtain ⟨e, he, he'⟩ := toW_some (n := S.1 + D.1) (by omega) (by omega)
  rw [he, Option.bind_some]
  by_cases h4 : D.1 < t.1 - S.1
  · rw [if_pos (by omega), if_pos h4]; exact ⟨A, rfl, rfl⟩
  rw [if_neg (by omega), if_neg h4]
  obtain ⟨h5, h6⟩ := h3.resolve_left h4
  obtain ⟨x, hx, hx'⟩ := toW_some (n := t.1 - S.1) (by omega) (by omega)
  have h7 : 0 ≤ A.1 * x.1 := Int.mul_nonneg hA.1 (CloseS.uintRange x).1
  have h8 : A.1 * x.1 ≤ MAX := by
    rcases h6 with h6 | h6
    · rw [show x.1 = 0 by omega, Int.mul_zero]; decide
    · by_cases h9 : x.1 = 0
      · rw [h9, Int.mul_zero]; decide
      · exact (Int.le_ediv_iff_mul_le (by omega)).1 (hx' ▸ h6)
  obtain ⟨y, hy, hy'⟩ := toW_some h7 h8
  rw [hx, Option.bind_some, hy, Option.bind_some, if_neg h5, hy', Int.tdiv_eq_ediv_of_nonneg h7, ← hx']
  exact toW_some (Int.ediv_nonneg h7 hD.1) (Int.le_trans (Int.ediv_le_self _ h7) h8)

theorem scheduleM_none {A t S D : W} (h : ¬ ScheduleOk A.1 t.1 S.1 D.1) :
    scheduleM A t S D = none := by
  have hD := CloseS.uintRange D
  simp only [ScheduleOk, not_or, not_and] at h
  obtain ⟨h1, h⟩ := h
  unfold scheduleM
  rw [if_neg h1]
  cases he : toW (S.1 + D.1) with
  | none => rfl
  | some e =>
    have he := toW_eq.1 he; have he' := CloseS.uintRange e
    obtain ⟨h4, h⟩ := h (by omega)
    rw [Option.bind_some, if_neg (by omega)]
    cases hx : toW (t.1 - S.1) with
    | none => rfl
    | some x =>
      have hx := toW_eq.1 hx
      rw [Option.bind_some]
      cases hy : toW (A.1 * x.1) with
      | none => rfl
      | some y =>
        rw [Option.bind_some]
        by_cases h5 : D.1 = 0
        · exact if_pos h5
        · have h6 := h h5
          exact absurd ((Int.le_ediv_iff_mul_le (by omega)).2
            (hx ▸ toW_eq.1 hy ▸ Int.le_of_lt_add_one (CloseS.uintRange y).2)) h6.2

/-- **`_vestingSchedule(A, t)` returns** `schedule` where `ScheduleOk` holds. -/
theorem schedule_returns {σ : State VestingWallet [u, u]}
    (h : ScheduleOk σ.env.2.1.1 σ.env.1.1 (rd σ.storage "_start").1 (rd σ.storage "_duration").1) :
    ∃ v, bodySt (call_part% 1 scheduleCall) (call_part% 2 scheduleCall) σ = .ok (σ.push (t := u) v) ∧
      v.1 = schedule σ.env.2.1.1 σ.env.1.1 (rd σ.storage "_start").1 (rd σ.storage "_duration").1 := by
  obtain ⟨v, hv, hv'⟩ := scheduleM_some h
  exact ⟨v, by rw [schedule_run, hv]; rfl, hv'⟩

/-- Elsewhere it reverts. -/
theorem schedule_reverts {σ : State VestingWallet [u, u]}
    (h : ¬ ScheduleOk σ.env.2.1.1 σ.env.1.1 (rd σ.storage "_start").1 (rd σ.storage "_duration").1) :
    bodySt (call_part% 1 scheduleCall) (call_part% 2 scheduleCall) σ = .error .revert := by
  rw [schedule_run, scheduleM_none h]; rfl

/-- What is vested of balance plus released stays within it. -/
theorem schedule_range {A t S D : Int} (hA : 0 ≤ A) (hD : 0 ≤ D) :
    0 ≤ schedule A t S D ∧ schedule A t S D ≤ A := by
  unfold schedule
  split
  · omega
  split
  · omega
  · rename_i h1 h2
    refine ⟨Int.ediv_nonneg (Int.mul_nonneg hA (by omega)) hD, ?_⟩
    by_cases h : D = 0
    · rw [h, Int.ediv_zero]; exact hA
    · exact Int.ediv_le_of_le_mul (by omega) (Int.mul_le_mul_of_nonneg_left (by omega) hA)

section Specs

variable {Γ : Ctx}

/-- What `vestedAmount(t)` returns. -/
def vested (σ : State VestingWallet Γ) (t : Int) : Int :=
  schedule (σ.selfBalance.1 + (rd σ.storage "_released").1) t (rd σ.storage "_start").1
    (rd σ.storage "_duration").1

/-- Where `vestedAmount(t)` returns. -/
def VestedOk (σ : State VestingWallet Γ) (t : Int) : Prop :=
  (rd σ.storage "_released").1 ≤ MAX - σ.selfBalance.1 ∧
    ScheduleOk (σ.selfBalance.1 + (rd σ.storage "_released").1) t (rd σ.storage "_start").1
      (rd σ.storage "_duration").1

theorem vestedM_some {σ : State VestingWallet Γ} {t : W} (h : VestedOk σ t.1) :
    ∃ v, vestedM σ t = some v ∧ v.1 = vested σ t.1 := by
  have hb := CloseS.uintRange σ.selfBalance; have hR := CloseS.uintRange (rd σ.storage "_released")
  obtain ⟨h1, h2⟩ := h
  obtain ⟨A, hA, hA'⟩ := toW_some (n := σ.selfBalance.1 + (rd σ.storage "_released").1)
    (by omega) (by omega)
  unfold vestedM vested
  rw [hA, Option.bind_some, ← hA']
  exact scheduleM_some (hA' ▸ h2)

theorem vestedM_none {σ : State VestingWallet Γ} {t : W} (h : ¬ VestedOk σ t.1) :
    vestedM σ t = none := by
  unfold vestedM
  cases hA : toW (σ.selfBalance.1 + (rd σ.storage "_released").1) with
  | none => rfl
  | some A =>
    have hA' := toW_eq.1 hA; have := CloseS.uintRange A
    exact scheduleM_none fun h' => h ⟨by omega, hA' ▸ h'⟩

/-- Where `releasable()` returns. -/
def ReleasableOk (σ : State VestingWallet Γ) : Prop :=
  VestedOk σ (low64 σ.tx.timestamp).1 ∧
    (rd σ.storage "_released").1 ≤ vested σ (low64 σ.tx.timestamp).1

theorem releasableM_some {σ : State VestingWallet Γ} (h : ReleasableOk σ) :
    ∃ v, releasableM σ = some v ∧
      v.1 = vested σ (low64 σ.tx.timestamp).1 - (rd σ.storage "_released").1 := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨v, hv, hv'⟩ := vestedM_some h1
  have := CloseS.uintRange v; have := CloseS.uintRange (rd σ.storage "_released")
  unfold releasableM
  rw [hv, Option.bind_some, ← hv']
  exact toW_some (by omega) (by omega)

theorem releasableM_none {σ : State VestingWallet Γ} (h : ¬ ReleasableOk σ) :
    releasableM σ = none := by
  unfold releasableM
  by_cases h1 : VestedOk σ (low64 σ.tx.timestamp).1
  · obtain ⟨v, hv, hv'⟩ := vestedM_some h1
    rw [hv, Option.bind_some]
    exact toW_none.2 (.inl (by have := Int.not_le.1 fun h2 => h ⟨h1, h2⟩; omega))
  · rw [vestedM_none h1]; rfl

/-- **`vestedAmount(t)` returns** the schedule of balance plus released where `VestedOk` holds. -/
theorem vestedAmount_returns {σ : State VestingWallet [u]} (h : VestedOk σ σ.env.1.1) :
    ∃ v, bodySt (call_part% 1 vestedCall) (call_part% 2 vestedCall) σ = .ok (σ.push (t := u) v) ∧
      v.1 = vested σ σ.env.1.1 := by
  obtain ⟨v, hv, hv'⟩ := vestedM_some h
  exact ⟨v, by rw [vested_run, hv]; rfl, hv'⟩

/-- Elsewhere it reverts. -/
theorem vestedAmount_reverts {σ : State VestingWallet [u]} (h : ¬ VestedOk σ σ.env.1.1) :
    bodySt (call_part% 1 vestedCall) (call_part% 2 vestedCall) σ = .error .revert := by
  rw [vested_run, vestedM_none h]; rfl

/-- **`releasable()` returns** what is vested at `uint64(block.timestamp)`, less `_released`. -/
theorem releasable_returns {σ : State VestingWallet []} (h : ReleasableOk σ) :
    ∃ v, bodySt (call_part% 1 releasableCall) (call_part% 2 releasableCall) σ = .ok (σ.push (t := u) v) ∧
      v.1 = vested σ (low64 σ.tx.timestamp).1 - (rd σ.storage "_released").1 := by
  obtain ⟨v, hv, hv'⟩ := releasableM_some h
  exact ⟨v, by rw [releasable_run, hv]; rfl, hv'⟩

/-- Elsewhere it reverts. -/
theorem releasable_reverts {σ : State VestingWallet []} (h : ¬ ReleasableOk σ) :
    bodySt (call_part% 1 releasableCall) (call_part% 2 releasableCall) σ = .error .revert := by
  rw [releasable_run, releasableM_none h]; rfl

/-! ## The clauses, read -/

theorem holds_eq' {C : Contract} (σ : State C Γ) {p : PrimTy} {a b : Tm C Γ (.val p)}
    (h : (a.agreeB && b.agreeB) = true) : holds σ (.eq a b) ↔ a.eval σ = b.eval σ := by
  simp only [Bool.and_eq_true] at h
  exact holds_eq_of_agree h.1 h.2 σ

theorem eval_binop {C : Contract} (σ : State C Γ) (op : BinOp) (h : op.accepts .uint = true)
    (a b : Tm C Γ (.val .uint)) : (Tm.app2 (.binop op h) a b).eval σ =
      (a.eval σ).bind fun x => (b.eval σ).bind fun y => op.evalT h x y := by
  show (a.eval σ).bind (fun x => _) = _
  congr 1
  funext x
  exact CloseS.binopT_uint op h x _

/-- A comparison in a clause: both sides return, in order. -/
def Cmp (R : Int → Int → Prop) (a b : Option W) : Prop := ∃ x y, a = some x ∧ b = some y ∧ R x.1 y.1
abbrev Le := Cmp (· ≤ ·)
abbrev Lt := Cmp (· < ·)

theorem cmp_some {R : Int → Int → Prop} {x y : W} : Cmp R (some x) (some y) ↔ R x.1 y.1 :=
  ⟨fun ⟨_, _, h1, h2, h⟩ => by cases h1; cases h2; exact h, fun h => ⟨_, _, rfl, rfl, h⟩⟩
theorem le_some {x y : W} : Le (some x) (some y) ↔ x.1 ≤ y.1 := cmp_some
theorem lt_some {x y : W} : Lt (some x) (some y) ↔ x.1 < y.1 := cmp_some

theorem cmp_iff {R : Int → Int → Prop} [∀ m n, Decidable (R m n)] {a b : Option W} :
    (a.bind fun x => b.bind fun y => some (decide (R x.1 y.1))) = some true ↔ Cmp R a b := by
  simp only [Option.bind_eq_some_iff, Option.some.injEq, decide_eq_true_eq, Cmp]
  exact ⟨fun ⟨x, h1, y, h2, h⟩ => ⟨x, y, h1, h2, h⟩, fun ⟨x, y, h1, h2, h⟩ => ⟨x, h1, y, h2, h⟩⟩

theorem holds_cmp {C : Contract} {σ : State C Γ} {R : Int → Int → Prop} [∀ m n, Decidable (R m n)]
    {e : Tm C Γ (.val .bool)} {a b : Option W}
    (he : e.eval σ = a.bind fun x => b.bind fun y => some (decide (R x.1 y.1)))
    (hab : (e.agreeB && true) = true) :
    holds σ (.eq e (.app0 (.lit (true : Bool)))) ↔ Cmp R a b := by
  rw [holds_eq' σ hab, he]; exact cmp_iff

theorem eval_find (σ : State VestingWallet Γ) (n h) :
    (Tm.app2 .find (.app0 .storage) (.app0 (.root n h)) : Tm VestingWallet Γ (.val .uint)).eval σ =
      some (rd σ.storage n h) := rfl
theorem eval_old (σ : State VestingWallet Γ) (i n h) :
    (Tm.app2 .find (.pvS i) (.app0 (.root n h)) : Tm VestingWallet Γ (.val .uint)).eval σ =
      some (rd (TEnv.get i σ.env) n h) := rfl
theorem eval_self {C : Contract} (σ : State C Γ) :
    (Tm.app0 (.env .selfBalance) : Tm C Γ (.val .uint)).eval σ = some σ.selfBalance := rfl
theorem eval_time {C : Contract} (σ : State C Γ) :
    (Tm.app0 (.env .timestamp) : Tm C Γ (.val .uint)).eval σ = some σ.tx.timestamp := rfl
theorem lit_val (n h) : (PrimTy.ofLit .uint n h : W).1 = n := rfl
theorem add_eval (h) (a b : W) : BinOp.add.evalT (p := .uint) h a b = toW (a.1 + b.1) := rfl
theorem sub_eval (h) (a b : W) : BinOp.sub.evalT (p := .uint) h a b = toW (a.1 - b.1) := rfl
theorem mul_eval (h) (a b : W) : BinOp.mul.evalT (p := .uint) h a b = toW (a.1 * b.1) := rfl
theorem div_eval (h) (a b : W) : BinOp.div.evalT (p := .uint) h a b =
    if b.1 = 0 then none else toW (Int.tdiv a.1 b.1) := by
  show Option.bind (if _ then _ else _) _ = _
  split <;> rfl

theorem some_val {a b : W} : (some a = some b) ↔ a.1 = b.1 :=
  ⟨fun h => congrArg Subtype.val (Option.some.inj h), fun h => congrArg some (Subtype.ext h)⟩

/-- The `requires` of the schedule, as its clause reads. -/
theorem requires_schedule {A t S D : W} :
    (¬(¬Lt (some t) (some S) ∧ ¬(Le (some D) (toW (MAX - S.1)) ∧
      ¬(¬Lt (some D) (toW (t.1 - S.1)) ∧ ¬(¬some D = some (PrimTy.ofLit .uint 0 (by decide) : W) ∧
        ¬(¬some t = some S ∧
        ¬Le (some A) ((toW (t.1 - S.1)).bind fun y =>
          if y.1 = 0 then none else toW (Int.tdiv MAX y.1))))))) ↔
      ScheduleOk A.1 t.1 S.1 D.1) := by
  have ht := CloseS.uintRange t
  have hS := CloseS.uintRange S
  unfold ScheduleOk
  rw [lt_some, some_val, some_val, lit_val]
  by_cases h1 : t.1 < S.1
  · simp only [h1, not_true, false_and, not_false_eq_true, true_or]
  obtain ⟨x, hx, hx'⟩ := @toW_some (t.1 - S.1) (by omega) (by omega)
  obtain ⟨y, hy, hy'⟩ := @toW_some (MAX - S.1) (by omega) (by omega)
  rw [hx, hy, Option.bind_some, le_some, lt_some, ← hx', ← hy']
  by_cases h2 : t.1 = S.1
  · omega
  · obtain ⟨z, hz, hz'⟩ := @toW_some (MAX / x.1) (Int.ediv_nonneg (by decide) (by omega))
      (Int.ediv_le_self _ (by decide))
    rw [if_neg (by omega), Int.tdiv_eq_ediv_of_nonneg (by decide), hz, le_some, ← hz']
    omega

/-- The `requires` of `vestedAmount`, as its clause reads: `b` is the balance. -/
theorem requires_iff {R b t S D : W} :
    (Le (some R) (toW (MAX - b.1)) ∧
      ¬(¬Lt (some t) (some S) ∧ ¬(Le (some D) (toW (MAX - S.1)) ∧
      ¬(¬Lt (some D) (toW (t.1 - S.1)) ∧ ¬(¬some D = some (PrimTy.ofLit .uint 0 (by decide) : W) ∧
        ¬(¬some t = some S ∧
        ¬Le (toW (b.1 + R.1)) ((toW (t.1 - S.1)).bind fun y =>
          if y.1 = 0 then none else toW (Int.tdiv MAX y.1))))))) ↔
      R.1 ≤ MAX - b.1 ∧ ScheduleOk (b.1 + R.1) t.1 S.1 D.1) := by
  have hb := CloseS.uintRange b
  have hR := CloseS.uintRange R
  obtain ⟨m, hm, hm'⟩ := @toW_some (MAX - b.1) (by omega) (by omega)
  rw [hm, le_some, hm']
  refine and_congr_right fun h => ?_
  obtain ⟨A, hA, hA'⟩ := @toW_some (b.1 + R.1) (by omega) (by omega)
  rw [hA, ← hA']
  exact requires_schedule

/-- The phases of the schedule, as the `ensures` read. -/
theorem ensures_of {A t S D v : W} (h : ScheduleOk A.1 t.1 S.1 D.1)
    (hv : v.1 = schedule A.1 t.1 S.1 D.1) :
    (Lt (some t) (some S) → some v = some (PrimTy.ofLit .uint 0 (by decide) : W)) ∧
    (Le (some S) (some t) → Lt (some D) (toW (t.1 - S.1)) → some v = some A) ∧
    (Le (some S) (some t) → Le (toW (t.1 - S.1)) (some D) →
      some v = ((toW (t.1 - S.1)).bind fun y => toW (A.1 * y.1)).bind fun y =>
        if D.1 = 0 then none else toW (Int.tdiv y.1 D.1)) := by
  have ht := CloseS.uintRange t
  have hS := CloseS.uintRange S
  have hD := CloseS.uintRange D
  refine ⟨fun h1 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · rw [some_val, hv, schedule, if_pos (lt_some.1 h1)]; rfl
  · have h1 := le_some.1 h1
    obtain ⟨x, hx, hx'⟩ := @toW_some (t.1 - S.1) (by omega) (by omega)
    rw [hx, lt_some] at h2
    rw [some_val, hv, schedule, if_neg (by omega), if_pos (by omega)]
  · have h1 := le_some.1 h1
    obtain ⟨x, hx, hx'⟩ := @toW_some (t.1 - S.1) (by omega) (by omega)
    rw [hx, le_some] at h2
    obtain ⟨w, hw, hw'⟩ := scheduleM_some h
    obtain ⟨e, he, he'⟩ := @toW_some (S.1 + D.1) (by omega) (by unfold ScheduleOk at h; omega)
    rw [Subtype.ext (hv.trans hw'.symm), ← hw, scheduleM, if_neg (by omega), he, Option.bind_some,
      if_neg (by omega), Option.bind_assoc]

/-- The pro-rata amount, as the clauses write it. -/
def proRata (b R t S D : W) : Option W :=
  ((toW (b.1 + R.1)).bind fun x => (toW (t.1 - S.1)).bind fun y =>
    toW (x.1 * y.1)).bind fun x => if D.1 = 0 then none else toW (Int.tdiv x.1 D.1)

/-- `releasable`'s last two `requires`, by phase: vested is at least released. -/
theorem released_iff {R b t S D : W} (h : R.1 ≤ MAX - b.1 ∧ ScheduleOk (b.1 + R.1) t.1 S.1 D.1) :
    ((Lt (some t) (some S) → some R = some (PrimTy.ofLit .uint 0 (by decide) : W)) ∧
    (Le (some S) (some t) → Le (toW (t.1 - S.1)) (some D) → Le (some R) (proRata b R t S D))) ↔
      R.1 ≤ schedule (b.1 + R.1) t.1 S.1 D.1 := by
  have hb := CloseS.uintRange b
  have hR := CloseS.uintRange R
  have ht := CloseS.uintRange t
  have hS := CloseS.uintRange S
  obtain ⟨A, hA, hA'⟩ := @toW_some (b.1 + R.1) (by omega) (by omega)
  have hs := h.2
  rw [← hA'] at hs
  rw [proRata, hA, ← hA']
  obtain ⟨w, -, hw⟩ := scheduleM_some hs
  obtain ⟨e1, -, e3⟩ := ensures_of hs hw
  rw [Option.bind_some, ← hw]
  by_cases h1 : t.1 < S.1
  · have e1 : w.1 = 0 := some_val.1 (e1 (lt_some.2 h1))
    refine ⟨fun h => ?_, fun h => ⟨fun _ => some_val.2 ?_, fun h' => absurd (le_some.1 h') (by omega)⟩⟩
    · have := some_val.1 (h.1 (lt_some.2 h1)); rw [lit_val] at this; omega
    · rw [lit_val]; omega
  obtain ⟨x, hx, hx'⟩ := @toW_some (t.1 - S.1) (by omega) (by omega)
  by_cases h2 : x.1 ≤ D.1
  · rw [← e3 (le_some.2 (by omega)) (hx ▸ le_some.2 h2), hx]
    simp only [lt_some, le_some, h1, h2, Int.not_lt.1 h1, true_implies, false_implies, true_and]
  · rw [hx]
    simp only [lt_some, le_some, h1, h2, false_implies, implies_true, true_iff, true_and]
    rw [hw, schedule, if_neg h1, if_pos (by omega)]
    omega

/-- The phases of what is released and releasable, as the `ensures` read. -/
theorem releasable_phases {R b t S D v : W}
    (h : R.1 ≤ MAX - b.1 ∧ ScheduleOk (b.1 + R.1) t.1 S.1 D.1)
    (hv : v.1 = schedule (b.1 + R.1) t.1 S.1 D.1 - R.1) :
    (Lt (some t) (some S) → toW (v.1 + R.1) = some (PrimTy.ofLit .uint 0 (by decide) : W)) ∧
    (Le (some S) (some t) → Lt (some D) (toW (t.1 - S.1)) → some v = some b) ∧
    (Le (some S) (some t) → Le (toW (t.1 - S.1)) (some D) → toW (v.1 + R.1) =
      proRata b R t S D) := by
  have hb := CloseS.uintRange b
  have hR := CloseS.uintRange R
  obtain ⟨A, hA, hA'⟩ := @toW_some (b.1 + R.1) (by omega) (by omega)
  have hs := h.2
  rw [← hA'] at hs hv
  rw [proRata, hA]
  obtain ⟨w, -, hw⟩ := scheduleM_some hs
  obtain ⟨e1, e2, e3⟩ := ensures_of hs hw
  rw [Option.bind_some, show toW (v.1 + R.1) = some w from toW_eq.2 (by omega)]
  exact ⟨e1, fun h1 h2 => some_val.2 (by have := some_val.1 (e2 h1 h2); omega), e3⟩

macro "read_clauses" : tactic => `(tactic| (
  simp only [CloseS.holds_not, CloseS.holds_and, CloseS.holds_imp]
  repeat rw [holds_cmp (R := (· ≤ ·)) (eval_binop _ .le _ _ _) rfl]
  repeat rw [holds_cmp (R := (· < ·)) (eval_binop _ .lt _ _ _) rfl]
  repeat rw [holds_eq' _ rfl]
  simp only [eval_binop, eval_find, eval_old, Tm.eval_lit, Tm.eval_pvV, eval_self, eval_time, Option.bind_some,
    add_eval, div_eval, sub_eval, mul_eval, lit_val]))
/-- **`vestedAmount(se1)` returns exactly where** balance plus released is a
`uint256` and the schedule returns: before the start, or where the end is a
`uint256` and either past or both the duration is not zero and the product
is a `uint256`.  It then returns the schedule and keeps storage and ledger;
elsewhere it reverts. -/
theorem vestedAmount_total :
    TotalSpec (call_part% 1 vestedCall) (call_part% 2 vestedCall)
      cdlIn![uint se1]{
        _released <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - selfBalance ∧
        (se1 < _start ∨
        _duration <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - _start ∧
          (_duration < se1 - _start ∨ ¬ _duration = 0 ∧ (se1 = _start ∨ selfBalance + _released <=
            115792089237316195423570985008687907853269984665640564039457584007913129639935 / (se1 - _start)))) }
      cdlIn![uint se1, old, oldNet, uint se2]{
        (se1 < _start → se2 = 0) ∧
        (_start <= se1 → _duration < se1 - _start → se2 = selfBalance + _released) ∧
        (_start <= se1 → se1 - _start <= _duration →
          se2 = (selfBalance + _released) * (se1 - _start) / _duration) }
      cdlIn![uint se1, old, oldNet, uint se2]{
        find(storage, _released) = find(old, _released) ∧
        find(storage, _beneficiary) = find(old, _beneficiary) ∧
        find(storage, _start) = find(old, _start) ∧
        find(storage, _duration) = find(old, _duration) ∧
        (∀ uint k; net(k) = net(oldNet, k)) } := by
  refine total_of_run (P := fun σ => VestedOk σ σ.env.1.1) vested_run (fun σ => ?_)
    (fun σ => vestedM_none) (fun σ h => ?_)
  · read_clauses
    exact requires_iff
  obtain ⟨v, hv, hv'⟩ := vestedM_some h
  refine ⟨v, hv, ?_⟩
  obtain ⟨A, hA, hA'⟩ := @toW_some (σ.selfBalance.1 + (rd σ.storage "_released").1)
    (by have := CloseS.uintRange (rd σ.storage "_released"); have := CloseS.uintRange σ.selfBalance; omega)
    (by have := h.1; omega)
  have h2 := h.2
  rw [vested, ← hA'] at hv'
  rw [← hA'] at h2
  have he := ensures_of h2 hv'
  read_clauses
  refine ⟨?_, rfl, rfl, rfl, rfl, fun k => (holds_eq' _ rfl).2 (congrArg some (decide_eq_true rfl))⟩
  change (_ → _) ∧ (_ → _ → _ = toW (σ.selfBalance.1 + (rd σ.storage "_released").1)) ∧
    (_ → _ → _ = ((toW (σ.selfBalance.1 + (rd σ.storage "_released").1)).bind _).bind _)
  rw [hA]
  exact he

/-- `uint64(t)` as checked clause arithmetic, which cannot overflow. -/
theorem low64_eq (t : W) : some (low64 t) =
    (((if (18446744073709551616 : Int) = 0 then none else toW (Int.tdiv t.1 18446744073709551616)).bind
      fun q => toW (q.1 * 18446744073709551616)).bind fun y => toW (t.1 - y.1)) := by
  have ht := CloseS.uintRange t
  rw [if_neg (by decide), Int.tdiv_eq_ediv_of_nonneg ht.1]
  obtain ⟨q, hq, hq'⟩ := @toW_some (t.1 / 18446744073709551616) (by omega) (by omega)
  obtain ⟨y, hy, hy'⟩ := @toW_some (q.1 * 18446744073709551616) (by omega) (by omega)
  rw [hq, Option.bind_some, hy, Option.bind_some]
  exact (toW_eq.2 (show t.1 % 18446744073709551616 = t.1 - y.1 by omega)).symm

theorem holds_time {C : Contract} (σ : State C Γ) {x φ h1 h2 h3 h4 h5} :
    holds σ (.all x .uint (.imp (.eq (.pvV .here) (.app2 (.binop .sub h1) (.app0 (.env .timestamp))
      (.app2 (.binop .mul h2) (.app2 (.binop .div h3) (.app0 (.env .timestamp))
        (.app0 (.lit (PrimTy.ofLit .uint 18446744073709551616 h4))))
        (.app0 (.lit (PrimTy.ofLit .uint 18446744073709551616 h5)))))) φ)) ↔
      holds (σ.push (t := u) (low64 σ.tx.timestamp)) φ := by
  show (∀ t : W, holds (σ.push (t := u) t) _) ↔ _
  have key : ∀ t : W, holds (σ.push (t := u) t) (.eq (.pvV .here) (.app2 (.binop .sub h1)
      (.app0 (.env .timestamp)) (.app2 (.binop .mul h2) (.app2 (.binop .div h3) (.app0 (.env .timestamp))
        (.app0 (.lit (PrimTy.ofLit .uint 18446744073709551616 h4))))
        (.app0 (.lit (PrimTy.ofLit .uint 18446744073709551616 h5)))))) ↔ t = low64 σ.tx.timestamp := by
    intro t
    rw [holds_eq' _ rfl]
    simp only [eval_binop, eval_time, Tm.eval_lit, Option.bind_some, sub_eval, mul_eval, div_eval, lit_val]
    show some t = _ ↔ _
    rw [show (σ.push (t := u) t).tx = σ.tx from rfl, ← low64_eq]
    exact Option.some_inj
  simp only [CloseS.holds_imp, key, forall_eq]

/-- **`releasable()` returns exactly where** `vestedAmount(uint64(block.timestamp))`
does and what is vested is at least what was released (the last two conjuncts, by
phase); it then returns the difference and keeps storage and ledger.  The clauses have no
cast and read no `%`, so `t` is bound to `uint64(block.timestamp)` by its quotient. -/
theorem releasable_total :
    TotalSpec (call_part% 1 releasableCall) (call_part% 2 releasableCall)
      cdlIn![]{
        (∀ uint t; t = block.timestamp - block.timestamp / 18446744073709551616 * 18446744073709551616 →
        (_released <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - selfBalance ∧
        (t < _start ∨
        _duration <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - _start ∧
          (_duration < t - _start ∨ ¬ _duration = 0 ∧ (t = _start ∨ selfBalance + _released <=
            115792089237316195423570985008687907853269984665640564039457584007913129639935 / (t - _start))))) ∧
        (t < _start → _released = 0) ∧
        (_start <= t → t - _start <= _duration →
          _released <= (selfBalance + _released) * (t - _start) / _duration)) }
      cdlIn![old, oldNet, uint se1]{
        (∀ uint t; t = block.timestamp - block.timestamp / 18446744073709551616 * 18446744073709551616 →
        (t < _start → se1 + _released = 0) ∧
        (_start <= t → _duration < t - _start → se1 = selfBalance) ∧
        (_start <= t → t - _start <= _duration →
          se1 + _released = (selfBalance + _released) * (t - _start) / _duration)) }
      cdlIn![old, oldNet, uint se1]{
        find(storage, _released) = find(old, _released) ∧
        find(storage, _beneficiary) = find(old, _beneficiary) ∧
        find(storage, _start) = find(old, _start) ∧
        find(storage, _duration) = find(old, _duration) ∧
        (∀ uint k; net(k) = net(oldNet, k)) } := by
  refine total_of_run (P := ReleasableOk) releasable_run (fun σ => ?_)
    (fun σ => releasableM_none) (fun σ h => ?_)
  · rw [holds_time]
    read_clauses
    refine Iff.trans ?_ (and_congr_right released_iff)
    exact and_congr_left fun _ => requires_iff
  · obtain ⟨v, hv, hv'⟩ := releasableM_some h
    refine ⟨v, hv, ?_⟩
    simp only [CloseS.holds_and]
    rw [holds_time]
    read_clauses
    refine ⟨?_, rfl, rfl, rfl, rfl, fun k => (holds_eq' _ rfl).2 (congrArg some (decide_eq_true rfl))⟩
    exact releasable_phases h.1 hv'

end Specs

/-! ## `release()` -/

/-- Where `release()` returns: `releasable()` does, and the beneficiary accepts
the difference.  The wallet always holds it (`releaseM_ok`), so funding is no condition. -/
def ReleaseOk (σ : State VestingWallet []) : Prop :=
  ReleasableOk σ ∧ ∀ m, releasableM σ = some m → RecipientAccepts σ (rd σ.storage "_beneficiary") m

theorem releaseM_ok {σ : State VestingWallet []} (h : ReleaseOk σ) :
    ∃ v m : W, v.1 = vested σ (low64 σ.tx.timestamp).1 ∧ m.1 = v.1 - (rd σ.storage "_released").1 ∧
      m.1 ≤ σ.selfBalance.1 ∧ releaseM σ =
        .ok ((σ.withStorage (setRel σ.storage v)).pay (rd σ.storage "_beneficiary") m.1) := by
  obtain ⟨m, hm, hm'⟩ := releasableM_some h.1
  obtain ⟨v, -, hv'⟩ := vestedM_some h.1.1
  have hb := CloseS.uintRange σ.selfBalance
  have hR := CloseS.uintRange (rd σ.storage "_released")
  have hs := (schedule_range (A := σ.selfBalance.1 + (rd σ.storage "_released").1)
    (t := (low64 σ.tx.timestamp).1) (S := (rd σ.storage "_start").1) (by omega)
    (CloseS.uintRange (rd σ.storage "_duration")).1).2
  have hs : vested σ (low64 σ.tx.timestamp).1 ≤ _ := hs
  refine ⟨v, m, hv', by omega, by omega, ?_⟩
  unfold releaseM
  rw [hm]
  show Except.bind (TRes.ofOpt (toW ((rd σ.storage "_released").1 + m.1))) _ = _
  rw [show toW ((rd σ.storage "_released").1 + m.1) = some v from toW_eq.2 (by omega)]
  exact if_pos ((canPay_iff ..).2 ⟨by omega, h.2 m hm⟩)

/-- `release()` reverts where `ReleaseOk` fails; `release_ok` is the other half. -/
theorem release_reverts {σ : State VestingWallet []} (h : ¬ ReleaseOk σ) :
    bodySt (call_part% 1 releaseCall) (call_part% 2 releaseCall) σ = .error .revert := by
  rw [release_run, releaseM]
  cases hm : releasableM σ with
  | none => rfl
  | some m =>
    show Except.bind (TRes.ofOpt (toW ((rd σ.storage "_released").1 + m.1))) _ = _
    cases toW ((rd σ.storage "_released").1 + m.1) with
    | none => rfl
    | some v =>
      refine if_neg fun hp => h ⟨Classical.byContradiction fun hn => ?_, fun m' hm' => ?_⟩
      · rw [releasableM_none hn] at hm; cases hm
      · cases hm.symm.trans hm'; exact ((canPay_iff ..).1 hp).2

/-- What `release()` does: `_released` becomes the vested amount `v`, the other
variables stay; a beneficiary other than the wallet is paid `v - _released`, and for the
wallet itself balance and ledger stay. -/
theorem release_ok {σ : State VestingWallet []} (h : ReleaseOk σ) :
    ∃ k, bodySt (call_part% 1 releaseCall) (call_part% 2 releaseCall) σ = .ok (glob σ k) ∧
      (rd k.1 "_released").1 = vested σ (low64 σ.tx.timestamp).1 ∧
      rd k.1 "_beneficiary" = rd σ.storage "_beneficiary" ∧
      rd k.1 "_start" = rd σ.storage "_start" ∧
      rd k.1 "_duration" = rd σ.storage "_duration" ∧
      ((rd σ.storage "_beneficiary").1 = σ.tx.selfAddress.1 →
        k.2.2 = σ.selfBalance ∧ k.2.1 = σ.net) ∧
      ((rd σ.storage "_beneficiary").1 ≠ σ.tx.selfAddress.1 →
        let paid := vested σ (low64 σ.tx.timestamp).1 - (rd σ.storage "_released").1
        k.2.2.1 = σ.selfBalance.1 - paid ∧ ∀ a, (lookupBy a k.2.1).getD 0 =
          (lookupBy a σ.net).getD 0 - if a = rd σ.storage "_beneficiary" then paid else 0) := by
  obtain ⟨v, m, hv, hm, hle, hr⟩ := releaseM_ok h
  refine ⟨(_, _, _), (release_run σ).trans hr, ?_, ?_, ?_, ?_, fun e => ⟨if_pos e, if_pos e⟩, fun e => ⟨?_, fun a => ?_⟩⟩
  · rw [← hv]
    exact congrArg (fun x : SVal (.prim .uint) => (SVal.view x : W).1) (SFields.get_set_same σ.storage _ (.prim v))
  iterate 3 exact congrArg SVal.view (SFields.get_set_ne σ.storage _ _ (by decide) _)
  · have hb := CloseS.uintRange σ.selfBalance
    have := CloseS.uintRange m
    refine (congrArg Subtype.val (if_neg e)).trans ?_
    show (uintOfNat (σ.selfBalance.1 - m.1).toNat).1 = _
    rw [uintOfNat_val (by omega), ← hv, ← hm]
    omega
  · refine (congrArg (fun L => (lookupBy a L).getD 0) (if_neg e)).trans ?_
    refine (congrArg (Option.getD · (0 : Int)) (Close.lookupBy_setBy_int a _ _ _)).trans ?_
    by_cases hk : a = rd σ.storage "_beneficiary"
    · rw [if_pos hk, if_pos hk, hk, ← hv, ← hm]; rfl
    · rw [if_neg hk, if_neg hk, Int.sub_zero]; rfl

/-! ## Control: zero duration at the start -/

/-- With a zero duration, `vestedAmount` at the start time reverts. -/
theorem zero_duration_reverts {σ : State VestingWallet [u]}
    (hS : σ.env.1.1 = (rd σ.storage "_start").1) (hD : (rd σ.storage "_duration").1 = 0) :
    bodySt (call_part% 1 vestedCall) (call_part% 2 vestedCall) σ = .error .revert := by
  refine vestedAmount_reverts ?_
  unfold VestedOk ScheduleOk; omega

/-- The initial storage with `_start` set to `7` (`_duration` is zero), the argument
`7`: a typed state, not one the constructor leaves (it has no beneficiary). -/
def atStart : State VestingWallet [u] :=
  (State.ofStorage (SFields.set (T := .prim .uint) (Storage.init VestingWallet) (f := "_start") rfl
    (.prim (PrimTy.ofLit .uint 7 (by decide) : W)))).push (t := u) (PrimTy.ofLit .uint 7 (by decide) : W)

/-- `vestedAmount(7)` does not return there. -/
theorem atStart_reverts :
    bodySt (call_part% 1 vestedCall) (call_part% 2 vestedCall) atStart = .error .revert :=
  zero_duration_reverts rfl rfl

/-- Before the start `vestedAmount` returns, whatever the duration, if balance plus released fits. -/
theorem beforeStart_returns {σ : State VestingWallet [u]}
    (hA : (rd σ.storage "_released").1 ≤ MAX - σ.selfBalance.1)
    (hS : σ.env.1.1 < (rd σ.storage "_start").1) :
    ∃ v, bodySt (call_part% 1 vestedCall) (call_part% 2 vestedCall) σ = .ok (σ.push (t := u) v) ∧ v.1 = 0 := by
  obtain ⟨v, h, hv⟩ := vestedAmount_returns ⟨hA, .inl hS⟩
  exact ⟨v, h, hv.trans (if_pos hS)⟩

/-! ## The port's three obligations -/

theorem holds_box {Γ Γ₁ Γ₀ : Ctx} {σ : State VestingWallet Γ} {P : Prog VestingWallet Γ Γ₁} {α : Type}
    {κ : Frames VestingWallet Γ₁ Γ₀}
    {φ : Fml VestingWallet Γ₀} {m : Option α} {f : α → State VestingWallet Γ₀}
    (h : (Prog.runSt σ P).bind (Frames.runSt · κ) = (TRes.ofOpt m).map f)
    (hp : ∀ v, m = some v → holds (f v) φ) :
    holds σ (.modal .box P κ φ) := by
  rw [holds_modal_iff, h]
  cases m with
  | none => exact ⟨trivial, nofun⟩
  | some v => exact ⟨hp v rfl, nofun⟩

/-- The phases as the port's clauses read them, with the end `_start + _duration`:
where that sum is no `uint256` the last two are vacuous. -/
theorem port_phases {R b t S D w : W} {g}
    (h : R.1 ≤ MAX - b.1 ∧ ScheduleOk (b.1 + R.1) t.1 S.1 D.1)
    (hw : w.1 = schedule (b.1 + R.1) t.1 S.1 D.1) :
    (Lt (some t) (some S) → some w = some (PrimTy.ofLit .uint 0 (by decide) : W)) ∧
    (((toW (S.1 + D.1)).bind fun y => BinOp.evalT .gt (p := .uint) g t y) = some true →
      some w = toW (b.1 + R.1)) ∧
    (Le (some S) (some t) ∧ Le (some t) (toW (S.1 + D.1)) → some w =
      proRata b R t S D) := by
  have hb := CloseS.uintRange b
  have hR := CloseS.uintRange R
  have ht := CloseS.uintRange t
  have hS := CloseS.uintRange S
  have hD := CloseS.uintRange D
  obtain ⟨A, hA, hA'⟩ := @toW_some (b.1 + R.1) (by omega) (by omega)
  have hs := h.2
  rw [← hA'] at hs hw
  obtain ⟨e1, e2, e3⟩ := ensures_of hs hw
  rw [proRata, hA, Option.bind_some]
  refine ⟨e1, fun h1 => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · obtain ⟨y, hy, hy'⟩ := Option.bind_eq_some_iff.1 h1
    have hy := toW_eq.1 hy
    have hy' : t.1 > y.1 := of_decide_eq_true (Option.some.inj hy')
    obtain ⟨x, hx, hx'⟩ := @toW_some (t.1 - S.1) (by omega) (by omega)
    exact e2 (le_some.2 (by omega)) (hx ▸ lt_some.2 (by omega))
  · obtain ⟨_, y, h3, hy, h4⟩ := h2
    cases h3
    have hy := toW_eq.1 hy
    have := le_some.1 h1
    obtain ⟨x, hx, hx'⟩ := @toW_some (t.1 - S.1) (by omega) (by omega)
    exact e3 h1 (hx ▸ le_some.2 (by omega))

theorem low64_small {t : W} (h : t.1 ≤ 18446744073709551615) : low64 t = t :=
  Subtype.ext (Int.emod_eq_of_lt (CloseS.uintRange t).1 (by omega))

/-- Validity only (`⊨ᶠ`); the derivation is `vestedAmount_proved`. -/
theorem vestedAmount_valid : ⊨ᶠ vestedAmount_obligation := by
  intro σ
  show ∀ t : W, _ → _
  intro t _
  refine holds_box (m := vestedM σ t) (f := fun v => ((σ.push (t := u) t).push (t := u) v).push (t := u) v) ?_ fun v hv => ?_
  · rw [cons_ok (τ := (σ.push (t := u) t).push (t := u) (PrimTy.dflt .uint)) rfl, Prog.runSt_cons,
      call_val (ps := [u]) (m := vestedM σ t) (a := (t, ())) ?_ ?_]
    · cases vestedM σ t <;> rfl
    · rfl
    · exact vested_run (((σ.push (t := u) t).push (t := u) (PrimTy.dflt .uint)).withEnv (Δ := [u]) (t, ()))
  · have h : VestedOk σ t.1 := Classical.byContradiction fun h => by
      rw [vestedM_none h] at hv; cases hv
    obtain ⟨w, hw, hw'⟩ := vestedM_some h
    cases hv.symm.trans hw
    read_clauses
    exact port_phases h hw'

/-- Validity only (`⊨ᶠ`), not a derivation. -/
theorem releasable_valid : ⊨ᶠ releasable_obligation := by
  intro σ hpre
  refine holds_box (m := releasableM σ) (f := fun v => (σ.push (t := u) v).push (t := u) v) ?_ fun v hv => ?_
  · rw [cons_ok (τ := σ.push (t := u) (PrimTy.dflt .uint)) rfl, Prog.runSt_cons,
      call_val (ps := []) (m := releasableM σ) (a := ()) ?_ ?_]
    · cases releasableM σ <;> rfl
    · rfl
    · exact releasable_run ((σ.push (t := u) (PrimTy.dflt .uint)).withEnv (Δ := []) ())
  · have h : ReleasableOk σ := Classical.byContradiction fun h => by
      rw [releasableM_none h] at hv; cases hv
    obtain ⟨w, hw, hw'⟩ := releasableM_some h
    cases hv.symm.trans hw
    have ht : σ.tx.timestamp.1 ≤ 18446744073709551615 := le_some.1 ((holds_cmp (eval_binop ..) rfl).1 hpre.2.2.2.2)
    rw [ReleasableOk, low64_small ht] at h
    rw [low64_small ht] at hw'
    obtain ⟨x, -, hx⟩ := vestedM_some h.1
    obtain ⟨e1, e2, e3⟩ := port_phases h.1 hx
    have hx' : toW (v.1 + (rd σ.storage "_released").1) = some x := toW_eq.2 (by omega)
    read_clauses
    rw [← hx'] at e1 e2 e3
    refine ⟨e1, fun h1 => some_val.2 ?_, e3⟩
    have := toW_eq.1 (hx'.symm.trans (e2 h1)).symm
    show v.1 = σ.selfBalance.1
    omega

/-- Validity only (`⊨ᶠ`), not a derivation. -/
theorem release_valid : ⊨ᶠ release_obligation := by
  intro σ hpre
  have ht : σ.tx.timestamp.1 ≤ 18446744073709551615 := le_some.1 ((holds_cmp (eval_binop ..) rfl).1 hpre.2.2.2.2.2)
  refine Upd.afterT_intro (fun _ => trivial) fun g σ' h' => ?_
  cases h'.eq (σ'' := State.withOlds [] σ.net σ.storage σ) (g' := σ.globG)
    ⟨rfl, rfl, fun i => by cases i with
      | here => rfl
      | there i => cases i with
        | here => rfl
        | there i => cases i⟩
  change holds (State.withOlds [] σ.net σ.storage σ) (.modal .box _ _ _)
  refine (holds_modal_iff ..).2 ?_
  by_cases h : ReleaseOk σ
  · obtain ⟨k, hk, h1, h2, h3, h4, h5, h6⟩ := release_ok h
    rw [Prog.runSt_single, call_run (rs := []) (ps := []) (Γf := [u, u]) (a := ()) (m := some ())
      (k := fun _ => k) (e := fun _ => ()) ?_ ?_]
    rotate_left
    · rfl
    · exact hk
    refine ⟨?_, nofun⟩
    show holds (glob (State.withOlds [] σ.net σ.storage σ) k) _
    have p := port_phases (g := rfl) (w := rd k.1 "_released") h.1.1 h1
    have hR := CloseS.uintRange (rd σ.storage "_released")
    have hk := CloseS.uintRange (rd k.1 "_released")
    have hge := h.1.2
    rw [← h1] at hge h6
    rw [low64_small ht, ← h3, ← h4] at p
    rw [← h2] at h5 h6
    have hs {P : Prop} (hb : ¬ some (rd k.1 "_beneficiary") = some σ.tx.selfAddress)
        (q : (rd k.1 "_beneficiary").1 ≠ σ.tx.selfAddress.1 → P) : P := q (mt some_val.2 hb)
    obtain ⟨m, hm, hm'⟩ := @toW_some ((rd k.1 "_released").1 - (rd σ.storage "_released").1) (by omega) (by omega)
    read_clauses
    refine ⟨congrArg some (decide_eq_true hge), p.1, fun ⟨hb, hl⟩ => some_val.2 ?_, fun ⟨⟨hb, h7⟩, h8⟩ => ?_,
      fun hb => ?_, fun hb => ?_⟩
    · have := toW_eq.1 (p.2.1 hl).symm
      have := (hs hb h6).1
      show k.2.2.1 = 0
      omega
    · refine (p.2.2 ⟨h7, h8⟩).trans ?_
      have := (hs hb h6).1
      rw [proRata, show σ.selfBalance.1 + (rd σ.storage "_released").1 = k.2.2.1 + (rd k.1 "_released").1 by omega]
      rfl
    · rw [Tm.eval_app2, Tm.eval_app2 _ (.zbin .sub _), Tm.eval_app1 _ .toInt, eval_binop]
      simp only [eval_find, eval_old, Option.bind_some, sub_eval]
      erw [hm]
      refine congrArg some (decide_eq_true ?_)
      show (lookupBy (rd k.1 "_beneficiary") k.2.1).getD 0 =
        (lookupBy (rd σ.storage "_beneficiary") σ.net).getD 0 - m.1
      rw [(hs hb h6).2, if_pos rfl, h2, hm']
    · refine congrArg some (decide_eq_true ?_)
      show (lookupBy (rd k.1 "_beneficiary") k.2.1).getD 0 =
        (lookupBy (rd σ.storage "_beneficiary") σ.net).getD 0
      rw [(h5 (some_val.1 hb)).2, h2]
  · have hr := release_reverts h
    rw [Prog.runSt_single, call_run (rs := []) (ps := []) (Γf := [u, u]) (a := ()) (m := none (α := Unit))
      (k := fun _ => (σ.storage, σ.net, σ.selfBalance)) (e := fun _ => ()) ?_ ?_]
    · exact ⟨trivial, nofun⟩
    · rfl
    · exact hr

/-! ## `vestedAmount` derived

`sol_prove` leaves two sequents: before the start, and after the end.  Each is an
own theorem, its updates run by the lemmas below, so each has its own budget. -/

section
variable {C : Contract} {Γ Δ : Ctx} {σ : State C Γ}

theorem box_to {U : Upd C Γ Δ} {g : GlobT C σ.H} {τ : State C Δ} (hL : U.Lands σ g τ) {φ : Fml C Δ}
    (h : holds τ φ) : holds σ (.upd .box U φ) :=
  Upd.afterT_intro (fun _ => trivial) fun _ _ h' => h'.eq hL ▸ h

/-- An update that sets one value `r`, read in `σ`. -/
theorem box_val {p} {r : Tm C Γ (.val p)} {U : Upd C Γ Δ} {τ : p.Denote → State C Δ} {φ : Fml C Δ}
    (hg : U.globT σ = (r.eval σ).bind fun _ => some σ.globG)
    (hl : ∀ v, r.eval σ = some v → U.Lands σ σ.globG (τ v))
    (h : ∀ v, r.eval σ = some v → holds (τ v) φ) : holds σ (.upd .box U φ) := by
  cases hr : r.eval σ with
  | some v => exact box_to (hl v hr) (h v hr)
  | none =>
    refine Upd.afterT_intro (fun _ => trivial) fun g _ h' => ?_
    have := h'.1
    rw [hg, hr] at this; cases this

theorem box_decl {x p r} {φ : Fml C (.val p :: Γ)}
    (h : ∀ v : p.Denote, r.eval σ = some v → holds (σ.push (t := .val p) v) φ) :
    holds σ (.upd .box (Upd.nil.decl x (.val r)) φ) :=
  box_val rfl (fun v hr => Upd.lands_decl (Upd.lands_nil σ) x (t := .val p) (v := v) hr) h

theorem box_set {p i r} {φ : Fml C Γ}
    (h : ∀ v : p.Denote, r.eval σ = some v → holds (σ.setLocal (t := .val p) i v) φ) :
    holds σ (.upd .box (Upd.nil.snoc (.local i (.val r))) φ) :=
  box_val rfl (fun v hr => Upd.lands_snoc_local (Upd.lands_nil σ) i (t := .val p) (v := v) hr) h

theorem box_bind {m x p} {φ : Fml C (.val p :: Γ)} (h : ∀ v : p.Denote, holds (σ.push (t := .val p) v) φ) :
    holds σ (.bind m x (.val p) φ) := h
end
local macro "box_steps" : tactic => `(tactic| repeat first
  | refine box_decl fun _ h => ?_; cases h
  | refine box_set fun _ h => ?_; cases h
  | refine box_to (Upd.lands_pop_nil _ _) ?_
  | refine box_to (Upd.lands_drop_nil _ _) ?_
  | refine box_bind fun _ => ?_)

/-- What `sol_prove` leaves of `vestedAmount`, and the derivation from it. -/
def vestedAmount_leaves : (L₁ : Prop) ×' (L₂ : Prop) ×' (L₁ → L₂ → ⊢ vestedAmount_obligation) := by
  refine ⟨?a, ?b, fun l₁ l₂ => ?_⟩
  rotate_left 2
  sol_prove
  · sol_leaf_keep; exact l₁
  · sol_leaf_keep; exact l₂

theorem vestedAmount_before : vestedAmount_leaves.1 := by
  rintro ⟨s, H, hp, ⟨⟩, net, bal, tx⟩
  show ∀ t : W, _ → _
  intro t _
  let E {Δ : Ctx} (e : TEnv VestingWallet H Δ) : State VestingWallet Δ := ⟨s, H, hp, e, net, bal, tx⟩
  let R := rd s "_released"
  let S := rd s "_start"
  let o : W := PrimTy.dflt .uint
  box_steps
  refine box_set fun A hA => ?_
  change holds (E (Δ := U6) (A, R, o, t, o, t, ())) _
  box_steps
  change holds (E (Δ := .val .bool :: u :: u :: U8) (decide (t.1 < S.1), S, o, t, A, A, R, o, t, o, t, ())) _
  refine fun e₁ => ?_
  box_steps
  change holds (E (Δ := U3) (o, o, t, ())) _
  have hA : toW (bal.1 + R.1) = some A := hA
  have e₁ : some (decide (t.1 < S.1)) = some true := e₁
  have e₁ := of_decide_eq_true (Option.some.inj e₁)
  have hR := CloseS.uintRange R
  have hA' := CloseS.uintRange A
  have hA₂ := toW_eq.1 hA
  read_clauses
  exact port_phases (R := R) (b := bal) (t := t) (S := S) (w := o)
    ⟨by omega, .inl e₁⟩ (if_pos e₁).symm

theorem vestedAmount_after : vestedAmount_leaves.2.1 := by
  rintro ⟨s, H, hp, ⟨⟩, net, bal, tx⟩
  show ∀ t : W, _ → _
  intro t _
  let E {Δ : Ctx} (e : TEnv VestingWallet H Δ) : State VestingWallet Δ := ⟨s, H, hp, e, net, bal, tx⟩
  let R := rd s "_released"
  let S := rd s "_start"
  let D := rd s "_duration"
  let o : W := PrimTy.dflt .uint
  box_steps
  refine box_set fun A hA => ?_
  change holds (E (Δ := U6) (A, R, o, t, o, t, ())) _
  box_steps
  change holds (E (Δ := .val .bool :: u :: u :: U8) (decide (t.1 < S.1), S, o, t, A, A, R, o, t, o, t, ())) _
  refine fun e₁ => ?_
  box_steps
  refine box_set fun e he => ?_
  change holds (E (Δ := u :: .val .bool :: u :: u :: .val .bool :: u :: u :: U8)
    (e, _, S, D, decide (t.1 < S.1), S, o, t, A, A, R, o, t, o, t, ())) _
  box_steps
  refine fun e₂ => ?_
  box_steps
  change holds (E (Δ := U3) (A, A, t, ())) _
  have hA : toW (bal.1 + R.1) = some A := hA
  have he : toW (S.1 + D.1) = some e := he
  have e₁ : some (decide (t.1 < S.1)) = some false := e₁
  have e₂ : some (decide (t.1 > e.1)) = some true := e₂
  have e₁ := of_decide_eq_false (Option.some.inj e₁)
  have e₂ := of_decide_eq_true (Option.some.inj e₂)
  have hR := CloseS.uintRange R
  have hD := CloseS.uintRange D
  have hA' := CloseS.uintRange A
  have he' := CloseS.uintRange e
  have hA₂ := toW_eq.1 hA
  have he₂ := toW_eq.1 he
  read_clauses
  exact port_phases (R := R) (b := bal) (t := t) (S := S) (D := D) (w := A)
    ⟨by omega, .inr ⟨by omega, .inl (by omega)⟩⟩
    (by rw [schedule, if_neg e₁, if_pos (by omega)]; exact hA₂)

/-- **`vestedAmount`'s obligation, derived in the calculus.** -/
theorem vestedAmount_proved : ⊢ vestedAmount_obligation :=
  vestedAmount_leaves.2.2 vestedAmount_before vestedAmount_after

/-- info: 'Solidity.Examples.TotalSpecs.VestingWallet.schedule_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms schedule_returns
/-- info: 'Solidity.Examples.TotalSpecs.VestingWallet.schedule_reverts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms schedule_reverts
/-- info: 'Solidity.Examples.TotalSpecs.VestingWallet.vestedAmount_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms vestedAmount_returns
/-- info: 'Solidity.Examples.TotalSpecs.VestingWallet.vestedAmount_reverts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms vestedAmount_reverts
/-- info: 'Solidity.Examples.TotalSpecs.VestingWallet.releasable_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms releasable_returns
/-- info: 'Solidity.Examples.TotalSpecs.VestingWallet.releasable_reverts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms releasable_reverts
/-- info: 'Solidity.Examples.TotalSpecs.VestingWallet.atStart_reverts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms atStart_reverts
/-- info: 'Solidity.Examples.TotalSpecs.VestingWallet.vestedAmount_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms vestedAmount_total
/-- info: 'Solidity.Examples.TotalSpecs.VestingWallet.releasable_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms releasable_total
/-- info: 'Solidity.Examples.TotalSpecs.VestingWallet.release_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms release_ok
/-- info: 'Solidity.Examples.TotalSpecs.VestingWallet.release_reverts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms release_reverts
/-- info: 'Solidity.Examples.TotalSpecs.VestingWallet.vestedAmount_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms vestedAmount_valid
/-- info: 'Solidity.Examples.TotalSpecs.VestingWallet.releasable_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms releasable_valid
/-- info: 'Solidity.Examples.TotalSpecs.VestingWallet.release_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms release_valid
/-- info: 'Solidity.Examples.TotalSpecs.VestingWallet.vestedAmount_proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms vestedAmount_proved

end Solidity.Examples.TotalSpecs.VestingWallet
