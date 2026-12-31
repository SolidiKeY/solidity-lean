import Solidity.Examples.Benchmark.TokenExtensions.VestingWallet
import Solidity.Examples.TotalSpecs.Support

/-!
# Total specification of the linear vesting schedule

`end_` and `_vestingSchedule` of the `uint` port of OpenZeppelin's `VestingWallet`
(`Examples/Benchmark/TokenExtensions/VestingWallet.lean`).  With `s` the start, `d` the duration,
`a` the allocation and `t` the timestamp, the schedule returns exactly where `Returns s d a t`
holds, with the value `schedule s d a t`, and reverts elsewhere.

`sol_symex; sol_close` proves `end_total`.  On `_vestingSchedule` it exceeds the default heartbeats,
even one phase at a time, and `TotalSpec.ofValid'` does not cover a body with a branch or a call, so
`vestingSchedule_total` is proved on the typed run (`schedule_run`).
-/

namespace Solidity.Examples.TotalSpecs.VestingSchedule

open Solidity.Examples.Benchmark.TokenExtensions.VestingWallet
open scoped Scoped

local instance : InContract := ⟨VestingWallet⟩

variable {C : Contract} {Γ rs Γ' ps Γf : Ctx}

/-! ## `end_` -/

def endCall : Fml VestingWallet [] := dl!{ [ uint r = end_(); ] true }

/-- `requires _start <= type(uint).max - _duration; ensures \result == _start + _duration;`,
no state variable written, and a revert otherwise.  The bound is a subtraction, which cannot overflow. -/
theorem end_total :
    TotalSpec (call_part% 1 endCall) (call_part% 2 endCall)
      cdlIn![]{ _start <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - _duration }
      cdlIn![old, oldNet, uint result]{ result = find(old, _start) + find(old, _duration) }
      cdlIn![old, oldNet, uint result]{
        find(storage, _released) = find(old, _released) ∧ find(storage, _owner) = find(old, _owner) ∧
        find(storage, _start) = find(old, _start) ∧ find(storage, _duration) = find(old, _duration) } := by
  refine TotalSpec.ofValid' (args := call_part% 0 endCall) ?_ ?_ <;> (sol_symex; sol_close)

/-! ## The schedule on integers -/

/-- `type(uint).max`. -/
abbrev maxUint : Int :=
  115792089237316195423570985008687907853269984665640564039457584007913129639935

/-- Where the schedule returns: before the start always; from the start on the end must be a
`uint`, and strictly before the end the product too. -/
def Returns (s d a t : Int) : Prop :=
  t < s ∨ s + d ≤ maxUint ∧ (s + d ≤ t ∨ a * (t - s) ≤ maxUint)

/-- The vested amount in each phase. -/
def schedule (s d a t : Int) : Int :=
  if t < s then 0 else if s + d ≤ t then a else a * (t - s) / d

theorem schedule_nonneg {s d a t : Int} (hd : 0 ≤ d) (ha : 0 ≤ a) : 0 ≤ schedule s d a t := by
  unfold schedule
  split; · exact Int.le_refl 0
  split
  · exact ha
  · exact Int.ediv_nonneg (Int.mul_nonneg ha (by omega)) hd

/-- Never more than the allocation: `a * (t - s) / d <= a`. -/
theorem schedule_le {s d a t : Int} (ha : 0 ≤ a) : schedule s d a t ≤ a := by
  unfold schedule
  split; · exact ha
  split
  · exact Int.le_refl a
  · exact Int.ediv_le_of_le_mul (by omega)
      (Int.mul_le_mul_of_nonneg_left (by omega) ha)

/-- Monotone in the timestamp (at every `uint`-like duration and allocation, so in particular
where it returns). -/
theorem schedule_mono_time {s d a t t' : Int} (hd : 0 ≤ d) (ha : 0 ≤ a) (h : t ≤ t') :
    schedule s d a t ≤ schedule s d a t' := by
  by_cases h1 : t < s
  · rw [schedule, if_pos h1]; exact schedule_nonneg hd ha
  by_cases h2 : s + d ≤ t'
  · rw [show schedule s d a t' = a by rw [schedule, if_neg (by omega), if_pos h2]]
    exact schedule_le ha
  · rw [schedule, if_neg h1, if_neg (by omega), schedule, if_neg (by omega), if_neg h2]
    exact Int.ediv_le_ediv (by omega) (Int.mul_le_mul_of_nonneg_left (by omega) ha)

/-- Monotone in the allocation. -/
theorem schedule_mono_alloc {s d a a' t : Int} (h : a ≤ a') :
    schedule s d a t ≤ schedule s d a' t := by
  unfold schedule
  split; · exact Int.le_refl 0
  split
  · exact h
  · exact Int.ediv_le_ediv (by omega) (Int.mul_le_mul_of_nonneg_right h (by omega))

/-! ## The typed run -/

abbrev UInt := PrimTy.uint.Denote

theorem uint_le (x : UInt) : 0 ≤ x.1 ∧ x.1 ≤ maxUint :=
  ⟨(CloseS.uintRange x).1, Int.le_of_lt_add_one (CloseS.uintRange x).2⟩

theorem ofInt_some {n : Int} (h0 : 0 ≤ n) (h1 : n ≤ maxUint) :
    PrimTy.uint.ofInt? n = some (CloseS.uintOf n) ∧ (CloseS.uintOf n).1 = n :=
  have h : 0 ≤ n ∧ n < Semantics.uintBound := ⟨h0, Int.lt_add_one_of_le h1⟩
  ⟨by rw [CloseS.ofInt?_uint, if_pos h], CloseS.uintOf_val h⟩

theorem ofInt_none {n : Int} (h : maxUint < n) : PrimTy.uint.ofInt? n = none := by
  rw [CloseS.ofInt?_uint, if_neg fun h' => Int.not_le.2 h (Int.le_of_lt_add_one h'.2)]

/-- **The division never fails in the middle phase**: `p / d` returns, as `d` is not zero there and
the quotient is at most `p`. -/
theorem division_returns {s d t : Int} {p : UInt} (h : s ≤ t) (h' : t < s + d) :
    ∃ q : UInt, (BinOp.arithInt .div p.1 d).bind PrimTy.uint.ofInt? = some q ∧ q.1 = p.1 / d := by
  have hd : 0 < d := by omega
  have hp := uint_le p
  have hq := ofInt_some (Int.ediv_nonneg hp.1 (Int.le_of_lt hd))
    (Int.le_trans (Int.ediv_le_self d hp.1) hp.2)
  refine ⟨_, ?_, hq.2⟩
  simp only [BinOp.arithInt, if_neg (Int.ne_of_gt hd), Option.bind_some,
    Int.tdiv_eq_ediv_of_nonneg hp.1, hq.1]

/-- The word of a `uint` state variable. -/
def word (st : Storage VestingWallet) (n : Name)
    (h : VestingWallet.rootType n = some (.prim .uint)) : UInt :=
  ((st.find (SRef.ofRoot n h)).getD (SVal.dflt _)).view

abbrev startOf (st : Storage VestingWallet) : UInt := word st "_start" rfl
abbrev durationOf (st : Storage VestingWallet) : UInt := word st "_duration" rfl

theorem find_word (st : Storage VestingWallet) (n : Name)
    (h : VestingWallet.rootType n = some (.prim .uint)) :
    ((st.find (SRef.ofRoot n h)).bind fun v => some v.view) = some (word st n h) := by
  cases hv : st.find (SRef.ofRoot n h) with
  | none => exact absurd hv (Storage.find_ne_none_total st _ rfl)
  | some => rw [word, hv]; rfl

/-- A read of a `uint` state variable returns its word. -/
theorem read_eval (σ : State VestingWallet Γ) (n : Name)
    (h : VestingWallet.rootType n = some (.prim .uint)) :
    (Val.read (.root n h)).evalT σ = .ok (word σ.storage n h) := by
  refine Eq.trans ?_ (congrArg TRes.ofOpt (find_word σ.storage n h))
  show (TRes.ofOpt (σ.storage.find (SRef.ofRoot n h)) >>= fun v => pure v.view : TRes _) = _
  cases σ.storage.find (SRef.ofRoot n h) <;> rfl

/-- An operator that does not short-circuit. -/
theorem binop_eval {op : BinOp} {h : op.accepts .uint = true} (l r : Val C Γ .uint) (σ : State C Γ)
    (hs : op.shortCircuits = false) : (Val.binop op h rfl l r).evalT σ =
      l.evalT σ >>= fun x => r.evalT σ >>= fun y => TRes.ofOpt (op.evalT h x y) := by
  simp only [Val.evalT, BinOp.shortT_none hs]

/-- A call whose body changes only its own locals, run to the end or to the halt. -/
theorem call_run {f : Name} {args : Args C Γ ps} {ret : CallRet Γ rs Γ'}
    {body : Prog C (rs ++ ps) Γf} {σ : State C Γ} {a : TEnv C σ.H ps} {α : Type} {res : TRes α}
    {env : α → TEnv C σ.H Γf} (ha : args.evalT σ = .ok a)
    (h : Prog.runSt (ret.enterT (σ.withEnv a)).st body = res.map fun x => σ.withEnv (env x)) :
    Stmt.runSt σ (.call f args ret body) =
      res.map fun x => σ.withEnv (ret.leaveT σ.env (TEnv.take rs (TEnv.drop body.ext (env x)))) := by
  show (TRun.call args ret body.ext body.runR σ).map _ = _
  rw [TRun.call_eq, ha, ok_bind]
  unfold TRun.callFrom; unfold Prog.runSt Prog.run at h; revert h
  rcases body.runR (ret.enterT (σ.withEnv a)).st with _ | ⟨τ, e⟩ <;> cases res <;> intro h
  · cases h; rfl
  iterate 2 exact nomatch h
  · cases (Except.ok.inj h : τ = _)
    exact congrArg Except.ok (by simp only [State.withEnv, TEnv.wk_self])

abbrev var (i : Idx Γ (.val .uint)) : Val VestingWallet Γ .uint := .simple (.local i)
abbrev startV : Val VestingWallet Γ .uint := .read (.root "_start" rfl)
abbrev durationV : Val VestingWallet Γ .uint := .read (.root "_duration" rfl)
/-- `return _start + _duration;` -/
abbrev endBody : Prog VestingWallet [.val .uint] [.val .uint] :=
  .cons (.assignLocal .here (.binop (p := .uint) .add rfl rfl startV durationV)) .nil
/-- The return variable, `timestamp` and `totalAllocation`. -/
abbrev Frame : Ctx := [.val .uint, .val .uint, .val .uint]
/-- `(totalAllocation * (timestamp - _start)) / _duration` -/
abbrev proRata : Val VestingWallet (.val .uint :: Frame) .uint :=
  .binop (p := .uint) .div rfl rfl
    (.binop (p := .uint) .mul rfl rfl (var (.there (.there (.there .here))))
      (.binop (p := .uint) .sub rfl rfl (var (.there (.there .here))) startV)) durationV
/-- The body of `_vestingSchedule`, as elaborated. -/
abbrev scheduleBody : Prog VestingWallet Frame Frame :=
  .cons (.ite (.binop (p := .uint) .lt rfl rfl (var (.there .here)) startV)
    (.cons (.assignLocal .here (.simple (.lit 0 rfl))) .nil)
    (.cons (.declLocal .uint (.fresh "se" 4) none)
      (.cons (.call "end_" .nil (.val .uint (.fresh "se" 5) (some .here)) endBody)
        (.cons (.ite (.binop (p := .uint) .ge rfl rfl (var (.there (.there .here))) (var .here))
          (.cons (.assignLocal (.there .here) (var (.there (.there (.there .here))))) .nil)
          (.cons (.assignLocal (.there .here) proRata) .nil)) .nil)))) .nil
/-- The call, for its body and return. -/
def scheduleCall : Fml VestingWallet [] := dl!{ [ uint r = _vestingSchedule(a, t); ] true }

/-- What the body computes: each `ofInt?` is a checked operation. -/
def value (s d a t : UInt) : TRes UInt :=
  if t.1 < s.1 then .ok ⟨0, rfl⟩ else
    TRes.ofOpt (PrimTy.uint.ofInt? (s.1 + d.1)) >>= fun e => if e.1 ≤ t.1 then .ok a else
      TRes.ofOpt (PrimTy.uint.ofInt? (a.1 * (t.1 - s.1))) >>= fun p =>
        TRes.ofOpt ((BinOp.arithInt .div p.1 d.1).bind PrimTy.uint.ofInt?)

/-- **The run of `_vestingSchedule`**: only the return variable changes. -/
theorem schedule_run (σ : State VestingWallet Γ) (a t r : UInt) :
    Prog.runSt (σ.withEnv (Δ := Frame) (r, t, a, ())) scheduleBody =
      (value (startOf σ.storage) (durationOf σ.storage) a t).map
        fun v => σ.withEnv (Δ := Frame) (v, t, a, ()) := by
  rw [Prog.runSt_single, Stmt.runSt_ite, binop_eval _ _ _ rfl, read_eval, value]
  show (if decide (t.1 < (startOf σ.storage).1) = true then _ else _) = _
  by_cases h : t.1 < (startOf σ.storage).1
  · rw [if_pos (decide_eq_true h), if_pos h]; rfl
  rw [if_neg (by simpa using h), if_neg h, Prog.runSt_cons, Stmt.runSt_declLocal_none]
  let τ (e : UInt) := σ.withEnv (Δ := .val .uint :: Frame) (e, r, t, a, ())
  show Except.map _ (Prog.runSt (τ (PrimTy.dflt .uint)) _) = _
  rw [Prog.runSt_cons, call_run (rs := [.val .uint]) (ps := []) (σ := τ _) (a := ())
    (res := TRes.ofOpt (PrimTy.uint.ofInt? ((startOf σ.storage).1 + (durationOf σ.storage).1)))
    (env := fun v => show TEnv VestingWallet σ.H [.val .uint] from (v, ())) rfl (by
      rw [Prog.runSt_single, Stmt.runSt_assignLocal, binop_eval _ _ _ rfl, read_eval, read_eval]
      rfl)]
  cases TRes.ofOpt (PrimTy.uint.ofInt? ((startOf σ.storage).1 + (durationOf σ.storage).1)) with
  | error => rfl
  | ok e =>
    show Except.map _ (Prog.runSt (τ e) _) = Except.map _ (if _ then _ else _)
    rw [Prog.runSt_single, Stmt.runSt_ite, binop_eval _ _ _ rfl]
    show Except.map _ (if decide (e.1 ≤ t.1) = true then _ else _) = _
    by_cases h2 : e.1 ≤ t.1
    · rw [if_pos (decide_eq_true h2), if_pos h2]; rfl
    have hk := ofInt_some (n := t.1 - (startOf σ.storage).1) (by omega)
      (by have := uint_le (startOf σ.storage); have := uint_le t; omega)
    have hv : proRata.evalT (τ e) =
        TRes.ofOpt (PrimTy.uint.ofInt? (a.1 * (t.1 - (startOf σ.storage).1))) >>= fun p =>
          TRes.ofOpt ((BinOp.arithInt .div p.1 (durationOf σ.storage).1).bind PrimTy.uint.ofInt?) := by
      iterate 3 rw [binop_eval _ _ _ rfl]
      rw [read_eval, read_eval]
      show (TRes.ofOpt (PrimTy.uint.ofInt? (t.1 - (startOf σ.storage).1)) >>= fun y : UInt =>
        TRes.ofOpt (PrimTy.uint.ofInt? (a.1 * y.1))) >>= _ = _
      rw [hk.1]
      show TRes.ofOpt (PrimTy.uint.ofInt? (a.1 * (CloseS.uintOf _).1)) >>= _ = _
      rw [hk.2]; rfl
    rw [if_neg (by simpa using h2), if_neg h2, Prog.runSt_single, Stmt.runSt_assignLocal, hv]
    cases (_ >>= _ : TRes UInt) <;> rfl

/-- Where `Returns` holds the body computes `schedule`. -/
theorem value_ok {s d a t : UInt} (h : Returns s.1 d.1 a.1 t.1) :
    ∃ v : UInt, v.1 = schedule s.1 d.1 a.1 t.1 ∧ value s d a t = .ok v := by
  unfold schedule value
  by_cases h1 : t.1 < s.1
  · exact ⟨⟨0, rfl⟩, by simp only [if_pos h1, and_self]⟩
  obtain ⟨hs, h⟩ := h.resolve_left h1
  have he := ofInt_some (Int.add_nonneg (uint_le s).1 (uint_le d).1) hs
  simp only [if_neg h1, he.1, TRes.ofOpt, ok_bind, he.2]
  by_cases h2 : s.1 + d.1 ≤ t.1
  · exact ⟨a, by simp only [if_pos h2, and_self]⟩
  have hp := ofInt_some (Int.mul_nonneg (uint_le a).1 (by omega)) (h.resolve_left h2)
  obtain ⟨q, hq, hv⟩ := division_returns (p := CloseS.uintOf (a.1 * (t.1 - s.1)))
    (Int.not_lt.1 h1) (Int.not_le.1 h2)
  rw [hp.2] at hq hv
  exact ⟨q, by simp only [if_neg h2, hv, hp.2, hp.1, ok_bind, hq, and_self]⟩

/-- Elsewhere it reverts. -/
theorem value_error {s d a t : UInt} (h : ¬ Returns s.1 d.1 a.1 t.1) :
    value s d a t = .error .revert := by
  obtain ⟨h1, h⟩ := not_or.1 h
  by_cases hs : s.1 + d.1 ≤ maxUint
  · obtain ⟨h2, h3⟩ := not_or.1 fun h' => h ⟨hs, h'⟩
    have he := ofInt_some (Int.add_nonneg (uint_le s).1 (uint_le d).1) hs
    simp only [value, if_neg h1, he.1, TRes.ofOpt, ok_bind, he.2, if_neg h2,
      ofInt_none (Int.not_le.1 h3)]; rfl
  · simp only [value, if_neg h1, ofInt_none (Int.not_le.1 hs)]; rfl

/-! ## The clauses -/

/-- A clause's read of a `uint` state variable, from the storage `s` evaluates to. -/
theorem find_denote (σ : State VestingWallet Γ) {s : Tm VestingWallet Γ .st}
    {st : Storage VestingWallet} (hs : s.eval σ = some st) (n : Name)
    (h : VestingWallet.rootType n = some (.prim .uint)) :
    (Tm.app2 .find s (.app0 (.root n h)) : Tm VestingWallet Γ (.val .uint)).denote σ =
      some (word st n h) := by
  refine Tm.denote_eval σ (.app2 .find s (.app0 (.root n h)) : Tm VestingWallet Γ (.val .uint)) _ ?_
  show Op2.eval σ.glob .find (s.eval σ) _ = _
  rw [hs]
  exact find_word st n h

/-- `requires`, by phase: before the start nothing; from the start on `_start + _duration` is a
`uint`, bounded by a subtraction; strictly before the end the product is one too, bounded by a
quotient whose divisor `t - _start` is not zero.  A clause's arithmetic is checked, so a sum or
product written out would make its own comparison false where it overflows. -/
abbrev scheduleReq : Fml VestingWallet [.val .uint, .val .uint] := cdlIn![uint a, uint t]{
  t < _start ∨
    (_start <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - _duration ∧
      (t >= _start + _duration ∨ t - _start == 0 ∨
        a <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 / (t - _start))) }

/-- `ensures`: the exact value in each phase, and never more than the allocation. -/
abbrev scheduleEns : Fml VestingWallet [.val .uint, .oldNet, .old, .val .uint, .val .uint] :=
  cdlIn![uint a, uint t, old, oldNet, uint result]{
    (t < find(old, _start) → result = 0) ∧
      (t >= find(old, _start) + find(old, _duration) → result = a) ∧
      (t >= find(old, _start) → t < find(old, _start) + find(old, _duration) →
        result = a * (t - find(old, _start)) / find(old, _duration)) ∧
      result <= a }

/-- The frame: no state variable is written. -/
abbrev scheduleFrame : Fml VestingWallet [.val .uint, .oldNet, .old, .val .uint, .val .uint] :=
  cdlIn![uint a, uint t, old, oldNet, uint result]{
    find(storage, _released) = find(old, _released) ∧ find(storage, _owner) = find(old, _owner) ∧
      find(storage, _start) = find(old, _start) ∧ find(storage, _duration) = find(old, _duration) }

/-- The clauses' range check, as the operators' `ofInt?`. -/
theorem check_eq (n : Int) :
    (if 0 ≤ n ∧ n < 115792089237316195423570985008687907853269984665640564039457584007913129639936
      then some (CloseS.uintOf n) else none) = PrimTy.uint.ofInt? n := (CloseS.ofInt?_uint n).symm

/-- A comparison's word is `true` where it holds, at the result type of each operator used. -/
theorem cmp_true (x y : Int) :
    (@Eq (BinOp.ret .lt .uint).Denote (decide (x < y)) true = (x < y)) ∧
    (@Eq (BinOp.ret .le .uint).Denote (decide (x ≤ y)) true = (x ≤ y)) ∧
    (@Eq (BinOp.ret .ge .uint).Denote (decide (x ≤ y)) true = (x ≤ y)) :=
  ⟨decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq⟩

theorem locV_get (σ : State C Γ) (i : Idx Γ (.val .uint)) :
    State.locV σ (.val .uint) i = TEnv.get i σ.env := rfl

/-- **`requires` is exactly the success condition**, `Returns`. -/
theorem requires_iff (σ : State VestingWallet [.val .uint, .val .uint]) :
    holds σ scheduleReq ↔
      Returns (startOf σ.storage).1 (durationOf σ.storage).1 σ.env.2.1.1 σ.env.1.1 := by
  have hs := find_denote σ (s := .app0 .storage) rfl "_start" rfl
  have hd := find_denote σ (s := .app0 .storage) rfl "_duration" rfl
  simp only [close_rw_s, hs, hd]; simp only [check_eq]; clear hs hd
  rcases σ with ⟨st, H, hp, ⟨t, a, ⟨⟩⟩, net, bal, tx⟩
  simp only [locV_get, TEnv.get, startOf, durationOf]
  generalize word st "_start" _ = s; generalize word st "_duration" _ = d
  change UInt at t a
  have hs := uint_le s; have hd := uint_le d; have ht := uint_le t; have ha := uint_le a
  unfold Returns
  have h1 := ofInt_some (n := maxUint - d.1) (by omega) (by omega)
  simp only [h1.1, Option.bind_some, Option.some.injEq, cmp_true, h1.2]
  by_cases hts : t.1 < s.1
  · exact iff_of_true (fun h => absurd hts h) (.inl hts)
  have h2 := ofInt_some (n := t.1 - s.1) (by omega) (by omega)
  by_cases hsd : s.1 + d.1 ≤ maxUint
  · have h3 := ofInt_some (n := s.1 + d.1) (by omega) hsd
    have h0 : CloseS.uintOf (t.1 - s.1) = (⟨0, rfl⟩ : UInt) ↔ t.1 - s.1 = 0 := by
      rw [Subtype.ext_iff, h2.2]
    simp only [h2.1, h3.1, Option.bind_some, Option.some.injEq, cmp_true, h2.2, h3.2, h0]
    by_cases hk : t.1 - s.1 = 0
    · rw [hk, Int.mul_zero]
      exact iff_of_true (fun _ h => h (by omega) fun _ h => absurd rfl h)
        (.inr ⟨hsd, .inr (by decide)⟩)
    have hq := ofInt_some (n := maxUint / (t.1 - s.1)) (Int.ediv_nonneg (by decide) (by omega))
      (Int.ediv_le_self _ (by decide))
    simp only [if_neg hk, Option.bind_some, Int.tdiv_eq_ediv_of_nonneg (show 0 ≤ maxUint by decide),
      hq.1, Option.some.injEq, cmp_true, hq.2, Int.le_ediv_iff_mul_le (show 0 < t.1 - s.1 by omega)]
    omega
  · omega

/-- The phases without the quotient, the checked sum as the clause `t >= _start + _duration` has it. -/
theorem phases {s d a t v : UInt} (hv : v.1 = schedule s.1 d.1 a.1 t.1) :
    (t.1 < s.1 → v.1 = 0) ∧ (@Eq (Option (BinOp.ret .ge .uint).Denote)
      ((PrimTy.uint.ofInt? (s.1 + d.1)).bind fun b => some (decide (b.1 ≤ t.1))) (some true) →
        v.1 = a.1) ∧ v.1 ≤ a.1 := by
  have hs := uint_le s; have hd := uint_le d
  refine ⟨fun h => by rw [hv, schedule, if_pos h], fun h => ?_, hv ▸ schedule_le (uint_le a).1⟩
  by_cases hsd : s.1 + d.1 ≤ maxUint
  · have h3 := ofInt_some (n := s.1 + d.1) (by omega) hsd
    simp only [h3.1, Option.bind_some, Option.some.injEq, cmp_true, h3.2] at h
    rw [hv, schedule, if_neg (by omega), if_pos h]
  · rw [ofInt_none (Int.not_le.1 hsd)] at h; exact nomatch h

/-- `ensures` holds of the schedule's value, `old` the storage of the entry. -/
theorem ensures_holds (σ : State VestingWallet [.val .uint, .val .uint]) (v : UInt)
    (h : Returns (startOf σ.storage).1 (durationOf σ.storage).1 σ.env.2.1.1 σ.env.1.1)
    (hv : v.1 = schedule (startOf σ.storage).1 (durationOf σ.storage).1 σ.env.2.1.1 σ.env.1.1) :
    holds (σ.withEnv (Δ := [.val .uint, .oldNet, .old, .val .uint, .val .uint])
      (v, σ.net, σ.storage, σ.env)) scheduleEns := by
  rcases σ with ⟨st, H, hp, ⟨t, a, ⟨⟩⟩, net, bal, tx⟩
  change UInt at t a
  let τ : State VestingWallet [.val .uint, .oldNet, .old, .val .uint, .val .uint] :=
    ⟨st, H, hp, (v, net, st, t, a, ()), net, bal, tx⟩
  have hs : _ = some (startOf st) :=
    find_denote τ (s := .pvS (.there (.there .here))) rfl "_start" rfl
  have hd : _ = some (durationOf st) :=
    find_denote τ (s := .pvS (.there (.there .here))) rfl "_duration" rfl
  show holds τ scheduleEns
  simp only [close_rw_s, hs, hd]
  simp only [check_eq, locV_get, TEnv.get, τ]
  change Returns (startOf st).1 (durationOf st).1 a.1 t.1 at h
  change v.1 = schedule (startOf st).1 (durationOf st).1 a.1 t.1 at hv
  clear hs hd
  have hp := phases hv
  revert hv hp h
  generalize startOf st = s; generalize durationOf st = d
  intro h hv hp
  have hs := uint_le s; have hd := uint_le d; have ht := uint_le t; have ha := uint_le a
  simp only [cmp_true]
  refine ⟨hp.1, hp.2.1, fun h1 h2 => ?_, hp.2.2⟩
  · obtain ⟨hsd, h⟩ := h.resolve_left (Int.not_lt.2 h1)
    have h3 := ofInt_some (n := s.1 + d.1) (by omega) hsd
    simp only [h3.1, Option.bind_some, Option.some.injEq, cmp_true, h3.2] at h2
    have h4 := ofInt_some (n := t.1 - s.1) (by omega) (by omega)
    have h5 := ofInt_some (Int.mul_nonneg ha.1 (Int.sub_nonneg_of_le h1))
      (h.resolve_left (Int.not_le.2 h2))
    obtain ⟨q, hq, hqv⟩ := division_returns (p := CloseS.uintOf (a.1 * (t.1 - s.1))) h1 h2
    simp only [h4.1, Option.bind_some, h4.2, h5.1]
    refine Eq.trans (congrArg some (Subtype.ext ?_)) hq.symm
    rw [hv, schedule, if_neg (Int.not_lt.2 h1), if_neg (Int.not_le.2 h2), hqv, h5.2]

theorem error_of_map {α β : Type} {x : TRes α} {f : α → β} {e : THalt} (h : x.map f = .error e) :
    x = .error e := by cases x <;> cases h; rfl

/-- Where the schedule does not return, the body entered by the call reverts. -/
theorem reverts (σ : State VestingWallet [.val .uint, .val .uint])
    (h : ¬ Returns (startOf σ.storage).1 (durationOf σ.storage).1 σ.env.2.1.1 σ.env.1.1) :
    ∃ e, Prog.run ((call_part% 1 scheduleCall).enterT σ).st (call_part% 2 scheduleCall) = .error e ∧
      (e = .revert ∨ ∃ d, e = .revertWith d) :=
  ⟨.revert, error_of_map ((schedule_run σ σ.env.2.1 σ.env.1 (PrimTy.dflt .uint)).trans
    (congrArg (Except.map _) (value_error h))), .inl rfl⟩

/-- **The total specification of `_vestingSchedule`**: where `requires` holds it returns the exact
value of the phase and writes no state variable; elsewhere it reverts. -/
theorem vestingSchedule_total : TotalSpec (call_part% 1 scheduleCall) (call_part% 2 scheduleCall)
    scheduleReq scheduleEns scheduleFrame := by
  refine ⟨fun σ hq => ?_, fun σ hq => reverts σ fun h => hq ((requires_iff σ).2 h)⟩
  have hq := (requires_iff σ).1 hq
  obtain ⟨v, hv, h⟩ := value_ok hq
  refine cast (congrArg (Modality.diamond.afterRunTR _) ((schedule_run σ σ.env.2.1 σ.env.1
    (PrimTy.dflt .uint)).trans (congrArg (Except.map _) h))).symm ?_
  exact ⟨⟨ensures_holds σ v hq hv, rfl, rfl, rfl, rfl⟩, nofun⟩

/-! ## The port's obligation -/

/-- The three `ensures` of the port's `_vestingSchedule`, which it records as unknown: zero before
the start, the allocation from the end on, never more than the allocation. -/
theorem vestingSchedule_valid : ⊨ᶠ vestingSchedule_obligation := by
  unfold vestingSchedule_obligation
  intro σ a t _
  rw [holds_modal_iff, Prog.runSt_cons, Stmt.runSt_declLocal_none]
  rcases σ with ⟨st, H, hp, ⟨⟩, net, bal, tx⟩
  change UInt at a t
  let σ : State VestingWallet Frame := ⟨st, H, hp, (PrimTy.dflt .uint, t, a, ()), net, bal, tx⟩
  refine cast (congrArg (Modality.box.afterRunTR _) (?_ : _ =
    (value (startOf st) (durationOf st) a t).map
      fun v => σ.withEnv (Δ := .val .uint :: Frame) (v, v, t, a, ()))).symm ?_
  · show (Prog.runSt σ (.cons _ _)).bind _ = _
    rw [Prog.runSt_cons, call_run (rs := [.val .uint]) (ps := [.val .uint, .val .uint]) (σ := σ) (Γf := Frame)
      (a := (t, a, ())) (res := value (startOf st) (durationOf st) a t)
      (env := fun v => (v, t, a, ())) ?_ ?_]
    · cases value (startOf st) (durationOf st) a t <;> rfl
    · rfl
    · exact schedule_run σ a t (PrimTy.dflt .uint)
  by_cases h : Returns (startOf st).1 (durationOf st).1 a.1 t.1
  · obtain ⟨v, hv, h⟩ := value_ok h
    let τ : State VestingWallet (.val .uint :: Frame) := σ.withEnv (v, v, t, a, ())
    rw [h]
    refine (show holds τ _ ∧ _ from ⟨?_, nofun⟩)
    have hs : _ = some (startOf st) := find_denote τ (s := .app0 .storage) rfl "_start" rfl
    have hd : _ = some (durationOf st) := find_denote τ (s := .app0 .storage) rfl "_duration" rfl
    simp only [close_rw_s, hs, hd]
    simp only [check_eq, locV_get, TEnv.get, τ, cmp_true]
    exact phases hv
  · rw [value_error h]
    exact ⟨trivial, nofun⟩

/-! ## Control: the product bound is needed -/

/-- The `requires` of `vestingSchedule_total` without the bound on the product. -/
abbrev weakReq : Fml VestingWallet [.val .uint, .val .uint] := cdlIn![uint a, uint t]{
  t < _start ∨ _start <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - _duration }

/-- `_vestingSchedule(type(uint).max, 2)` where `_start == 0` and `_duration == 3`: strictly inside
the schedule, and the product `type(uint).max * 2` is not a `uint`. -/
def overflowing : State VestingWallet [.val .uint, .val .uint] :=
  { State.init VestingWallet with
    storage := ((Storage.init VestingWallet).save (SRef.ofRoot (T := .prim .uint) "_duration" rfl)
      (.prim (p := .uint) ⟨3, rfl⟩)).getD (Storage.init _)
    env := ((⟨2, rfl⟩ : UInt), (⟨maxUint, rfl⟩ : UInt), ()) }

/-- Without the product bound it is no total specification: the call from `overflowing` reverts,
though the weakened `requires` holds there. -/
theorem not_total_without_product_bound :
    ¬ TotalSpec (call_part% 1 scheduleCall) (call_part% 2 scheduleCall) weakReq scheduleEns scheduleFrame := by
  refine TotalSpec.not_of_reverts overflowing ?_ (reverts overflowing
    (by show ¬ Returns 0 3 maxUint 2; unfold Returns; decide))
  have hs := find_denote overflowing (s := .app0 .storage) rfl "_start" rfl
  have hd := find_denote overflowing (s := .app0 .storage) rfl "_duration" rfl
  simp only [close_rw_s, hs, hd]
  exact fun _ => rfl

/-- info: 'Solidity.Examples.TotalSpecs.VestingSchedule.end_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms end_total
/-- info: 'Solidity.Examples.TotalSpecs.VestingSchedule.vestingSchedule_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms vestingSchedule_total
/-- info: 'Solidity.Examples.TotalSpecs.VestingSchedule.schedule_mono_time' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms schedule_mono_time
/-- info: 'Solidity.Examples.TotalSpecs.VestingSchedule.schedule_mono_alloc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms schedule_mono_alloc
/-- info: 'Solidity.Examples.TotalSpecs.VestingSchedule.vestingSchedule_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms vestingSchedule_valid
/-- info: 'Solidity.Examples.TotalSpecs.VestingSchedule.not_total_without_product_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms not_total_without_product_bound

end Solidity.Examples.TotalSpecs.VestingSchedule
