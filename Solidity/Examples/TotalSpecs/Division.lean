import Solidity.Calculus.CheckedLinear
import Solidity.Calculus.Recursion
import Solidity.Examples.Benchmark.Algorithms.Division
import Solidity.Examples.TotalSpecs.Support
import Solidity.Taclets.Loops.LoopRun

/-!
# Total behaviour of Hoare's division

`divide` of `Examples/Benchmark/Algorithms/Division.lean`: `uint q = 0; uint r = a;
while (r >= b) { r -= b; q++; } return q;`.  `TotalSpec.ofValid'` takes only
bodies of revert-only statements (`Prog.revOnly`: no loop), so both halves are proved on the typed run (`Prog.run`,
`TLoop.run`) by induction, not by the calculus.

* `divide_run`: for `b > 0` it returns, the entry state kept under the value `a / b`;
  `divide_returns` reads off the value and the storage.
* `divide_turns_return`: for `b > 0` neither `r -= b` nor `q++` reverts at a head the loop reaches.
* `divide_zero`: for `b == 0` it reverts.  Each turn keeps `r` and increments
  `q`; the model bounds neither turns nor gas, so the loop runs until `q++`
  overflows.
* `divide_total`: the total specification with the port's `requires` and two `ensures`.
* `divide_lt`: the control, `0` where `a < b`.

Exhaustion: the diamond accepts a run that halts with `exhausted`.  Here none
does: `divide_run` gives `.ok` and `divide_zero` gives `.revert`, so
`divide_total` holds without that allowance.
-/

namespace Solidity.Examples.TotalSpecs.Division

open scoped Scoped
open Solidity.Examples.Benchmark.Algorithms.Division
local instance : InContract := ⟨Division⟩

abbrev U : LTy := .val .uint
abbrev W : Type := PrimTy.uint.Denote

def divideCall : Fml Division [] := dl!{ [ uint q = divide(a, b); ] true }

/-- `divide`'s body, as a call elaborates it. -/
abbrev divideBody : Prog Division [U, U, U] [U, U, U, U, U] := call_part% 2 divideCall

/-- `divide`'s return, its value read into a local of the caller. -/
abbrev divideRet : CallRet [U, U, U] [U] [U, U, U] := call_part% 1 divideCall

/-- `r >= b` -/
def guard : Val Division [U, U, U, U, U] .bool :=
  .binop .ge rfl rfl (.simple (.local .here)) (.simple (.local (.there (.there (.there .here)))))

/-- `r -= b;` -/
def subStmt : Stmt Division [U, U, U, U, U] [U, U, U, U, U] :=
  .opAssign .sub rfl rfl (.local .here) (.simple (.local (.there (.there (.there .here)))))

/-- `q++;` -/
def incStmt : Stmt Division [U, U, U, U, U] [U, U, U, U, U] :=
  .incDec .postInc rfl (.local (.there .here))

/-- `r -= b; q++;` -/
def turn : Prog Division [U, U, U, U, U] [U, U, U, U, U] := .cons subStmt (.cons incStmt .nil)

/-- The arguments `a` and `b`. -/
def argA (σ : State Division [U, U]) : W := TEnv.get (.there .here) σ.env
def argB (σ : State Division [U, U]) : W := TEnv.get .here σ.env

/-- `divide`'s frame inside its body: `σ`, holding the parameters, under the
return variable (still `0`), `q` and `r`. -/
def frame (σ : State Division [U, U]) (r q : W) : Out Division σ.H [U, U, U, U, U] :=
  ⟨((σ.push (t := U) (PrimTy.dflt .uint)).push (t := U) q).push (t := U) r, List.prefix_refl _⟩

/-- The state `divide` leaves: the entry state under the return value. -/
def result (σ : State Division [U, U]) (v : W) : State Division [U, U, U] := σ.push (t := U) v

/-- One turn of the loop, from a head over `σ`'s heap (`Stmt.run_loop`). -/
def turnT (σ : State Division [U, U]) :
    Out Division σ.H [U, U, U, U, U] → TRes (Out Division σ.H [U, U, U, U, U]) :=
  fun o => (Prog.run o.st turn).map fun o' => ⟨o'.st.drop turn.ext, o.ext.trans o'.ext⟩

def guardT (σ : State Division [U, U]) : Out Division σ.H [U, U, U, U, U] → TRes Bool :=
  fun o => guard.evalT o.st

/-! ## The statements of a turn -/

theorem guard_run (σ : State Division [U, U]) (r q : W) :
    guardT σ (frame σ r q) = .ok (decide ((argB σ).1 ≤ r.1)) := rfl

theorem subStmt_run (σ : State Division [U, U]) (r q : W) :
    Stmt.run (frame σ r q).st subStmt =
      (TRes.ofOpt (PrimTy.uint.ofInt? (r.1 - (argB σ).1))).map fun v => frame σ v q := by
  show (Except.bind (TRes.ofOpt (PrimTy.uint.ofInt? (r.1 - (argB σ).1))) _ : TRes _) = _
  cases PrimTy.uint.ofInt? (r.1 - (argB σ).1) <;> rfl

theorem incStmt_run (σ : State Division [U, U]) (r q : W) :
    Stmt.run (frame σ r q).st incStmt =
      (TRes.ofOpt (PrimTy.uint.ofInt? (q.1 + 1))).map fun v => frame σ r v := by
  show (Except.map _ (Except.bind (TRes.ofOpt (PrimTy.uint.ofInt? (q.1 + 1))) _) : TRes _) = _
  cases PrimTy.uint.ofInt? (q.1 + 1) <;> rfl

theorem turn_run (σ : State Division [U, U]) (r q : W) {v : W}
    (h : PrimTy.uint.ofInt? (r.1 - (argB σ).1) = some v) :
    turnT σ (frame σ r q) =
      (TRes.ofOpt (PrimTy.uint.ofInt? (q.1 + 1))).map fun w => frame σ v w := by
  have h1 : Stmt.run (frame σ r q).st subStmt = .ok (frame σ v q) := by
    rw [subStmt_run, h]; rfl
  have h2 := incStmt_run σ v q
  show (Prog.run (frame σ r q).st (.cons subStmt (.cons incStmt .nil))).map _ = _
  rw [Prog.run_cons_ok h1]
  cases hq : PrimTy.uint.ofInt? (q.1 + 1) with
  | none =>
    rw [hq] at h2
    rw [Taclets.LoopRun.run_cons_error h2]; rfl
  | some w =>
    rw [hq] at h2
    rw [Prog.run_cons_ok h2]; rfl

/-! ## `b > 0` -/

/-- Hoare's invariant: `q * b + r == a`. -/
def Inv (σ : State Division [U, U]) (r q : W) : Prop :=
  q.1 * (argB σ).1 + r.1 = (argA σ).1

/-- **Neither statement of a turn reverts**: from a head where the invariant
and the guard hold, `r -= b` returns, then `q++` returns, at a smaller `r`
where the invariant holds. -/
theorem turn_returns {σ : State Division [U, U]} (hb : 0 < (argB σ).1) {r q : W}
    (hI : Inv σ r q) (hg : (argB σ).1 ≤ r.1) :
    ∃ r' q' : W, Stmt.run (frame σ r q).st subStmt = .ok (frame σ r' q) ∧
      Stmt.run (frame σ r' q).st incStmt = .ok (frame σ r' q') ∧
      turnT σ (frame σ r q) = .ok (frame σ r' q') ∧
      r'.1 = r.1 - (argB σ).1 ∧ q'.1 = q.1 + 1 ∧ Inv σ r' q' := by
  have hr := CloseS.uintRange r
  have ha := CloseS.uintRange (argA σ)
  have hq := CloseS.uintRange q
  have hm : q.1 * 1 ≤ q.1 * (argB σ).1 := Int.mul_le_mul_of_nonneg_left hb hq.1
  unfold Inv at hI
  have h1 := Decide.uint_ofInt?_eq (n := r.1 - (argB σ).1) (by omega) (by omega)
  have h2 := Decide.uint_ofInt?_eq (n := q.1 + 1) (by omega) (by omega)
  refine ⟨_, _, by rw [subStmt_run, h1]; rfl, by rw [incStmt_run, h2]; rfl,
    by rw [turn_run σ r q h1, h2]; rfl, rfl, rfl, ?_⟩
  show (q.1 + 1) * (argB σ).1 + (r.1 - (argB σ).1) = _
  rw [Int.add_mul, Int.one_mul]
  omega

/-- `a / b`, which fits a `uint`. -/
def quo (σ : State Division [U, U]) : W :=
  ⟨(argA σ).1 / (argB σ).1, by
    have ha := CloseS.uintRange (argA σ)
    have hb := CloseS.uintRange (argB σ)
    have h0 := Int.ediv_nonneg ha.1 hb.1
    have h1 := Int.ediv_le_self (argB σ).1 ha.1
    exact CloseS.inRange_uint_of h0 (by omega)⟩

/-- The loop, by induction on (a bound of) the remainder: from any head
where the invariant holds it returns with `q == a / b`. -/
theorem loop_run {σ : State Division [U, U]} (hb : 0 < (argB σ).1) (n : Nat) :
    ∀ r q : W, r.1.toNat ≤ n → Inv σ r q →
      ∃ r' : W, TLoop.run (turnT σ) (guardT σ) (frame σ r q) = .ok (frame σ r' (quo σ)) := by
  induction n with
  | zero | succ n ih =>
    intro r q hn hI
    have hr := CloseS.uintRange r
    by_cases hg : (argB σ).1 ≤ r.1
    · first
      | omega
      | obtain ⟨r', q', -, -, ht, hr', -, hI'⟩ := turn_returns hb hI hg
        obtain ⟨r₁, h⟩ := ih r' q' (by omega) hI'
        refine ⟨r₁, ?_⟩
        rw [TLoop.run_unfold]
        simp only [TLoop.step, guard_run, decide_eq_true hg, ht]
        exact h
    · refine ⟨r, ?_⟩
      have hq : q = quo σ := by
        refine Subtype.ext ((Int.ediv_emod_unique hb).2 ⟨?_, hr.1, Int.lt_of_not_ge hg⟩).1.symm
        rw [Int.add_comm, Int.mul_comm]
        exact hI
      rw [TLoop.run_unfold]
      simp only [TLoop.step, guard_run, decide_eq_false hg]
      rw [hq]

/-- Every head the loop reaches is a frame where the invariant holds. -/
theorem heads_inv {σ : State Division [U, U]} (hb : 0 < (argB σ).1) (n : Nat) :
    ∀ {r q : W} {o}, Inv σ r q → TLoop.iterN (turnT σ) (guardT σ) n (frame σ r q) = .inl o →
      ∃ r' q' : W, o = frame σ r' q' ∧ Inv σ r' q' := by
  induction n with
  | zero => intro r q o hI h; cases h; exact ⟨r, q, rfl, hI⟩
  | succ n ih =>
    intro r q o hI h
    by_cases hg : (argB σ).1 ≤ r.1
    · obtain ⟨r', q', -, -, ht, -, -, hI'⟩ := turn_returns hb hI hg
      simp only [TLoop.iterN, TLoop.step, guard_run, decide_eq_true hg, ht] at h
      exact ih hI' h
    · simp only [TLoop.iterN, TLoop.step, guard_run, decide_eq_false hg, reduceCtorEq] at h

/-! ## `b == 0` -/

/-- With `b == 0` each turn keeps `r` and increments `q`, until `q++`
overflows: the loop reverts, by induction on the increments left. -/
theorem loop_reverts {σ : State Division [U, U]} (hb : (argB σ).1 = 0) (r : W) (n : Nat) :
    ∀ q : W, 2 ^ 256 - 1 - q.1.toNat ≤ n →
      TLoop.run (turnT σ) (guardT σ) (frame σ r q) = .error .revert := by
  have hr := CloseS.uintRange r
  have hg : (argB σ).1 ≤ r.1 := by omega
  have h1 : PrimTy.uint.ofInt? (r.1 - (argB σ).1) = some r := by
    rw [hb, Int.sub_zero]; exact dif_pos r.2
  induction n with
  | zero | succ n ih =>
    intro q hn
    have hq := CloseS.uintRange q
    rw [TLoop.run_unfold]
    simp only [TLoop.step, guard_run, decide_eq_true hg, turn_run σ r q h1]
    by_cases h : q.1 + 1 < ((2 ^ 256 : Nat) : Int)
    · first
      | omega
      | rw [Decide.uint_ofInt?_eq (n := q.1 + 1) (by omega) (by omega)]
        exact ih ⟨q.1 + 1, _⟩ (by show 2 ^ 256 - 1 - (q.1 + 1).toNat ≤ n; omega)
    · rw [show PrimTy.uint.ofInt? (q.1 + 1) = none from dif_neg (by
        simp only [PrimTy.inRange, decide_eq_true_eq]; omega)]
      rfl

/-! ## The body -/

/-- The declarations before the loop, and the loop from `q == 0`, `r == a`. -/
theorem body_shape : ∃ x y ann, divideBody =
    .cons (.declLocal .uint x (some (.simple (.lit 0 rfl))))
      (.cons (.declLocal .uint y
          (some (.simple (.local (.there (.there (.there .here)))))))
        (.cons (.loop ann guard turn)
          (.cons (.assignLocal (.there (.there .here)) (.simple (.local (.there .here)))) .nil))) :=
  ⟨_, _, _, rfl⟩

/-- `divide`'s run, its body's locals popped. -/
def divideRun (σ : State Division [U, U]) : TRes (State Division [U, U, U]) :=
  (Prog.run (divideRet.enterT σ).st divideBody).map fun o => o.st.drop divideBody.ext

/-- `divideRun` from the loop's outcome. -/
theorem divideRun_of_loop {σ : State Division [U, U]} {t : TRes (W × W)}
    (h : TLoop.run (turnT σ) (guardT σ) (frame σ (argA σ) ⟨0, rfl⟩) =
      t.map fun p => frame σ p.1 p.2) :
    divideRun σ = t.map fun p => result σ p.2 := by
  obtain ⟨x, y, ann, hs⟩ := body_shape
  have h1 : Stmt.run (divideRet.enterT σ).st
      (.declLocal .uint x (some (.simple (.lit 0 rfl)))) =
      .ok ⟨(divideRet.enterT σ).st.push (t := U) ⟨0, rfl⟩, List.prefix_refl _⟩ := rfl
  have h2 : Stmt.run ((divideRet.enterT σ).st.push (t := U) ⟨0, rfl⟩)
      (.declLocal .uint y (some (.simple (.local (.there (.there (.there .here))))))) =
      .ok (frame σ (argA σ) ⟨0, rfl⟩) := rfl
  have h3 : Stmt.run (frame σ (argA σ) ⟨0, rfl⟩).st (.loop ann guard turn) =
      t.map fun p => frame σ p.1 p.2 := (Stmt.run_loop _ _ _ _).trans h
  unfold divideRun
  show (Prog.run _ divideBody).map (fun o => o.st.drop (Ext.append [U, U, U] [U, U])) = _
  rw [hs, Prog.run_cons_ok h1, Prog.run_cons_ok h2]
  cases t with
  | ok p => rw [Prog.run_cons_ok h3]; rfl
  | error e => rw [Taclets.LoopRun.run_cons_error h3]; rfl

theorem inv_entry (σ : State Division [U, U]) : Inv σ (argA σ) ⟨0, rfl⟩ := by
  show 0 * (argB σ).1 + (argA σ).1 = _
  omega

/-- **(1)** For `b > 0`, `divide` returns `a / b`, its frame otherwise the
entry state: the storage, the ledger, the memory and the parameters are kept. -/
theorem divide_run (σ : State Division [U, U]) (hb : 0 < (argB σ).1) :
    divideRun σ = .ok (result σ (quo σ)) := by
  obtain ⟨r', h⟩ := loop_run hb _ (argA σ) ⟨0, rfl⟩ (Nat.le_refl _) (inv_entry σ)
  exact divideRun_of_loop (t := .ok (r', quo σ)) h

/-- **(1)**, read off: the return value is `a / b`, the storage the entry's. -/
theorem divide_returns (σ : State Division [U, U]) (hb : 0 < (argB σ).1) :
    ∃ τ, divideRun σ = .ok τ ∧ (TEnv.get .here τ.env : W).1 = (argA σ).1 / (argB σ).1 ∧
      τ.storage = σ.storage :=
  ⟨_, divide_run σ hb, rfl, rfl⟩

/-- **(2)** For `b > 0`, at every head the loop of `divide` reaches with
`r >= b`, `r -= b` returns, and `q++` returns from where it left. -/
theorem divide_turns_return (σ : State Division [U, U]) (hb : 0 < (argB σ).1) (n : Nat)
    {o : Out Division σ.H [U, U, U, U, U]}
    (ho : TLoop.iterN (turnT σ) (guardT σ) n (frame σ (argA σ) ⟨0, rfl⟩) = .inl o)
    (hg : guard.evalT o.st = .ok true) :
    ∃ o₁, Stmt.run o.st subStmt = .ok o₁ ∧ ∃ o₂, Stmt.run o₁.st incStmt = .ok o₂ := by
  obtain ⟨r, q, rfl, hI⟩ := heads_inv hb n (inv_entry σ) ho
  have hg' : (argB σ).1 ≤ r.1 := by
    have h := (guard_run σ r q).symm.trans hg
    exact of_decide_eq_true (Except.ok.inj h)
  obtain ⟨r', q', h1, h2, -⟩ := turn_returns hb hI hg'
  exact ⟨_, h1, _, h2⟩

/-- **(3)** For `b == 0`, `divide` reverts: no exhaustion, no divergence. -/
theorem divide_zero (σ : State Division [U, U]) (hb : (argB σ).1 = 0) :
    Prog.run (divideRet.enterT σ).st divideBody = .error .revert := by
  have h : divideRun σ = .error .revert := divideRun_of_loop (t := .error .revert)
    (loop_reverts hb (argA σ) _ ⟨0, rfl⟩ (Nat.le_refl _))
  unfold divideRun at h
  revert h
  cases Prog.run (divideRet.enterT σ).st divideBody with
  | ok o => exact fun h => nomatch h
  | error e => exact fun h => congrArg _ (Except.error.inj h)

/-- **(5)** Control: where `a < b`, `divide` returns `0`. -/
theorem divide_lt (σ : State Division [U, U]) (h : (argA σ).1 < (argB σ).1) :
    divideRun σ = .ok (result σ ⟨0, rfl⟩) := by
  have ha := CloseS.uintRange (argA σ)
  rw [divide_run σ (by omega)]
  have hq : quo σ = ⟨0, rfl⟩ := Subtype.ext (Int.ediv_eq_zero_of_lt ha.1 h)
  rw [hq]

/-- A frame of `divide(3, 7)`. -/
example : ∃ σ : State Division [U, U], (argA σ).1 = 3 ∧ (argB σ).1 = 7 ∧
    divideRun σ = .ok (result σ ⟨0, rfl⟩) :=
  let σ := ((State.init Division).push (t := U) ⟨3, rfl⟩).push (t := U) ⟨7, rfl⟩
  ⟨σ, rfl, rfl, divide_lt σ (by decide)⟩

/-! ## The total specification -/

/-- `requires b > 0;` -/
def req : Fml Division [U, U] := cdlIn![uint a, uint b]{ b > 0 }

/-- `ensures \result * b <= a; ensures a - \result * b < b;` -/
def ens : Fml Division [U, .oldNet, .old, U, U] :=
  .and cdlIn![uint a, uint b, old, oldNet, uint res]{ res * b <= a }
    cdlIn![uint a, uint b, old, oldNet, uint res]{ a - res * b < b }

theorem holds_req (σ : State Division [U, U]) : holds σ req ↔ 0 < (argB σ).1 := by
  show some (decide (0 < (argB σ).1)) = some true ↔ _
  simp only [Option.some.injEq, decide_eq_true_eq]

/-- `a / b` satisfies the port's two `ensures`. -/
theorem holds_ens (σ : State Division [U, U]) (hb : 0 < (argB σ).1) :
    holds ((result σ (quo σ)).withOlds [U] σ.net σ.storage) ens := by
  have ha := CloseS.uintRange (argA σ)
  have hm : (quo σ).1 * (argB σ).1 + (argA σ).1 % (argB σ).1 = (argA σ).1 := by
    rw [Int.mul_comm]; exact Int.mul_ediv_add_emod _ _
  have h0 := Int.emod_nonneg (argA σ).1 (Int.ne_of_gt hb)
  have h1 := Int.emod_lt_of_pos (argA σ).1 hb
  have h2 := Int.mul_nonneg (CloseS.uintRange (quo σ)).1 (Int.le_of_lt hb)
  have hp := Decide.uint_ofInt?_eq (n := (quo σ).1 * (argB σ).1)
    h2 (by omega)
  have hs := Decide.uint_ofInt?_eq
    (n := (argA σ).1 - (quo σ).1 * (argB σ).1) (by omega) (by omega)
  constructor
  · show (PrimTy.uint.ofInt? ((quo σ).1 * (argB σ).1)).bind
      (fun x => some (decide (x.1 ≤ (argA σ).1))) = some true
    rw [hp]
    exact congrArg some (decide_eq_true (show (quo σ).1 * (argB σ).1 ≤ (argA σ).1 by omega))
  · show ((PrimTy.uint.ofInt? ((quo σ).1 * (argB σ).1)).bind
      (fun x => PrimTy.uint.ofInt? ((argA σ).1 - x.1))).bind
      (fun x => some (decide (x.1 < (argB σ).1))) = some true
    rw [hp, Option.bind_some, hs]
    exact congrArg some (decide_eq_true
      (show (argA σ).1 - (quo σ).1 * (argB σ).1 < (argB σ).1 by omega))

/-- **(4)** `divide`'s total specification: for `b > 0` it returns with the
port's two `ensures`, otherwise it reverts, from any caller `Γ`.  `Division` has no state variable
for a frame formula to read, so the frame is `true`; `divide_returns` keeps the
storage.  No run is exhausted, which the diamond would accept. -/
theorem divide_total {Γ : Ctx} (x : Var) (res : Option (Idx Γ U)) :
    TotalSpec (CallRet.val .uint x res) divideBody req ens
      cdlIn![uint a, uint b, old, oldNet, uint res]{ true } := by
  refine ⟨fun σ hq => ?_, fun σ hq => ?_⟩
  · have hb := (holds_req σ).1 hq
    show Modality.diamond.afterRunTR _ (divideRun σ)
    rw [divide_run σ hb]
    exact ⟨⟨holds_ens σ hb, trivial⟩, nofun⟩
  · have hb := CloseS.uintRange (argB σ)
    exact ⟨.revert, divide_zero σ (by have := mt (holds_req σ).2 hq; omega), .inl rfl⟩

-- `req` and `ens` are the `requires` and `ensures` of the port's source.
open Lean Meta Elab in
run_elab do
  let .ok (r, e) := recSpecContractQ Division (mkConst ``Division) "divide"
    | throwError "divide has no contract"
  unless ← isDefEq r (mkConst ``req) do throwError "the port requires {r}"
  unless ← isDefEq e (mkConst ``ens) do throwError "the port ensures {e}"

end Solidity.Examples.TotalSpecs.Division

/-- info: 'Solidity.Examples.TotalSpecs.Division.divide_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.TotalSpecs.Division.divide_run
/-- info: 'Solidity.Examples.TotalSpecs.Division.divide_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.TotalSpecs.Division.divide_returns
/-- info: 'Solidity.Examples.TotalSpecs.Division.divide_turns_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.TotalSpecs.Division.divide_turns_return
/-- info: 'Solidity.Examples.TotalSpecs.Division.divide_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.TotalSpecs.Division.divide_zero
/-- info: 'Solidity.Examples.TotalSpecs.Division.divide_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.TotalSpecs.Division.divide_total
/-- info: 'Solidity.Examples.TotalSpecs.Division.divide_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.TotalSpecs.Division.divide_lt
