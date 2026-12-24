import Solidity.Examples.Benchmark.Algorithms.Fibonacci
import Solidity.Examples.TotalSpecs.Support
import Solidity.Taclets.Loops.LoopRun

/-!
# The Fibonacci loop: exact result, exact overflow bound

`fibonacci(n)` of `Examples/Benchmark/Algorithms/Fibonacci.lean`, whose
`NaturalSpec` the port records as unknown: `SpecExpr` applies no recursive
function.  Here the two halves of a total specification (`TotalSpec`) are
statements about `Prog.run`, their `requires` and `ensures` Lean propositions.

The loop computes `b = fib (i + 1)` beside `a = fib i`, one value past the
result, so `requires` is `fib (n + 1) < 2 ^ 256`, at `n = 0` too (`fib 1 = 1`).

* `loop_iterN`: the loop from its `i`-th head, by induction on `n - i`.
* `fibonacci_returns_of_adds`: `fib n` is returned if every addition fits.
* `fibonacci_total`: the two halves; `fibonacci_returns_iff`: the exact condition.
* `fibonacci_call_total`: the halves at a call `r = fibonacci(e)`.
* `returns_iff_le`: the body returns exactly for `n ≤ 369`.
* `fibonacci_totalSpec`: `TotalSpec` itself for `n <= 369`, with `ensures` and frame `true`.
* `result_fits_but_reverts`: at `n = 370` the result fits and the body reverts.
* `call_returns_iff_le`, `call_reverts_at_370`: the same two at a call.

**Exhaustion.** The diamond of `TotalSpec` accepts a run that ends
`exhausted`.  Nothing is accepted here: the normal half is an equation with
`.ok`, the other one with `.error .revert`, so no run of `fibonacci` is
exhausted, diverges or panics.  Gas is not modelled.
-/

namespace Solidity.Examples.TotalSpecs.Fibonacci

open scoped Scoped
open Solidity.Examples.Benchmark.Algorithms.Fibonacci
local instance : InContract := ⟨Fibonacci⟩

/-! ## The mathematical function -/

theorem fib_le_succ : (n : Nat) → fib n ≤ fib (n + 1)
  | 0 => Nat.zero_le _
  | n + 1 => Nat.le_add_right (fib (n + 1)) (fib n)

theorem fib_mono {m n : Nat} (h : m ≤ n) : fib m ≤ fib n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (fib_le_succ _)

/-- `fib` by two accumulators, linear in `n`. -/
def fibFast : (n : Nat) → (a : Nat := 0) → (b : Nat := 1) → Nat
  | 0, a, _ => a
  | n + 1, a, b => fibFast n b (a + b)

theorem fibFast_from : (k i : Nat) → fibFast k (fib i) (fib (i + 1)) = fib (i + k)
  | 0, _ => rfl
  | k + 1, i => by
    rw [fibFast, Nat.add_comm (fib i), show fib (i + 1) + fib i = fib (i + 1 + 1) from rfl,
      fibFast_from k (i + 1), Nat.add_right_comm, Nat.add_assoc]

theorem fibFast_eq (n : Nat) : fibFast n = fib n :=
  (fibFast_from n 0).trans (by rw [Nat.zero_add])

/-- Every addition `a + b` of the loop fits exactly where the last one does. -/
theorem adds_fit_iff (n : Nat) :
    (∀ i < n, fib i + fib (i + 1) < 2 ^ 256) ↔ fib (n + 1) < 2 ^ 256 := by
  constructor
  · intro h
    cases n with
    | zero => decide
    | succ n =>
      rw [show fib (n + 1 + 1) = fib (n + 1) + fib n from rfl, Nat.add_comm]
      exact h n (Nat.lt_succ_self n)
  · intro h i hi
    rw [Nat.add_comm]
    exact Nat.lt_of_le_of_lt (fib_mono (Nat.succ_le_succ hi)) h

/-! ## The program -/

def fibCall : Fml Fibonacci [] := dl!{ [ uint r = fibonacci(n); ] true }

/-- The callee's body, in its frame: the return variable and `n`. -/
abbrev body := call_part% 2 fibCall

/-- The locals at the loop's head: `i`, `b`, `a`, the return variable, `n`. -/
abbrev LoopCtx : Ctx := [.val .uint, .val .uint, .val .uint, .val .uint, .val .uint]

/-- `i < n` -/
def guard : Val Fibonacci LoopCtx .bool :=
  .binop .lt rfl rfl (.simple (.local .here)) (.simple (.local (.there (.there (.there (.there .here))))))

/-- `uint t = a + b; a = b; b = t; i++;` -/
def turn : Prog Fibonacci LoopCtx (.val .uint :: LoopCtx) :=
  .cons (.declLocal .uint (.fresh "se" 6) (some (.binop .add rfl rfl
      (.simple (.local (.there (.there .here)))) (.simple (.local (.there .here))))))
    (.cons (.assignLocal (.there (.there (.there .here))) (.simple (.local (.there (.there .here)))))
      (.cons (.assignLocal (.there (.there .here)) (.simple (.local .here)))
        (.cons (.incDec .postInc rfl (.local (.there .here))) .nil)))

/-- The elaborated body is the three declarations, the loop of `guard` and
`turn`, and the assignment of `a` to the return variable. -/
theorem body_shape : ∃ ann, body =
    .cons (.declLocal .uint (.fresh "se" 3) (some (.simple (.lit 0 rfl))))
      (.cons (.declLocal .uint (.fresh "se" 4) (some (.simple (.lit 1 rfl))))
        (.cons (.declLocal .uint (.fresh "se" 5) (some (.simple (.lit 0 rfl))))
          (.cons (.loop ann guard turn)
            (.cons (.assignLocal (.there (.there (.there .here)))
              (.simple (.local (.there (.there .here))))) .nil)))) := ⟨_, rfl⟩

variable (σ : State Fibonacci [.val .uint, .val .uint])

/-- The argument `n`, in the callee's frame. -/
def arg {rest : Ctx} (σ : State Fibonacci (.val .uint :: rest)) : Nat :=
  (σ.env.1 : PrimTy.uint.Denote).1.toNat

/-- The callee's frame `σ` with the loop's locals `i`, `b`, `a` on top. -/
def locals (i b a : PrimTy.uint.Denote) : State Fibonacci LoopCtx :=
  σ.withEnv (Δ := LoopCtx) (i, b, a, σ.env)

/-- The state at the loop's `i`-th head: `a = fib i`, `b = fib (i + 1)`. -/
def head (i : Nat) : State Fibonacci LoopCtx :=
  locals σ (uintD i) (uintD (fib (i + 1))) (uintD (fib i))

theorem uintD_nat {k : Nat} (h : k < 2 ^ 256) : (uintD k).1 = (k : Int) :=
  uintD_val (Int.natCast_nonneg k) (by omega)

theorem ofInt_fits {k : Nat} (h : k < 2 ^ 256) : PrimTy.ofInt? .uint (k : Int) = some (uintD k) := by
  have hr : PrimTy.uint.inRange (k : Int) = true := by
    simp only [PrimTy.inRange, decide_eq_true_eq]; omega
  simp only [uintD, PrimTy.ofInt?, hr, dite_true, Option.getD_some]

theorem ofInt_overflows {k : Nat} (h : ¬ k < 2 ^ 256) : PrimTy.ofInt? .uint (k : Int) = none := by
  have hr : PrimTy.uint.inRange (k : Int) = false := by
    simp only [PrimTy.inRange, decide_eq_false_iff_not]; omega
  simp only [PrimTy.ofInt?, hr, Bool.false_eq_true, dite_false]

/-! ## The loop -/

/-- A turn as the loop makes it (`TRun.loop`): the body, its scope left. -/
abbrev loopTurn (o : Out Fibonacci σ.H LoopCtx) : TRes (Out Fibonacci σ.H LoopCtx) :=
  (Prog.runR turn o.st).map fun o' => ⟨o'.st.drop turn.ext, o.ext.trans o'.ext⟩

theorem guard_run {i : Nat} (hi : i < 2 ^ 256) :
    guard.evalT (head σ i) = .ok (decide (i < arg (σ.drop (.push .refl)))) := by
  have h0 := uint_bounds σ.env.2.1
  show (Except.ok (decide ((uintD i).1 < (σ.env.2.1 : PrimTy.uint.Denote).1)) : TRes Bool) = _
  rw [uintD_nat hi]
  refine congrArg _ (decide_eq_decide.2 ?_)
  show _ ↔ i < (σ.env.2.1 : PrimTy.uint.Denote).1.toNat
  omega

/-- One turn from any values of the locals: a revert where `a + b` or `i + 1`
overflows, else `i, b, a := i + 1, a + b, b`. -/
theorem turn_run (i b a : PrimTy.uint.Denote) :
    loopTurn σ ⟨locals σ i b a, List.prefix_refl _⟩ =
      match PrimTy.ofInt? .uint (a.1 + b.1) with
      | none => .error .revert
      | some t =>
        match PrimTy.ofInt? .uint (i.1 + 1) with
        | none => .error .revert
        | some j => .ok ⟨locals σ j t b, List.prefix_refl _⟩ := by
  rcases σ with ⟨st, H, hp, env, net, bal, tx⟩
  simp only [loopTurn, locals, State.withEnv, turn, Prog.runR, TRun.seq, TRun.declLocal, Val.evalT,
    Simple.evalT, BinOp.shortT, BinOp.evalT, BinOp.evalNum, BinOp.arithInt, bind, Except.bind,
    Option.bind, TEnv.get]
  cases PrimTy.ofInt? .uint (a.1 + b.1) with
  | none => rfl
  | some t =>
    simp only [TRes.ofOpt, pure, Except.pure, TRun.assignLocal, Val.evalT, Simple.evalT, bind,
      Except.bind, TRun.incDec, OpLoc.bumpT, bumpT, IncDec.isIncrement, if_true, PrimTy.key]
    generalize hj : PrimTy.ofInt? .uint (Subtype.val (p := fun n => PrimTy.uint.inRange n = true)
      (TEnv.get (t := .val .uint) _ _) + 1) = j
    rw [show PrimTy.ofInt? .uint (i.1 + 1) = j from hj]
    cases j <;> rfl

/-- A step whose body halts halts so (`LoopRun.step_of` is the one that goes on). -/
theorem step_error {α : Type} {f : α → TRes α} {c : α → TRes Bool} {x : α} {e : THalt}
    (hc : c x = .ok true) (hf : f x = .error e) : TLoop.step f c x = .inr (.error e) := by
  simp only [TLoop.step, hc, hf]

/-- The loop's step at the `i`-th head, `i < n`: on to the next head if
`fib (i + 2)` fits, a revert otherwise. -/
theorem step_run {i : Nat} (hi : i < arg (σ.drop (.push .refl))) (hb : fib (i + 1) < 2 ^ 256) :
    TLoop.step (loopTurn σ) (fun o => guard.evalT o.st) ⟨head σ i, List.prefix_refl _⟩ =
      if fib (i + 2) < 2 ^ 256 then .inl ⟨head σ (i + 1), List.prefix_refl _⟩
      else .inr (.error .revert) := by
  have hn : arg (σ.drop (.push .refl)) < 2 ^ 256 := by
    have h0 := uint_bounds σ.env.2.1
    show (σ.env.2.1 : PrimTy.uint.Denote).1.toNat < _
    omega
  have hs : (uintD (fib i)).1 + (uintD (fib (i + 1))).1 = ((fib (i + 2) : Nat) : Int) := by
    rw [uintD_nat hb, uintD_nat (Nat.lt_of_le_of_lt (fib_le_succ i) hb),
      show fib (i + 2) = fib (i + 1) + fib i from rfl]
    omega
  have hj : (uintD i).1 + 1 = ((i + 1 : Nat) : Int) := by rw [uintD_nat (by omega)]; rfl
  have ht : loopTurn σ ⟨head σ i, List.prefix_refl _⟩ = _ := turn_run σ _ _ _
  rw [hs, hj, ofInt_fits (k := i + 1) (by omega)] at ht
  have hg := guard_run σ (i := i) (by omega)
  rw [decide_eq_true hi] at hg
  by_cases h : fib (i + 2) < 2 ^ 256
  · rw [if_pos h]
    rw [ofInt_fits h] at ht
    exact Taclets.LoopRun.step_of hg ht
  · rw [if_neg h]
    rw [ofInt_overflows h] at ht
    exact step_error hg ht

/-- **The loop from its `i`-th head** (`a = fib i`, `b = fib (i + 1)`), by
induction on `m = n - i`: it exits at the `n`-th head if `fib (n + 1)` fits, and
reverts otherwise, `fib` being monotone. -/
theorem loop_iterN : (m i : Nat) → i + m = arg (σ.drop (.push .refl)) → fib (i + 1) < 2 ^ 256 →
    TLoop.iterN (loopTurn σ) (fun o => guard.evalT o.st) (m + 1) ⟨head σ i, List.prefix_refl _⟩ =
      .inr (if fib (i + m + 1) < 2 ^ 256 then .ok ⟨head σ (i + m), List.prefix_refl _⟩
        else .error .revert)
  | 0, i, hm, hb => by
    have hn := uint_bounds σ.env.2.1
    have hi : i < 2 ^ 256 := by
      have : i = (σ.env.2.1 : PrimTy.uint.Denote).1.toNat := hm
      omega
    rw [Nat.add_zero, if_pos hb]
    simp only [TLoop.iterN, TLoop.step, guard_run σ hi, ← hm, Nat.add_zero, Nat.lt_irrefl,
      decide_false]
  | m + 1, i, hm, hb => by
    rw [TLoop.iterN, step_run σ (by omega) hb]
    by_cases h : fib (i + 2) < 2 ^ 256
    · rw [if_pos h]
      have ih := loop_iterN m (i + 1) (by omega) h
      rw [Nat.add_right_comm i 1 m] at ih
      exact ih
    · have hle : fib (i + 2) ≤ fib (i + (m + 1) + 1) := fib_mono (by omega)
      rw [if_neg h, if_neg (by omega)]

/-! ## The body -/

/-- The callee's frame as the call enters it: the return variable at `0`. -/
abbrev entry (σ : State Fibonacci [.val .uint]) : State Fibonacci [.val .uint, .val .uint] :=
  (CallRet.enterT (call_part% 1 fibCall) σ).st

theorem lit_uintD (k : Int) (hk) : PrimTy.ofLit .uint k hk = uintD k := by
  simp only [uintD, PrimTy.ofInt?, hk, dite_true, Option.getD_some]; rfl

/-- The body is its three declarations, then the loop, then `return a;`. -/
theorem body_split : ∃ ann, ∀ σ : State Fibonacci [.val .uint],
    (Prog.run (entry σ) body).map (fun o => o.st.drop body.ext) =
      (Stmt.run (head (entry σ) 0) (.loop ann guard turn)).map fun o =>
        o.st.withEnv (Δ := [.val .uint, .val .uint]) (o.st.env.2.2.1, o.st.env.2.2.2.2) := by
  obtain ⟨ann, hs⟩ := body_shape
  refine ⟨ann, fun σ => ?_⟩
  have h0 : head (entry σ) 0 = locals (entry σ) (PrimTy.ofLit .uint 0 rfl)
      (PrimTy.ofLit .uint 1 rfl) (PrimTy.ofLit .uint 0 rfl) := by
    rw [lit_uintD, lit_uintD]; rfl
  generalize head (entry σ) 0 = τ at h0
  subst h0
  rw [hs, Prog.run_cons_ok rfl, Prog.run_cons_ok rfl, Prog.run_cons_ok rfl]
  cases h : Stmt.run (locals (entry σ) (PrimTy.ofLit .uint 0 rfl)
      (PrimTy.ofLit .uint 1 rfl) (PrimTy.ofLit .uint 0 rfl)) (.loop ann guard turn) with
  | ok o => erw [Prog.run_cons_ok h]; rfl
  | error e => erw [Taclets.LoopRun.run_cons_error h]; rfl

/-- What `return a;` leaves of the loop's locals. -/
theorem ret_state (i b a : PrimTy.uint.Denote) :
    (locals σ i b a).withEnv (Δ := [.val .uint, .val .uint])
      ((locals σ i b a).env.2.2.1, (locals σ i b a).env.2.2.2.2) =
        (σ.drop (.push .refl)).push (t := .val .uint) a := rfl

/-- **The body's run**, from any state: a revert where `fib (n + 1)` does not
fit; otherwise it returns, its scope left, the state it was entered with and
the return variable `fib n`.  So storage, heap, ledger, funds and `n` are kept. -/
theorem body_run (σ : State Fibonacci [.val .uint]) :
    (Prog.run (entry σ) body).map (fun o => o.st.drop body.ext) =
      if fib (arg σ + 1) < 2 ^ 256 then .ok (σ.push (t := .val .uint) (uintD (fib (arg σ))))
      else .error .revert := by
  obtain ⟨ann, hs⟩ := body_split
  have hl : Stmt.run (head (entry σ) 0) (.loop ann guard turn) = _ :=
    TLoop.run_of_iterN (loop_iterN (entry σ) (arg σ) 0 (Nat.zero_add _) (by decide))
  rw [hs, hl, Nat.zero_add]
  by_cases h : fib (arg σ + 1) < 2 ^ 256
  · rw [if_pos h, if_pos h]
    exact congrArg Except.ok (ret_state (entry σ) _ _ _)
  · rw [if_neg h, if_neg h]; rfl

/-- The value of the return variable where the body returns. -/
def result {H : HTy} {Γf : Ctx} (o : Out Fibonacci H Γf) (h : Ext [.val .uint, .val .uint] Γf) : Nat :=
  ((o.st.drop h).env.1 : PrimTy.uint.Denote).1.toNat

/-- **`fibonacci`, totally specified at run level.**  Normal half: where
`fib (n + 1) < 2 ^ 256` the body returns, with the port's `NaturalSpec` and
the storage it was entered with.  Exceptional half: everywhere else it reverts,
with no data and no state left, so no write survives. -/
theorem fibonacci_total :
    (∀ σ : State Fibonacci [.val .uint], fib (arg σ + 1) < 2 ^ 256 →
      ∃ o, Prog.run (entry σ) body = .ok o ∧ NaturalSpec (arg σ) (result o body.ext) ∧
        o.st.storage = σ.storage) ∧
    (∀ σ : State Fibonacci [.val .uint], ¬ fib (arg σ + 1) < 2 ^ 256 →
      Prog.run (entry σ) body = .error .revert) := by
  constructor <;> intro σ h <;> have hr := body_run σ
  · rw [if_pos h] at hr
    cases ho : Prog.run (entry σ) body with
    | error e => rw [ho] at hr; cases hr
    | ok o =>
      rw [ho] at hr
      have hd : o.st.drop body.ext = σ.push (t := .val .uint) (uintD (fib (arg σ))) :=
        Except.ok.inj hr
      refine ⟨o, rfl, ?_, congrArg State.storage hd⟩
      show ((o.st.drop body.ext).env.1 : PrimTy.uint.Denote).1.toNat = _
      rw [hd]
      show (uintD (fib (arg σ))).1.toNat = _
      rw [uintD_nat (Nat.lt_of_le_of_lt (fib_le_succ _) h)]; rfl
  · rw [if_neg h] at hr
    cases ho : Prog.run (entry σ) body with
    | error e => rw [ho] at hr; exact congrArg _ (Except.error.inj hr)
    | ok o => rw [ho] at hr; cases hr

/-- `fib n` is returned whenever every addition of the loop fits. -/
theorem fibonacci_returns_of_adds (σ : State Fibonacci [.val .uint])
    (h : ∀ i < arg σ, fib i + fib (i + 1) < 2 ^ 256) :
    ∃ o, Prog.run (entry σ) body = .ok o ∧ result o body.ext = fib (arg σ) :=
  let ⟨o, ho, hv, _⟩ := fibonacci_total.1 σ ((adds_fit_iff _).1 h)
  ⟨o, ho, hv⟩

/-- **The success condition is exact.** -/
theorem fibonacci_returns_iff (σ : State Fibonacci [.val .uint]) :
    (∃ o, Prog.run (entry σ) body = .ok o) ↔ fib (arg σ + 1) < 2 ^ 256 := by
  refine ⟨fun ⟨o, ho⟩ => Decidable.byContradiction fun h => ?_, fun h => ?_⟩
  · rw [fibonacci_total.2 σ h] at ho; cases ho
  · exact (fibonacci_total.1 σ h).imp fun _ h => h.1

/-! ## A call -/

/-- **The halves at a call** `x = fibonacci(e);`, from any context, `e`
evaluated to `n`: the call returns with `x == fib n` and the storage kept where
`fib (n + 1)` fits, and reverts everywhere else. -/
theorem fibonacci_call_total {Γ : Ctx} (σ : State Fibonacci Γ) (f : Name) (r : Var)
    (x : Idx Γ (.val .uint)) {args : Args Fibonacci Γ [.val .uint]}
    {a : TEnv Fibonacci σ.H [.val .uint]} (ha : args.evalT σ = .ok a) :
    let n := arg (σ.withEnv a)
    let run := Stmt.run σ (.call f args (.val .uint r (some x)) body)
    (fib (n + 1) < 2 ^ 256 →
      ∃ o, run = .ok o ∧ NaturalSpec n (TEnv.get x o.st.env : PrimTy.uint.Denote).1.toNat ∧
        o.st.storage = σ.storage) ∧
    (¬ fib (n + 1) < 2 ^ 256 → run = .error .revert) := by
  intro n run
  have hrun : run = TRun.callFrom (.val .uint r (some x)) body.ext body.runR σ
      ⟨entry (σ.withEnv a), List.prefix_refl _⟩ := by
    show TRun.call (ps := [.val .uint]) (rs := [.val .uint]) args _ body.ext body.runR σ = _
    rw [TRun.call_eq, ha]; rfl
  constructor <;> intro h
  · obtain ⟨o, ho, hv, hs⟩ := fibonacci_total.1 (σ.withEnv a) h
    refine ⟨_, hrun.trans (by unfold TRun.callFrom; rw [show body.runR _ = _ from ho]; rfl), ?_, hs⟩
    refine Eq.trans (congrArg (fun v : PrimTy.uint.Denote => v.1.toNat) ?_) hv
    exact TEnv.get_set x _ _
  · rw [hrun]; unfold TRun.callFrom
    rw [show body.runR _ = _ from fibonacci_total.2 (σ.withEnv a) h]; rfl

/-! ## The bound, computed -/

theorem fib_fits_iff (n : Nat) : fib (n + 1) < 2 ^ 256 ↔ n ≤ 369 := by
  have h1 : fib 370 < 2 ^ 256 := by rw [← fibFast_eq]; decide +kernel
  have h2 : ¬ fib 371 < 2 ^ 256 := by rw [← fibFast_eq]; decide +kernel
  constructor
  · intro h
    refine Nat.le_of_not_lt fun hn => h2 (Nat.lt_of_le_of_lt (fib_mono ?_) h)
    omega
  · exact fun hn => Nat.lt_of_le_of_lt (fib_mono (by omega)) h1

/-- **The largest `n` for which `fibonacci` returns is `369`.** -/
theorem returns_iff_le (σ : State Fibonacci [.val .uint]) :
    (∃ o, Prog.run (entry σ) body = .ok o) ↔ arg σ ≤ 369 :=
  (fibonacci_returns_iff σ).trans (fib_fits_iff _)

/-- **At `n = 370` the result fits a `uint256`, but the body reverts**: the
value past the result does not fit. -/
theorem result_fits_but_reverts : fib 370 < 2 ^ 256 ∧
    ∀ σ : State Fibonacci [.val .uint], arg σ = 370 → Prog.run (entry σ) body = .error .revert := by
  refine ⟨(fib_fits_iff 369).2 (Nat.le_refl _), fun σ h => fibonacci_total.2 σ fun hf => ?_⟩
  exact absurd ((fib_fits_iff _).1 hf) (by omega)

section Call

variable {Γ : Ctx} (σ : State Fibonacci Γ) (f : Name) (r : Var) (x : Idx Γ (.val .uint))
  {args : Args Fibonacci Γ [.val .uint]} {a : TEnv Fibonacci σ.H [.val .uint]}
  (ha : args.evalT σ = .ok a)

include ha

/-- `x = fibonacci(e);` returns exactly where `e` is at most `369`. -/
theorem call_returns_iff_le :
    (∃ o, Stmt.run σ (.call f args (.val .uint r (some x)) body) = .ok o) ↔
      arg (σ.withEnv a) ≤ 369 := by
  have h := fibonacci_call_total σ f r x ha
  rw [← fib_fits_iff]
  refine ⟨fun ⟨o, ho⟩ => Decidable.byContradiction fun hn => ?_, fun hf => (h.1 hf).imp fun _ h => h.1⟩
  exact nomatch ho.symm.trans (h.2 hn)

/-- `x = fibonacci(e);` reverts where `e` is `370`, though `fib 370` fits. -/
theorem call_reverts_at_370 (hn : arg (σ.withEnv a) = 370) :
    Stmt.run σ (.call f args (.val .uint r (some x)) body) = .error .revert :=
  (fibonacci_call_total σ f r x ha).2 fun hf => absurd ((fib_fits_iff _).1 hf) (by omega)

end Call

/-- `TotalSpec` itself, its `requires` the bound as a literal.  A `Fml` cannot name
`fib`, so `ensures` and the frame are `true`: where `n <= 369` the body returns
(exhaustion aside, the diamond's reading), otherwise it reverts.  The value and the
storage are `fibonacci_total`'s. -/
theorem fibonacci_totalSpec :
    TotalSpec (call_part% 1 fibCall) body
      cdlIn![uint se1]{ se1 <= 369 }
      cdlIn![uint se1, old, oldNet, uint r]{ true }
      cdlIn![uint se1, old, oldNet, uint r]{ true } := by
  have hq (σ : State Fibonacci [.val .uint]) :
      holds σ cdlIn![uint se1]{ se1 <= 369 } ↔ fib (arg σ + 1) < 2 ^ 256 := by
    rw [fib_fits_iff]
    have h0 := uint_bounds σ.env.1
    refine Iff.trans (b := (σ.env.1 : PrimTy.uint.Denote).1 ≤ 369) ?_
      (show _ ↔ (σ.env.1 : PrimTy.uint.Denote).1.toNat ≤ 369 by omega)
    show some (decide ((σ.env.1 : PrimTy.uint.Denote).1 ≤ 369)) = some true ↔ _
    rw [Option.some.injEq, decide_eq_true_iff]
  constructor
  · intro σ h
    obtain ⟨o, ho, _⟩ := fibonacci_total.1 σ ((hq σ).1 h)
    show Modality.diamond.afterRunTR _ (Except.map _ (Prog.run (entry σ) body))
    rw [ho]
    exact ⟨⟨trivial, trivial⟩, fun h => nomatch h⟩
  · exact fun σ h => ⟨_, fibonacci_total.2 σ (mt (hq σ).2 h), .inl rfl⟩

end Solidity.Examples.TotalSpecs.Fibonacci

open Solidity.Examples.TotalSpecs.Fibonacci

/-- info: 'Solidity.Examples.TotalSpecs.Fibonacci.fibonacci_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fibonacci_total
/-- info: 'Solidity.Examples.TotalSpecs.Fibonacci.fibonacci_returns_of_adds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fibonacci_returns_of_adds
/-- info: 'Solidity.Examples.TotalSpecs.Fibonacci.fibonacci_returns_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fibonacci_returns_iff
/-- info: 'Solidity.Examples.TotalSpecs.Fibonacci.fibonacci_call_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fibonacci_call_total
/-- info: 'Solidity.Examples.TotalSpecs.Fibonacci.returns_iff_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms returns_iff_le
/-- info: 'Solidity.Examples.TotalSpecs.Fibonacci.result_fits_but_reverts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms result_fits_but_reverts
/-- info: 'Solidity.Examples.TotalSpecs.Fibonacci.fibonacci_totalSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fibonacci_totalSpec
/-- info: 'Solidity.Examples.TotalSpecs.Fibonacci.call_returns_iff_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms call_returns_iff_le
/-- info: 'Solidity.Examples.TotalSpecs.Fibonacci.call_reverts_at_370' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms call_reverts_at_370
