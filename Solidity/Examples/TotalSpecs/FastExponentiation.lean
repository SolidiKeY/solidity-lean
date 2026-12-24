import Solidity.Examples.Benchmark.Algorithms.FastExponentiation
import Solidity.Examples.TotalSpecs.Support
import Solidity.Semantics.RunFuel

/-!
# Total specification of exponentiation by squaring, at run level

`power` of `Examples/Benchmark/Algorithms/FastExponentiation.lean`.  Its
`requires` is `base ^ exponent < 2 ^ 256`, which no clause writes, so the two
halves of `TotalSpec` are stated over typed states (`RunTotalSpec`).

* `square_step`: over `Nat`, one turn keeps `r * x ^ e`.
* `power_total`: where the power fits, the body returns it and leaves
  everything but its return variable as it was; elsewhere it reverts.
* `power_naturalSpec`, `power_keeps_storage`, `power_returns_iff`: the port's
  `NaturalSpec`, the storage kept, and the exact success condition.
* `power_zero_zero`: `0 ^ 0 = 1`.
* `returns_255`, `reverts_256`: the controls at base `2`, by evaluation.

**Exhaustion.** The diamond of `TotalSpec` accepts a run that exhausts a
resource.  The normal half here does not: the run is `.ok`, so it neither
exhausts nor diverges, and the exceptional half is `.revert` itself.
`RunTotalSpec.toTotalSpec` is the link to `TotalSpec`, for a `requires` and
`ensures` that formulas do write.
-/

namespace Solidity.Examples.TotalSpecs.FastExponentiation

open scoped Scoped
open Solidity.Examples.Benchmark.Algorithms.FastExponentiation
local instance : InContract := ⟨FastExponentiation⟩

/-! ## Total specifications over typed states -/

section RunTotalSpec

variable {C : Contract} {Γ rs Γ' ps Γf : Ctx}

/-- **The two halves of a total specification at run level**: from a frame
in `req` the body returns, its locals popped, in a frame `ens` relates to the
first; from any other it reverts. -/
structure RunTotalSpec (ret : CallRet Γ rs Γ') (body : Prog C (rs ++ ps) Γf)
    (req : State C ps → Prop) (ens : State C ps → State C (rs ++ ps) → Prop) : Prop where
  normal : ∀ σ, req σ → ∃ o, Prog.run (ret.enterT σ).st body = .ok o ∧ ens σ (o.st.drop body.ext)
  revert : ∀ σ, ¬ req σ → Prog.run (ret.enterT σ).st body = .error .revert

/-- Where formulas say `req` and follow from `ens`, the run-level halves give
the `TotalSpec`. -/
theorem RunTotalSpec.toTotalSpec {ret : CallRet Γ rs Γ'} {body : Prog C (rs ++ ps) Γf}
    {req : State C ps → Prop} {ens : State C ps → State C (rs ++ ps) → Prop}
    (h : RunTotalSpec ret body req ens) {φ : Fml C ps} {ψ frame : Fml C (rs ++ (Olds ++ ps))}
    (hφ : ∀ σ, holds σ φ ↔ req σ)
    (hψ : ∀ σ τ, ens σ τ → holds (τ.withOlds rs σ.net σ.storage) (.and ψ frame)) :
    TotalSpec ret body φ ψ frame where
  normal σ hσ := by
    obtain ⟨o, ho, he⟩ := h.normal σ ((hφ σ).1 hσ)
    rw [ho]
    exact ⟨hψ σ _ he, nofun⟩
  revert σ hσ := ⟨.revert, h.revert σ (mt (hφ σ).2 hσ), .inl rfl⟩

end RunTotalSpec

/-! ## The invariant over `Nat` -/

/-- **The invariant step**: `r * x ^ e` is kept when `e` is halved, `r`
takes the odd factor and `x` is squared. -/
theorem square_step (r x e : Nat) :
    (if e % 2 = 1 then r * x else r) * (x * x) ^ (e / 2) = r * x ^ e := by
  have h : x ^ e = (x * x) ^ (e / 2) * x ^ (e % 2) := by
    rw [← Nat.pow_two, ← Nat.pow_mul, ← Nat.pow_add, Nat.div_add_mod]
  rcases Nat.mod_two_eq_zero_or_one e with he | he <;> rw [h, he]
  · simp
  · rw [if_pos rfl, Nat.pow_one, Nat.mul_assoc, Nat.mul_comm x]

/-- The step where the last square is skipped: at `e / 2 = 0` the power does
not read `x`. -/
theorem square_step_skip (r x e : Nat) :
    (if e % 2 = 1 then r * x else r) * (if 0 < e / 2 then x * x else x) ^ (e / 2) = r * x ^ e := by
  rw [← square_step r x e]
  by_cases h : 0 < e / 2
  · rw [if_pos h]
  · rw [show e / 2 = 0 by omega, Nat.pow_zero, Nat.pow_zero]

/-- What `r` and `x` hold after a turn from `r`, `x` and `e`. -/
abbrev nextR (r x e : Nat) : Nat := if e % 2 = 1 then r * x else r
abbrev nextX (x e : Nat) : Nat := if 0 < e / 2 then x * x else x

/-- The next `r` is bounded by the power: where it does not fit, the power
does not either. -/
theorem nextR_le {r x e : Nat} (hx : 0 < x) : nextR r x e ≤ r * x ^ e := by
  rw [← square_step r x e]
  exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.mul_pos hx hx))

/-- A square that is not skipped (`0 < e / 2`) is bounded by the power.  The
skipped one need not be: at `base = 2`, `exponent = 255` it is `2 ^ 256`. -/
theorem square_le {r x e : Nat} (he : 0 < e / 2) (hr : 0 < r) (hx : 0 < x) :
    x * x ≤ r * x ^ e := by
  rw [← Nat.pow_two]
  exact Nat.le_trans (Nat.pow_le_pow_right hx (by omega)) (Nat.le_mul_of_pos_left _ hr)

/-! ## The program -/

/-- `uint r = power(b, n);`, the call the body is read from. -/
def powerCall : Fml FastExponentiation [] := dl!{ [ uint r = power(b, n); ] true }

/-- The locals `e`, `x`, `r`, the return variable, `exponent` and `base`. -/
abbrev LoopCtx : Ctx := [.val .uint, .val .uint, .val .uint, .val .uint, .val .uint, .val .uint]

/-- `e % 2 == 1` -/
def oddGuard : Val FastExponentiation LoopCtx .bool :=
  .binop .eqB rfl rfl (.binop .mod rfl rfl (.simple (.local .here)) (.simple (.lit 2 rfl)))
    (.simple (.lit 1 rfl))

/-- `if (e % 2 == 1) { r *= x; }` -/
def oddStmt : Stmt FastExponentiation LoopCtx LoopCtx :=
  .ite oddGuard
    (.cons (.opAssign .mul rfl rfl (.local (.there (.there .here)))
      (.simple (.local (.there .here)))) .nil) .nil

/-- `e = e / 2;` -/
def halveStmt : Stmt FastExponentiation LoopCtx LoopCtx :=
  .assignLocal .here (.binop .div rfl rfl (.simple (.local .here)) (.simple (.lit 2 rfl)))

/-- `e > 0` -/
def guard : Val FastExponentiation LoopCtx .bool :=
  .binop .gt rfl rfl (.simple (.local .here)) (.simple (.lit 0 rfl))

/-- `if (e > 0) { x *= x; }` -/
def squareStmt : Stmt FastExponentiation LoopCtx LoopCtx :=
  .ite guard (.cons (.opAssign .mul rfl rfl (.local (.there .here))
    (.simple (.local (.there .here)))) .nil) .nil

/-- The loop of `power`, its annotation included. -/
def loopStmt : Stmt FastExponentiation LoopCtx LoopCtx :=
  .loop (.inv (.binop .le rfl rfl (.simple (.local .here))
      (.simple (.local (.there (.there (.there (.there .here))))))) (some (.simple (.local .here))) false [])
    guard (.cons oddStmt (.cons halveStmt (.cons squareStmt .nil)))

/-! ## One turn -/

theorem ofInt?_nat (n : Nat) :
    PrimTy.uint.ofInt? (n : Int) = if n < 2 ^ 256 then some (uintOfNat n) else none := by
  split
  · next h =>
    rw [PrimTy.ofInt?, dif_pos (lenU_inRange h)]
    exact congrArg some (Subtype.ext (uintOfNat_val h).symm)
  · next h =>
    have hr : ¬ PrimTy.uint.inRange n = true := by
      simp only [PrimTy.inRange, decide_eq_true_eq]; omega
    rw [PrimTy.ofInt?, dif_neg hr]

theorem mul_eval {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    compoundT .mul .uint (uintOfNat a).1 (uintOfNat b).1 =
      if a * b < 2 ^ 256 then some (uintOfNat (a * b)) else none := by
  have h (x y : Int) : compoundT .mul .uint x y = PrimTy.uint.ofInt? (x * y) := rfl
  rw [h, uintOfNat_val ha, uintOfNat_val hb, ← Int.natCast_mul]
  exact ofInt?_nat _

section Turn

/-- The state of the loop over the callee's frame `σ`. -/
def locals (σ : State FastExponentiation [.val .uint, .val .uint, .val .uint]) (r x e : Nat) :
    State FastExponentiation LoopCtx :=
  ((σ.push (t := .val .uint) (uintOfNat r)).push (t := .val .uint) (uintOfNat x)).push
    (t := .val .uint) (uintOfNat e)

variable {σ : State FastExponentiation [.val .uint, .val .uint, .val .uint]} {r x e : Nat}

theorem guard_eval (he : e < 2 ^ 256) : guard.evalT (locals σ r x e) = .ok (decide (0 < e)) := by
  show Except.ok (decide ((0 : Int) < (uintOfNat e).1)) = _
  rw [uintOfNat_val he]
  simp

theorem half_eval (he : e < 2 ^ 256) :
    (Val.binop .div rfl rfl (.simple (.local .here)) (.simple (.lit 2 rfl)) :
      Val FastExponentiation LoopCtx .uint).evalT (locals σ r x e) = .ok (uintOfNat (e / 2)) := by
  show TRes.ofOpt (PrimTy.uint.ofInt? (Int.tdiv (uintOfNat e).1 2)) = _
  rw [uintOfNat_val he, show Int.tdiv (e : Int) 2 = ((e / 2 : Nat) : Int) from rfl, ofInt?_nat,
    if_pos (by omega)]
  rfl

theorem odd_eval (he : e < 2 ^ 256) : oddGuard.evalT (locals σ r x e) = .ok (decide (e % 2 = 1)) := by
  show ((TRes.ofOpt (PrimTy.uint.ofInt? (Int.tmod (uintOfNat e).1 2))).bind fun v =>
    Except.ok (decide (v.1 = 1)) : TRes Bool) = _
  rw [uintOfNat_val he, show Int.tmod (e : Int) 2 = ((e % 2 : Nat) : Int) from rfl, ofInt?_nat,
    if_pos (by omega)]
  show Except.ok (decide ((uintOfNat (e % 2)).1 = 1)) = _
  rw [uintOfNat_val (by omega)]
  exact congrArg Except.ok (decide_eq_decide.2 (by omega))

theorem odd_run (hr : r < 2 ^ 256) (hx : x < 2 ^ 256) (he : e < 2 ^ 256) :
    Stmt.runSt (locals σ r x e) oddStmt =
      if nextR r x e < 2 ^ 256 then .ok (locals σ (nextR r x e) x e) else .error .revert := by
  rw [oddStmt, Stmt.runSt_ite, odd_eval he]
  by_cases h : e % 2 = 1
  · rw [nextR, if_pos h, decide_eq_true h]
    show (Prog.runSt _ _).map _ = _
    rw [Prog.runSt_single]
    show ((((TRes.ofOpt (compoundT .mul .uint (uintOfNat r).1 (uintOfNat x).1)).bind fun v =>
      .ok ⟨(locals σ r x e).setLocal (.there (.there .here)) v, List.prefix_refl _⟩ :
        TRes (Out _ _ _)).map (·.st)).map _) = _
    rw [mul_eval hr hx]
    split <;> rfl
  · rw [nextR, if_neg h, decide_eq_false h, if_pos hr]
    rfl

theorem halve_run (he : e < 2 ^ 256) :
    Stmt.runSt (locals σ r x e) halveStmt = .ok (locals σ r x (e / 2)) := by
  show ((Val.evalT _ _).bind _ : TRes (Out _ _ _)).map _ = _
  rw [half_eval he]
  rfl

theorem square_run (hx : x < 2 ^ 256) (he : e / 2 < 2 ^ 256) :
    Stmt.runSt (locals σ r x (e / 2)) squareStmt =
      if nextX x e < 2 ^ 256 then .ok (locals σ r (nextX x e) (e / 2)) else .error .revert := by
  rw [squareStmt, Stmt.runSt_ite, guard_eval he]
  by_cases h : 0 < e / 2
  · rw [nextX, if_pos h, decide_eq_true h]
    show (Prog.runSt _ _).map _ = _
    rw [Prog.runSt_single]
    show ((((TRes.ofOpt (compoundT .mul .uint (uintOfNat x).1 (uintOfNat x).1)).bind fun v =>
      .ok ⟨(locals σ r x (e / 2)).setLocal (.there .here) v, List.prefix_refl _⟩ :
        TRes (Out _ _ _)).map (·.st)).map _) = _
    rw [mul_eval hx hx]
    split <;> rfl
  · rw [nextX, if_neg h, decide_eq_false h, if_pos hx]
    rfl

/-- One turn: the next `r` or the next `x` does not fit and it reverts, or
the loop goes on from both and `e / 2`. -/
theorem loop_turn (hr : r < 2 ^ 256) (hx : x < 2 ^ 256) (he : e < 2 ^ 256) (h0 : 0 < e) :
    Stmt.runSt (locals σ r x e) loopStmt =
      if nextR r x e < 2 ^ 256 ∧ nextX x e < 2 ^ 256 then
        Stmt.runSt (locals σ (nextR r x e) (nextX x e) (e / 2)) loopStmt
      else .error .revert := by
  rw [loopStmt, Stmt.runSt_loop_unfold, guard_eval he, decide_eq_true h0]
  show ((Prog.runSt _ _).map _).bind _ = _
  rw [Prog.runSt_cons, odd_run hr hx he]
  by_cases h1 : nextR r x e < 2 ^ 256
  · rw [if_pos h1]
    show ((Prog.runSt _ _).map _).bind _ = _
    rw [Prog.runSt_cons, halve_run he]
    show ((Prog.runSt _ _).map _).bind _ = _
    rw [Prog.runSt_single, square_run hx (by omega)]
    by_cases h2 : nextX x e < 2 ^ 256
    · rw [if_pos h2, if_pos ⟨h1, h2⟩]
      rfl
    · rw [if_neg h2, if_neg fun h => h2 h.2]
      rfl
  · rw [if_neg h1, if_neg fun h => h1 h.1]
    rfl

/-- **The loop**, by induction on the variant `e`: it ends with `r` the
power where that fits, and reverts elsewhere.  `r` is positive unless `x` is
`0`, so a square that does not fit is a factor of the power. -/
theorem loop_run : ∀ {e r x : Nat}, r < 2 ^ 256 → x < 2 ^ 256 → e < 2 ^ 256 → (0 < x → 0 < r) →
    if r * x ^ e < 2 ^ 256 then
      ∃ x', Stmt.runSt (locals σ r x e) loopStmt = .ok (locals σ (r * x ^ e) x' 0)
    else Stmt.runSt (locals σ r x e) loopStmt = .error .revert := by
  intro e
  induction e using Nat.strongRecOn with
  | ind e ih =>
  intro r x hr hx he hpos
  rcases Nat.eq_zero_or_pos e with rfl | h0
  · rw [Nat.pow_zero, Nat.mul_one, if_pos hr]
    refine ⟨x, ?_⟩
    rw [loopStmt, Stmt.runSt_loop_unfold, guard_eval he]
    rfl
  · rw [loop_turn hr hx he h0]
    by_cases h : nextR r x e < 2 ^ 256 ∧ nextX x e < 2 ^ 256
    · rw [if_pos h, ← square_step_skip r x e]
      refine ih (e / 2) (by omega) h.1 h.2 (by omega) fun hx' => ?_
      have hx0 : 0 < x := Nat.pos_of_ne_zero fun h => by subst h; simp at hx'
      split
      · exact Nat.mul_pos (hpos hx0) hx0
      · exact hpos hx0
    · rw [if_neg h, if_neg]
      intro hfit
      rcases Nat.eq_zero_or_pos x with rfl | hx0
      · apply h
        constructor <;> simp only [nextR, nextX] <;> split <;> omega
      · refine h ⟨Nat.lt_of_le_of_lt (nextR_le hx0) hfit, ?_⟩
        unfold nextX
        split
        · next h2 => exact Nat.lt_of_le_of_lt (square_le h2 (hpos hx0) hx0) hfit
        · exact hx

end Turn

/-! ## The function -/

/-- The parameters of `power`: `exponent`, then `base`. -/
abbrev Params : Ctx := [.val .uint, .val .uint]

/-- The return variable of `power`, as its call declares it. -/
abbrev powerRet := call_part% 1 powerCall
/-- The body of `power`, as the port elaborates it. -/
abbrev powerBody := call_part% 2 powerCall

/-- The port's body is the program above, declaration by declaration. -/
theorem powerBody_shape : powerBody =
    .cons (.declLocal .uint (.fresh "se" 4) (some (.simple (.lit 1 rfl))))
      (.cons (.declLocal .uint (.fresh "se" 5)
          (some (.simple (.local (.there (.there (.there .here)))))))
        (.cons (.declLocal .uint (.fresh "se" 6)
            (some (.simple (.local (.there (.there (.there .here)))))))
          (.cons loopStmt (.cons (.assignLocal (.there (.there (.there .here)))
            (.simple (.local (.there (.there .here))))) .nil)))) := rfl

/-- `base` and `exponent` of a frame, as natural numbers. -/
def baseOf (σ : State FastExponentiation Params) : Nat :=
  (TEnv.get (.there .here) σ.env : PrimTy.uint.Denote).1.toNat
def exponentOf (σ : State FastExponentiation Params) : Nat :=
  (TEnv.get .here σ.env : PrimTy.uint.Denote).1.toNat
/-- The return variable of a frame `power` leaves. -/
def resultOf (τ : State FastExponentiation (.val .uint :: Params)) : Nat :=
  (TEnv.get .here τ.env : PrimTy.uint.Denote).1.toNat

theorem uint_toNat (v : PrimTy.uint.Denote) : v.1.toNat < 2 ^ 256 ∧ v = uintOfNat v.1.toNat := by
  have hv := v.2
  simp only [PrimTy.inRange, decide_eq_true_eq] at hv
  have h : v.1.toNat < 2 ^ 256 := by omega
  exact ⟨h, Subtype.ext (by rw [uintOfNat_val h]; omega)⟩

/-- The body as its loop: the loop starts at `r = 1`, `x = base`, `e = exponent`. -/
theorem body_run (σ : State FastExponentiation Params) :
    Prog.runSt (powerRet.enterT σ).st powerBody =
      (Stmt.runSt (locals (powerRet.enterT σ).st 1 (baseOf σ) (exponentOf σ)) loopStmt).bind
        fun τ => .ok (τ.setLocal (.there (.there (.there .here)))
          (TEnv.get (.there (.there .here)) τ.env)) := by
  have hs : locals (powerRet.enterT σ).st 1 (baseOf σ) (exponentOf σ) =
      (((powerRet.enterT σ).st.push (t := .val .uint) (uintOfNat 1)).push (t := .val .uint)
        (TEnv.get (.there .here) σ.env)).push (t := .val .uint) (TEnv.get .here σ.env) := by
    unfold locals baseOf exponentOf
    rw [← (uint_toNat _).2, ← (uint_toNat _).2]
  rw [powerBody_shape, hs, Prog.runSt_cons, Stmt.runSt_declLocal]
  show Prog.runSt _ _ = _
  rw [Prog.runSt_cons, Stmt.runSt_declLocal]
  show Prog.runSt _ _ = _
  rw [Prog.runSt_cons, Stmt.runSt_declLocal]
  show Prog.runSt _ _ = _
  rw [Prog.runSt_cons]
  rfl

/-- **`power` meets its total specification.**  `requires base ^ exponent <
2 ^ 256`: the body returns `base ^ exponent`, everything else as it was
entered (storage, memory, ledger, parameters).  Elsewhere it reverts. -/
theorem power_total : RunTotalSpec powerRet powerBody
    (fun σ => baseOf σ ^ exponentOf σ < 2 ^ 256)
    (fun σ τ => τ = σ.push (t := .val .uint) (uintOfNat (baseOf σ ^ exponentOf σ))) := by
  have key (σ : State FastExponentiation Params) :=
    loop_run (σ := (powerRet.enterT σ).st) (r := 1) (x := baseOf σ) (e := exponentOf σ) (by decide)
      (uint_toNat (TEnv.get (.there .here) σ.env)).1 (uint_toNat (TEnv.get .here σ.env)).1
      (fun _ => Nat.one_pos)
  constructor
  · intro σ hσ
    have h := key σ
    rw [Nat.one_mul, if_pos hσ] at h
    obtain ⟨x', h⟩ := h
    have hb := body_run σ
    rw [h] at hb
    unfold Prog.runSt at hb
    revert hb
    cases Prog.run (powerRet.enterT σ).st powerBody with
    | error => exact nofun
    | ok o =>
      intro hb
      exact ⟨o, rfl, congrArg (State.drop powerBody.ext) (Except.ok.inj hb)⟩
  · intro σ hσ
    have h := key σ
    rw [Nat.one_mul, if_neg hσ] at h
    have hb := body_run σ
    rw [h] at hb
    unfold Prog.runSt at hb
    revert hb
    cases Prog.run (powerRet.enterT σ).st powerBody with
    | error => exact fun hb => congrArg _ (Except.error.inj hb)
    | ok => exact nofun

/-! ## What it says -/

section Use

variable {σ : State FastExponentiation Params}

/-- **The success condition is exact**: `power` returns if and only if the
power fits. -/
theorem power_returns_iff : (∃ o, Prog.run (powerRet.enterT σ).st powerBody = .ok o) ↔
    baseOf σ ^ exponentOf σ < 2 ^ 256 := by
  constructor
  · intro ⟨o, ho⟩
    refine Decidable.byContradiction fun h => ?_
    rw [power_total.revert σ h] at ho
    cases ho
  · intro h
    obtain ⟨o, ho, _⟩ := power_total.normal σ h
    exact ⟨o, ho⟩

/-- What a run of `power` that returns leaves. -/
theorem power_leaves {o} (ho : Prog.run (powerRet.enterT σ).st powerBody = .ok o) :
    o.st.drop powerBody.ext =
      σ.push (t := .val .uint) (uintOfNat (baseOf σ ^ exponentOf σ)) := by
  obtain ⟨o', ho', h⟩ := power_total.normal σ (power_returns_iff.1 ⟨o, ho⟩)
  rw [ho] at ho'
  cases ho'
  exact h

/-- **The port's `NaturalSpec`** of every run that returns. -/
theorem power_naturalSpec {o} (ho : Prog.run (powerRet.enterT σ).st powerBody = .ok o) :
    NaturalSpec (baseOf σ) (exponentOf σ) (resultOf (o.st.drop powerBody.ext)) := by
  rw [power_leaves ho]
  show (uintOfNat _).1.toNat = _
  rw [uintOfNat_val (power_returns_iff.1 ⟨o, ho⟩), Int.toNat_natCast]

/-- **The storage is kept** by every run that returns; one that reverts
returns no state. -/
theorem power_keeps_storage {o} (ho : Prog.run (powerRet.enterT σ).st powerBody = .ok o) :
    o.st.storage = σ.storage :=
  congrArg State.storage (power_leaves ho)

/-- `0 ^ 0 = 1`: `power(0, 0)` returns `1`. -/
theorem power_zero_zero (hb : baseOf σ = 0) (he : exponentOf σ = 0) :
    ∃ o, Prog.run (powerRet.enterT σ).st powerBody = .ok o ∧
      resultOf (o.st.drop powerBody.ext) = 1 := by
  obtain ⟨o, ho⟩ := (power_returns_iff (σ := σ)).2 (by rw [hb, he]; decide)
  refine ⟨o, ho, (power_naturalSpec ho).trans ?_⟩
  rw [hb, he]

end Use

/-! ## Controls

Runs from the initial store with a bound of nine turns, evaluated by the
kernel and not read off `power_total`. -/

/-- `power(2, n)` entered from the initial store. -/
def enter2 (n : PrimTy.uint.Denote) : State FastExponentiation (.val .uint :: Params) :=
  (powerRet.enterT ((State.init FastExponentiation).withEnv (Δ := Params) (n, uintOfNat 2, ()))).st

/-- `power(2, 255)` returns `2 ^ 255`.  At the last turn `x = 2 ^ 128`, so
the square it skips would not fit. -/
theorem returns_255 : ∃ o, Prog.run (enter2 (uintOfNat 255)) powerBody = .ok o ∧
    resultOf (o.st.drop powerBody.ext) = 2 ^ 255 := by
  have hF : ((Prog.runF 9 powerBody (enter2 (uintOfNat 255))).toOption.map fun o =>
      resultOf (o.st.drop powerBody.ext)) = some (2 ^ 255) := by decide +kernel
  rcases Prog.runF_approx 9 powerBody (enter2 (uintOfNat 255)) with h | h
  · rw [h] at hF; cases hF
  · rw [h] at hF
    revert hF
    show Option.map _ (Except.toOption (Prog.run _ _)) = _ → _
    cases Prog.run (enter2 (uintOfNat 255)) powerBody with
    | error => exact nofun
    | ok o => exact fun hF => ⟨o, rfl, Option.some.inj hF⟩

/-- `power(2, 256)` reverts. -/
theorem reverts_256 : Prog.run (enter2 (uintOfNat 256)) powerBody = .error .revert := by
  have hF : (Prog.runF 9 powerBody (enter2 (uintOfNat 256))).halt? = some .revert := by
    decide +kernel
  rcases Prog.runF_approx 9 powerBody (enter2 (uintOfNat 256)) with h | h
  · rw [h] at hF; cases hF
  · rw [h] at hF
    revert hF
    show (Prog.run _ _).halt? = _ → _
    cases Prog.run (enter2 (uintOfNat 256)) powerBody with
    | error => exact fun hF => congrArg _ (Option.some.inj hF)
    | ok => exact nofun

/-- info: 'Solidity.Examples.TotalSpecs.FastExponentiation.RunTotalSpec.toTotalSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms RunTotalSpec.toTotalSpec
/-- info: 'Solidity.Examples.TotalSpecs.FastExponentiation.square_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms square_step
/-- info: 'Solidity.Examples.TotalSpecs.FastExponentiation.power_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms power_total
/-- info: 'Solidity.Examples.TotalSpecs.FastExponentiation.power_returns_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms power_returns_iff
/-- info: 'Solidity.Examples.TotalSpecs.FastExponentiation.power_naturalSpec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms power_naturalSpec
/-- info: 'Solidity.Examples.TotalSpecs.FastExponentiation.power_keeps_storage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms power_keeps_storage
/-- info: 'Solidity.Examples.TotalSpecs.FastExponentiation.power_zero_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms power_zero_zero
/-- info: 'Solidity.Examples.TotalSpecs.FastExponentiation.returns_255' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms returns_255
/-- info: 'Solidity.Examples.TotalSpecs.FastExponentiation.reverts_256' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms reverts_256

end Solidity.Examples.TotalSpecs.FastExponentiation
