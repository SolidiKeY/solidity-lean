import Solidity.Calculus.Close
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers
import Solidity.Calculus.TotalRecursion.Frames

/-!
# Exponentiation by squaring, recursively

`pow(b, n)` computes the power for `n / 2`, squares it, and multiplies by `b`
where `n` is odd.  Its measure is `n`, which halves at the call.

* **Bound**: `requires b <= 10 && n <= 77`.  No product a frame computes
  overflows (`no_overflow`); neither literal can grow with the other fixed
  (`bound_sharp`).
* **Specification**: `ensures` names the power, as the formula language's term
  `b ** n` (`BinOp.pow`, checked).  `cdlIn` and `dl!` do not parse `**`, so the
  term is written by its constructor (`power`).
* **Frame**: `pow_measured`, in the calculus; the squaring step is
  `word_step`'s arithmetic.
* **Calls**: `pow_total` is the diamond of `z = pow(x, y)`, for all `x` and `y`
  within the bound; `pow_runs` says of a call with any such arguments that its
  run is `.ok` (a diamond alone accepts an exhausted run) and that its result is
  the power over `Nat`; `pow_three_five` is `pow(3, 5)`, by `pow_runs`.
* **Control**: `spin` differs from `pow` in its recursive call alone, at `n`
  instead of `n / 2`.  With `pow`'s contract it has neither obligation, at any
  measure and bound (`spin_refused`).
-/

namespace Solidity.Examples.TotalRecursion.Power

open Solidity.TotalRecursion
open scoped Scoped

/-- `pow` halves its exponent; `spin` keeps it. -/
def Powers : Contract := contract!{
  function pow(uint b, uint n) returns (uint r) {
    if (n == 0) { return 1; }
    uint h = pow(b, n / 2);
    if (n % 2 == 1) { return h * h * b; }
    return h * h;
  }
  function spin(uint b, uint n) returns (uint r) {
    if (n == 0) { return 1; }
    uint h = spin(b, n);
    if (n % 2 == 1) { return h * h * b; }
    return h * h;
  }
}

local instance : InContract := ⟨Powers⟩

/-- A parameter, as a component of a measure. -/
abbrev param {Γ : Ctx} (i : Idx Γ (.val .uint)) : Val Powers Γ .uint := .simple (.local i)

/-- `b ** n`, the checked power. -/
abbrev power {Γ : Ctx} (b n : Idx Γ (.val .uint)) : Tm Powers Γ (.val .uint) :=
  .app2 (.binop .pow rfl) (.pvV b) (.pvV n)

def powCall := sol{ uint z = pow(3, 5); }

/-- `pow`, `measured_by n`: `r == b ** n`. -/
def Pow : RecGroup Powers Unit 1 where
  ps _ := [.val .uint, .val .uint]
  rs _ := [.val .uint]
  body _ := rec_frame% powCall "pow" ["pow" ↦ ()]
  requires _ := cdlIn![uint b, uint n]{ b <= 10 && n <= 77 }
  ensures _ := .eq (.pvV .here) (power (.there (.there (.there (.there .here))))
    (.there (.there (.there .here))))
  measure _ := .cons (param .here) .nil
  funs := [()]
  complete _ := List.mem_singleton.2 rfl

/-! ## The bound -/

/-- Within the bound the power is a word. -/
theorem pow_lt_word {b n : Nat} (hb : b ≤ 10) (hn : n ≤ 77) : b ^ n < 2 ^ 256 :=
  calc b ^ n ≤ 10 ^ n := Nat.pow_le_pow_left hb n
    _ ≤ 10 ^ 77 := Nat.pow_le_pow_right (by decide) hn
    _ < 2 ^ 256 := by decide

/-- Neither literal can grow: `10 ** 78` and `11 ** 77` are no words. -/
theorem bound_sharp : 2 ^ 256 ≤ 10 ^ 78 ∧ 2 ^ 256 ≤ 11 ^ 77 := by decide

/-- An even exponent: the square is the power. -/
theorem pow_even {b n : Nat} (h : n % 2 ≠ 1) : b ^ (n / 2) * b ^ (n / 2) = b ^ n := by
  rw [← Nat.pow_add]; congr 1; omega

/-- An odd one: the square times the base is. -/
theorem pow_odd {b n : Nat} (h : n % 2 = 1) : b ^ (n / 2) * b ^ (n / 2) * b = b ^ n := by
  rw [← Nat.pow_add, ← Nat.pow_succ]; congr 1; omega

/-- **The bound is enough**: what a frame gets from its call, its square, and the
square times `b` where `n` is odd, are words. -/
theorem no_overflow {b n : Nat} (hb : b ≤ 10) (hn : n ≤ 77) :
    b ^ (n / 2) < 2 ^ 256 ∧ b ^ (n / 2) * b ^ (n / 2) < 2 ^ 256 ∧
      (n % 2 = 1 → b ^ (n / 2) * b ^ (n / 2) * b < 2 ^ 256) := by
  refine ⟨pow_lt_word hb (by omega), ?_, fun h => pow_odd h ▸ pow_lt_word hb hn⟩
  rw [← Nat.pow_add]
  exact pow_lt_word hb (by omega)

/-- A frame's arithmetic, on the integers its words hold. -/
theorem word_step {b n : Int} (hb₀ : 0 ≤ b) (hn₀ : 0 ≤ n) (hb : b ≤ 10) (hn : n ≤ 77) :
    ∃ p q : Int, b ^ (n.tdiv 2).toNat = p ∧ b ^ n.toNat = q ∧
      (0 ≤ n.tdiv 2 ∧ n.tdiv 2 ≤ 77) ∧ (0 ≤ n.tmod 2 ∧ n.tmod 2 ≤ 1) ∧
      (0 ≤ p ∧ p < 2 ^ 256) ∧ (0 ≤ q ∧ q < 2 ^ 256) ∧
      (0 ≤ p * p ∧ p * p < 2 ^ 256) ∧
      (n.tmod 2 = 1 → p * p * b = q) ∧ (n.tmod 2 ≠ 1 → p * p = q) := by
  obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hb₀
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hn₀
  have hb : b ≤ 10 := by omega
  have hn : n ≤ 77 := by omega
  have ho := no_overflow hb hn
  have hq := pow_lt_word hb hn
  have hd : ((n : Int).tdiv 2).toNat = n / 2 := by
    rw [Int.tdiv_eq_ediv_of_nonneg hn₀]; omega
  have hm : (n : Int).tmod 2 = (n % 2 : Nat) := by
    rw [Int.tmod_eq_emod_of_nonneg hn₀]; omega
  refine ⟨(b ^ (n / 2) : Nat), (b ^ n : Nat), by rw [hd, Int.natCast_pow],
    by rw [Int.toNat_natCast, Int.natCast_pow],
    ?_, ?_, ?_, ?_, ?_, fun h => ?_, fun h => ?_⟩
  · rw [Int.tdiv_eq_ediv_of_nonneg hn₀]; omega
  · omega
  · omega
  · omega
  · rw [← Int.natCast_mul]; omega
  · rw [← Int.natCast_mul, ← Int.natCast_mul, pow_odd (by omega)]
  · rw [← Int.natCast_mul, pow_even (by omega)]

/-! ## The frame -/

/-- `pow(b, n / 2)` is at a smaller `n`, and `pow` returns `b ** n`. -/
theorem pow_measured : Pow.Measured fun _ => .pure where
  defined _ σ _ := ⟨_, rfl, inBox_words σ (.cons (param .here) .nil) rfl⟩
  frame _ d t r ih := by
    replace ih := ih ()
    dsimp only [Pow, below, equals, Val.lower] at ih ⊢
    refine ⟨FunContract.forall_val ?_, ?_, rfl⟩
    · apply FunContract.ofValidCtx [.user "n", .user "b"]
      at_literals sol_symex_rec
      case h₁ => sol_close
      case h₂ =>
        rec_contract ih
        case pre => at_literals sol_symex; sol_close
        case post =>
          at_literals sol_symex
          sol_merge
          sol_close_eval
          intro b hb₀ _ n hn₀ _ hb hn hr
          clear hr
          obtain ⟨p, q, hp, hq, _, _, _, hQ, hP, ho, he⟩ := word_step hb₀ hn₀ hb hn
          simp only [Int.ofNat_eq_coe, Int.cast_ofNat_Int, hp, hq]
          sol_close_landed
          intros
          sol_close_reads_all
          all_goals (repeat' (first | intro _ | apply And.intro))
          all_goals try omega
          rename ¬n.tdiv 2 < 0 → _ => h
          have h := (h (by omega)).1 (by omega)
          simp only [h]
          have hv := CloseS.uintOf_val (n := p * p) ⟨hP.1, by simp only [Semantics.uintBound]; omega⟩
          have hw := CloseS.uintOf_val (n := q) ⟨hQ.1, by simp only [Semantics.uintBound]; omega⟩
          by_cases hm : n.tmod 2 = 1
          · refine ⟨CloseS.uintOf q, ?_,
              fun _ => ⟨by omega, fun _ => ⟨fun _ => hw, by omega⟩⟩⟩
            simp only [hm, decide_true, cond_true]
            rw [if_pos (by omega), Option.bind_some, hv, ho hm, if_pos (by omega)]
          · refine ⟨CloseS.uintOf q, ?_,
              fun _ => ⟨by omega, fun _ => ⟨fun _ => hw, by omega⟩⟩⟩
            simp only [hm, decide_false, cond_false]
            rw [he hm, if_pos (by omega)]
    · simp only [Prog.within, Stmt.within, ih.2.1, Bool.and_true]
      rfl
  unbounded _ d s t h := by
    dsimp only [Pow] at h ⊢
    unbounded h

/-- The source's call runs the group's body, `D` frames deep. -/
theorem pow_callBody (D : Nat) : Pow.callBody D () = fun _ => recUnroll Prog.recBase
    (fun n t => Pow.body () (fun _ => n) (fun _ => t)) D := rfl

/-- The measure is at most 77: a call has more frames. -/
theorem pow_weight (σ : State Powers [.val .uint, .val .uint]) (h : holds σ (Pow.requires ())) :
    holds σ (Pow.requires ()) ∧ weight Pow.bound (Pow.rank () σ) < recDepth := by
  refine ⟨h, ?_⟩
  have h : σ.env.1.1 ≤ 77 := of_decide_eq_true (Option.some.inj h.2)
  show σ.env.1.1.toNat * 1 + 0 < 1024
  omega

/-- The diamond contract of a source call's body. -/
theorem pow_contract : RecContract .pure (Pow.callBody recDepth () ()) (Pow.requires ())
    (Pow.ensures ()) .diamond := pow_measured.contract () recDepth pow_weight

/-! ## The calls -/

/-- **The diamond**: `z = pow(x, y);` ends where `z == x ** y`
(`pow_runs`: the run is `.ok`). -/
theorem pow_total : ⊨ᶠ dl!{ x <= 10 → y <= 77 → ⟨ z = pow(x, y); ⟩
    ‹.eq (.pvV (.there (.there .here))) (power .here (.there .here))› } := by
  have h := pow_contract
  rw [pow_callBody] at h
  rec_contract h
  case pre => sol_symex; sol_close
  case post => sol_symex; sol_close

/-- `ensures`, over `Nat`: the checked `**` is the natural power. -/
theorem ensures_nat (τ : State Powers [.val .uint, .oldNet, .old, .val .uint, .val .uint])
    (h : holds τ (Pow.ensures ())) :
    τ.env.1.1.toNat = τ.env.2.2.2.2.1.1.toNat ^ τ.env.2.2.2.1.1.toNat := by
  have h : some τ.env.1 = BinOp.evalT .pow (p := .uint) rfl τ.env.2.2.2.2.1 τ.env.2.2.2.1 := h
  generalize τ.env.1 = r at h ⊢
  generalize τ.env.2.2.2.2.1 = b at h ⊢
  generalize τ.env.2.2.2.1 = n at h ⊢
  have hb : 0 ≤ b.1 := (of_decide_eq_true b.2).1
  simp only [BinOp.evalT, BinOp.evalNum, BinOp.arithInt] at h
  split at h
  · cases h
  · simp only [Option.bind_some, PrimTy.ofInt?] at h
    split at h
    · obtain rfl := Option.some.inj h
      exact Int.toNat_pow_of_nonneg hb _
    · cases h

/-- **Strictly, and over `Nat`**: a call with any arguments `b ≤ 10` and `n ≤ 77`
runs to `.ok`, and leaves `b ^ n` in the local `i` it is assigned to. -/
theorem pow_runs {Γ : Ctx} (args : Args Powers Γ [.val .uint, .val .uint]) (x : Var)
    (i : Idx Γ (.val .uint)) (σ : State Powers Γ) (a : TEnv Powers σ.H [.val .uint, .val .uint])
    (ha : args.evalT σ = .ok a) (hb : a.2.1.1 ≤ 10) (hn : a.1.1 ≤ 77) :
    ∃ o, Stmt.run σ (.callRec "pow" recDepth args (.val .uint x (some i))
        (Pow.callBody recDepth ())) = .ok o ∧
      (TEnv.get i o.st.env).1.toNat = a.2.1.1.toNat ^ a.1.1.toNat := by
  have hr : holds (σ.withEnv a) (Pow.requires ()) :=
    ⟨congrArg some (decide_eq_true hb), congrArg some (decide_eq_true hn)⟩
  obtain ⟨o, ho, he, h⟩ := (recursive_decreases _ _ _ Pow).1 (.inr ⟨_, pow_measured⟩) () recDepth
    _ _ "pow" args (.val .uint x (some i)) σ a ha hr (pow_weight _ hr).2
  refine ⟨_, h, ?_⟩
  have hv := ensures_nat _ he
  obtain ⟨_, hag⟩ := Prog.run_frame _ pow_contract.2.1 0 ho
  have keep : ∀ j : Idx [.val .uint, .val .uint, .val .uint] (.val .uint), 0 < j.toNat →
      (TEnv.get j (TEnv.drop (Pow.callBody recDepth () ()).ext o.st.env)) =
        TEnv.get (C := Powers) (H := σ.H) (Γ := [.val .uint, .val .uint, .val .uint]) j
          (PrimTy.dflt .uint, a) := fun j hj => by
    refine eq_of_heq (hag _ j (Nat.zero_le _) fun hm => ?_)
    have := List.all_eq_true.1 pow_contract.2.2 _ hm
    simp only [decide_eq_true_eq] at this
    exact absurd this (by show ¬ j.toNat - 0 < 1; omega)
  have hb' := keep (.there (.there .here)) (by decide)
  have hn' := keep (.there .here) (by decide)
  show (TEnv.get i (TEnv.set i _ _)).1.toNat = _
  rw [TEnv.get_set]
  exact hv.trans (congr (congrArg (fun v : PrimTy.uint.Denote => HPow.hPow v.1.toNat) hb')
    (congrArg (fun v : PrimTy.uint.Denote => v.1.toNat) hn'))

/-- The arguments `3` and `5`. -/
def powArgs : Args Powers [.val .uint] [.val .uint, .val .uint] :=
  (Args.nil.snoc .uint (.fresh "se" 1) (.simple (.lit 3 rfl))).snoc .uint (.fresh "se" 2)
    (.simple (.lit 5 rfl))

example : powCall = .cons (.declLocal .uint (.user "z") none)
    (.cons (.callRec "pow" recDepth powArgs (.val .uint (.fresh "se" 3) (some .here))
      (Pow.callBody recDepth ())) .nil) := by rw [pow_callBody]; rfl

/-- The source's call `z = pow(3, 5);` runs to `.ok` with `z` 243, by `pow_runs`. -/
theorem pow_three_five (σ : State Powers [.val .uint]) :
    ∃ o, Stmt.run σ (.callRec "pow" recDepth powArgs
        (.val .uint (.fresh "se" 3) (some .here)) (Pow.callBody recDepth ())) = .ok o ∧
      o.st.env.1.1.toNat = 243 := by
  obtain ⟨o, h, hv⟩ := pow_runs powArgs (.fresh "se" 3) .here σ
    ((⟨5, rfl⟩ : PrimTy.uint.Denote), (⟨3, rfl⟩ : PrimTy.uint.Denote), ()) rfl
    (show (3 : Int) ≤ 10 by decide) (show (5 : Int) ≤ 77 by decide)
  exact ⟨o, h, hv.trans (show 3 ^ 5 = 243 by decide)⟩

/-! ## A recursion on `n` is refused -/

def spinCall := sol{ uint z = spin(3, 5); }

/-- `spin` with `pow`'s contract, `measured_by m`, for any `m`. -/
def Spin {k : Nat} (m : LoopMetrics Powers [.val .uint, .val .uint] k)
    (w : LoopMetrics.NatTuple k) : RecGroup Powers Unit k where
  ps _ := [.val .uint, .val .uint]
  rs _ := [.val .uint]
  body _ := rec_frame% spinCall "spin" ["spin" ↦ ()]
  requires := Pow.requires
  ensures := Pow.ensures
  measure _ := m
  bound := w
  funs := [()]
  complete _ := List.mem_singleton.2 rfl

variable {k : Nat} (m : LoopMetrics Powers [.val .uint, .val .uint] k) (w : LoopMetrics.NatTuple k)

/-- The source's call runs the group's body. -/
theorem spin_callBody (D : Nat) : (Spin m w).callBody D () = fun _ => recUnroll Prog.recBase
    (fun n t => (Spin m w).body () (fun _ => n) (fun _ => t)) D := rfl

example : spinCall = .cons (.declLocal .uint (.user "z") none)
    (.cons (.callRec "spin" recDepth powArgs (.val .uint (.fresh "se" 3) (some .here))
      ((Spin m w).callBody recDepth ())) .nil) := by rw [spin_callBody]; rfl

/-- Entered at `n == 1`, `spin` ends at no depth. -/
theorem spin_never (D : Nat) :
    RecContract (ps := [.val .uint, .val .uint]) (rs := [.val .uint]) .pure
      ((Spin m w).callBody D () ()) cdlIn![uint b, uint n]{ n == 1 } (.not .tt) .box := by
  change RecContract (ps := [.val .uint, .val .uint]) (rs := [.val .uint]) .pure
    (recUnroll Prog.recBase (fun n (t : Unit → Prog Powers [.val .uint, .val .uint, .val .uint]
      [.val .uint, .val .uint, .val .uint]) =>
        (Spin m w).body () (fun _ => n) (fun _ => t)) D) _ _ .box
  apply RecContract.unroll
  intro n t ih
  dsimp only [Spin]
  refine ⟨FunContract.forall_val ?_, ?_, rfl⟩
  · apply FunContract.ofValidCtx [.user "n", .user "b"]
    sol_symex_rec
    case h₁ => sol_close
    case h₂ =>
      rec_contract ih
      case pre => sol_symex; sol_close
      case post => sol_symex; sol_close
  · simp only [Prog.within, Stmt.within, ih.2.1, Bool.and_true]
    rfl

/-- **No measure**: neither obligation holds of `spin`. -/
theorem spin_refused : ¬ (Spin m w).Decreases ∧ ∀ μ, ¬ (Spin m w).Measured μ :=
  (Spin m w).refused (i := ()) (Γ := []) (.val .uint (.user "r") none)
    (((State.init Powers).push (t := .val .uint) (⟨2, rfl⟩ : PrimTy.uint.Denote)).push
      (t := .val .uint) (⟨1, rfl⟩ : PrimTy.uint.Denote))
    ⟨rfl, rfl⟩ (req := cdlIn![uint b, uint n]{ n == 1 }) rfl (spin_never m w)

/-- info: 'Solidity.Examples.TotalRecursion.Power.pow_measured' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pow_measured

/-- info: 'Solidity.Examples.TotalRecursion.Power.pow_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pow_total

/-- info: 'Solidity.Examples.TotalRecursion.Power.pow_runs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pow_runs

/-- info: 'Solidity.Examples.TotalRecursion.Power.pow_three_five' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pow_three_five

/-- info: 'Solidity.Examples.TotalRecursion.Power.spin_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms spin_refused

end Solidity.Examples.TotalRecursion.Power
