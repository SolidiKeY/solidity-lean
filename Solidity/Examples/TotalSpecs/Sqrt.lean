import Solidity.Examples.Benchmark.MathLib.Sqrt
import Solidity.Calculus.LabelledOld.Simulation
import Solidity.Examples.SumInvariants.FeeOnTransfer
import Solidity.Examples.TotalSpecs.Support
import Solidity.Semantics.Termination

/-!
# A total specification of `sqrt`

The port is `Examples/Benchmark/MathLib/Sqrt.lean`; its body, invariant and variant are used
as they stand.

* `newton_ge`, `sq_le_of_newton`: the two floor-division laws of the Newton step, over `Nat`.
* `num`, `tru`: what a `uint` or `bool` expression returns, `none` where it reverts;
  `inv_true` evaluates the port's invariant to `Inv`.
* `init_leaf`, `step_leaf`, `exit_leaf`, `spec_sqrt`: the loop leaves of `sol_prove` and
  the port's target. The closer has no Newton-step law, so each update is applied by its
  landing lemma (`upd_*`).
* `sqrt_total`: the `TotalSpec`, through the diamond's loop rule: `requires true`, the port's
  `ensures`, and a frame that keeps every ledger entry. `Sqrt` has no state variable, so the
  storage half of the frame is trivial (`holds_frame`).
* `init_defined`, `step_defined`: `y / 2 + 1` returns, and `(y / x + x) / 2` does under the
  bounds that `newton_fits` takes from the invariant.
* `sqrt_run`: for every argument the whole body returns, so none of its operations overflows
  or divides by zero, and the result is `⌊√y⌋` over `Nat`.
* `square_form_reverts`: at `y = 2 ^ 256 - 1` the bound `y < (z + 1) * (z + 1)` reverts.
-/

namespace Solidity.Examples.TotalSpecs.Sqrt
open Solidity.Examples.Benchmark.MathLib.Sqrt

/-- `4ab ≤ (a + b)²`. -/
theorem four_mul_le (a b : Nat) : 4 * (a * b) ≤ (a + b) * (a + b) := by
  rcases Nat.le_total a b with h | h <;> obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  · have : (a + (a + d)) * (a + (a + d)) = 4 * (a * (a + d)) + d * d := by grind
    omega
  · have : (b + d + b) * (b + d + b) = 4 * ((b + d) * b) + d * d := by grind
    omega

/-- A Newton step from a positive `x` stays at or above every `r` with `r² ≤ y`, hence
above `⌊√y⌋`. -/
theorem newton_ge {x y r : Nat} (hx : 0 < x) (hr : r * r ≤ y) : r ≤ (y / x + x) / 2 := by
  refine Classical.byContradiction fun h => ?_
  have h1 : y < x * (y / x + 1) := Nat.lt_mul_div_succ y hx
  have h2 := four_mul_le x (y / x + 1)
  have h3 : (x + (y / x + 1)) * (x + (y / x + 1)) ≤ (2 * r) * (2 * r) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h4 : (2 * r) * (2 * r) = 4 * (r * r) := by grind
  omega

/-- A Newton step from `z` that does not decrease gives `z² ≤ y`. -/
theorem sq_le_of_newton {y z : Nat} (h : z ≤ (y / z + z) / 2) : z * z ≤ y :=
  Nat.le_trans (Nat.mul_le_mul_right z (by omega : z ≤ y / z)) (Nat.div_mul_le_self y z)

/-- The port's division form of the upper bound. -/
theorem div_succ_lt {y n : Nat} : y / (n + 1) < n + 1 ↔ y < (n + 1) * (n + 1) :=
  Nat.div_lt_iff_lt_mul (Nat.succ_pos n)

theorem newton_upper {x y : Nat} (hx : 0 < x) :
    y / ((y / x + x) / 2 + 1) < (y / x + x) / 2 + 1 := by
  refine div_succ_lt.2 (Classical.byContradiction fun h => ?_)
  have := newton_ge hx (Nat.not_lt.1 h)
  omega

local notation "W" =>
  (115792089237316195423570985008687907853269984665640564039457584007913129639936 : Nat)

/-- The port's invariant on values; `z + 1 < W` and `y / z + z < W` say that its checked
sums return. -/
def Inv (y z x : Nat) : Prop :=
  3 < y ∧ (0 < z ∧ 0 < x) ∧ (z = y ∨ (z + 1 < W ∧ y / (z + 1) < z + 1)) ∧
    (x + 1 < W ∧ y / (x + 1) < x + 1) ∧
    ((z = y ∧ x = y / 2 + 1) ∨ (y / z + z < W ∧ x = (y / z + z) / 2))

theorem inv_init {y : Nat} (hy : y < W) (h : 3 < y) : Inv y y (y / 2 + 1) := by
  refine ⟨h, ⟨by omega, by omega⟩, .inl rfl, ⟨by omega, div_succ_lt.2 ?_⟩, .inl ⟨rfl, rfl⟩⟩
  have := Nat.mul_le_mul (Nat.le_refl (y / 2 + 1 + 1)) (by omega : 2 ≤ y / 2 + 1 + 1)
  omega

/-- Neither the division nor the sum of the next Newton step fails. -/
theorem newton_fits {y z x : Nat} (hy : y < W) (h : Inv y z x) :
    0 < x ∧ y / x + x < W := by
  obtain ⟨h3, ⟨h0, hx⟩, _, ⟨_, hu⟩, hs⟩ := h
  refine ⟨hx, ?_⟩
  have h1 : x ≠ 1 := by rintro rfl; omega
  have : y / x ≤ y / 2 := Nat.div_le_div_left (by omega) (by omega)
  omega

theorem inv_step {y z x : Nat} (hy : y < W) (h : Inv y z x) :
    Inv y x ((y / x + x) / 2) := by
  obtain ⟨hx, hf⟩ := newton_fits hy h
  obtain ⟨h3, _, _, hu, _⟩ := h
  exact ⟨h3, ⟨hx, newton_ge (y := y) (r := 1) hx (by omega)⟩, .inr hu,
    ⟨by omega, newton_upper hx⟩, .inr ⟨hf, rfl⟩⟩

/-- The port's `ensures` clauses, on values. -/
def Ens (y z : Nat) : Prop := z * z ≤ y ∧ z + 1 < W ∧ y / (z + 1) < z + 1

theorem inv_exit {y z x : Nat} (h : Inv y z x) (hc : ¬ x < z) : Ens y z := by
  obtain ⟨h3, ⟨h0, _⟩, hz, _, hs⟩ := h
  have hs : x = (y / z + z) / 2 := hs.elim (fun _ => by omega) (·.2)
  have hq := sq_le_of_newton (y := y) (z := z) (by omega)
  refine ⟨hq, ?_⟩
  rcases hz with rfl | hz
  · have := Nat.mul_le_mul_right z (by omega : 2 ≤ z); omega
  · exact hz

local infixl:70 " /' " => Val.binop BinOp.div rfl rfl
local infixl:65 " +' " => Val.binop BinOp.add rfl rfl
local infix:50 " <' " => Val.binop BinOp.lt rfl rfl
local infixl:70 " *' " => Val.binop BinOp.mul rfl rfl
local infix:50 " <=' " => Val.binop BinOp.le rfl rfl
local infix:50 " >' " => Val.binop BinOp.gt rfl rfl
local infix:50 " =' " => Val.binop BinOp.eqB rfl rfl
local infixr:35 " &' " => Val.binop (p := PrimTy.bool) BinOp.and rfl rfl
local infixr:30 " |' " => Val.binop (p := PrimTy.bool) BinOp.or rfl rfl

local notation "i1" => Idx.there Idx.here
local notation "i2" => Idx.there i1
local notation "i3" => Idx.there i2

section Eval
variable {Γ : Ctx} (σ : State Sqrt Γ)

/-- The natural number a `uint` expression returns, `none` where it reverts. -/
def num (a : Val Sqrt Γ .uint) : Option Nat :=
  match a.evalT σ with
  | .ok v => some v.1.toNat
  | .error _ => none

/-- The truth value a condition returns, `none` where it reverts. -/
def tru (a : Val Sqrt Γ .bool) : Option Bool :=
  match a.evalT σ with
  | .ok v => some v
  | .error _ => none

theorem range (v : PrimTy.uint.Denote) : 0 ≤ v.1 ∧ v.1.toNat < W :=
  ⟨Decide.uint_val_nonneg v, Decide.uint_toNat_lt v⟩

theorem bind_ofInt (n : Nat) : (PrimTy.ofInt? .uint n).map (fun v => v.1.toNat) =
    if n < W then some n else none := by
  have key : PrimTy.uint.inRange n = decide (n < W) := by
    simp only [PrimTy.inRange]; exact decide_eq_decide.2 (by omega)
  show (if h : PrimTy.uint.inRange n = true then some (⟨n, h⟩ : PrimTy.uint.Denote)
    else none).map _ = _
  by_cases h : n < W
  · rw [dif_pos (key.trans (decide_eq_true h)), if_pos h]; rfl
  · rw [dif_neg (by rw [key, decide_eq_false h]; exact Bool.false_ne_true), if_neg h]; rfl

theorem num_ofOpt (o : Option PrimTy.uint.Denote) : (match TRes.ofOpt o with
    | .ok v => some v.1.toNat | .error _ => none) = o.map fun v => v.1.toNat := by cases o <;> rfl

set_option hygiene false in
/-- Both operands of `a op b` evaluated, to `m` and `n`; a halting one closes the goal. -/
local macro "eval_op" : tactic => `(tactic| (
  simp only [num, tru, Val.evalT, BinOp.shortT]
  cases a.evalT σ <;> cases b.evalT σ <;>
    simp only [Option.bind_some, Option.bind_none, bind, Except.bind]
  rename_i m n; have hm := range m; have hn := range n))

theorem num_add (a b : Val Sqrt Γ .uint) (h h') : num σ (.binop .add h h' a b) =
    (num σ a).bind fun m => (num σ b).bind fun n => if m + n < W then some (m + n) else none := by
  eval_op
  rw [num_ofOpt]
  show ((some (m.1 + n.1)).bind (PrimTy.ofInt? .uint)).map _ = _
  rw [Option.bind_some, show m.1 + n.1 = ((m.1.toNat + n.1.toNat : Nat) : Int) by omega, bind_ofInt]

theorem num_mul (a b : Val Sqrt Γ .uint) (h h') : num σ (.binop .mul h h' a b) =
    (num σ a).bind fun m => (num σ b).bind fun n => if m * n < W then some (m * n) else none := by
  eval_op
  rw [num_ofOpt]
  show ((some (m.1 * n.1)).bind (PrimTy.ofInt? .uint)).map _ = _
  rw [Option.bind_some, show m.1 * n.1 = ((m.1.toNat * n.1.toNat : Nat) : Int) by
    rw [Int.natCast_mul, Int.toNat_of_nonneg hm.1, Int.toNat_of_nonneg hn.1], bind_ofInt]

theorem num_div (a b : Val Sqrt Γ .uint) (h h') : num σ (.binop .div h h' a b) =
    (num σ a).bind fun m => (num σ b).bind fun n => if n = 0 then none else some (m / n) := by
  eval_op
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hm.1
  obtain ⟨l, hl⟩ := Int.eq_ofNat_of_zero_le hn.1
  rw [num_ofOpt]
  show ((if n.1 = 0 then none else some (Int.tdiv m.1 n.1)).bind (PrimTy.ofInt? .uint)).map _ = _
  rw [hk] at hm ⊢; rw [hl] at hn ⊢
  simp only [Int.toNat_natCast] at *
  by_cases h0 : l = 0
  · subst h0; rfl
  · rw [if_neg h0, if_neg (by omega), Option.bind_some, ← Int.ofNat_tdiv, bind_ofInt,
      if_pos (Nat.lt_of_le_of_lt (Nat.div_le_self k l) hm.2)]

theorem num_lit (n : Nat) (h) : num σ (.simple (.lit (n : Int) h)) = some n := rfl

/-- The natural number a `uint` local holds. -/
def at' (i : Idx Γ (.val .uint)) : Nat := (TEnv.get i σ.env : PrimTy.uint.Denote).1.toNat
theorem at_lt (i : Idx Γ (.val .uint)) : at' σ i < W := (range _).2
theorem num_local (i : Idx Γ (.val .uint)) : num σ (.simple (.local i)) = some (at' σ i) := rfl

set_option hygiene false in
/-- `cmp_law n op r`: a comparison returns `r` of its operands' values. -/
local macro "cmp_law " n:ident op:term:max r:term:max : command => `(
  theorem $n (a b : Val Sqrt Γ .uint) (h h') : tru σ (.binop $op h h' a b) =
      (num σ a).bind fun m => (num σ b).bind fun n => some (decide ($r m n)) := by
    eval_op; exact congrArg some (decide_eq_decide.2 (by omega)))

cmp_law tru_lt .lt LT.lt
cmp_law tru_le .le LE.le
cmp_law tru_eq .eqB Eq

/-- `i > 3`. -/
theorem tru_big (i : Idx Γ (.val .uint)) (h h' h3) :
    tru σ (.binop .gt h h' (.simple (.local i)) (.simple (.lit 3 h3))) =
      some (decide (3 < at' σ i)) :=
  congrArg some (decide_eq_decide.2 (by
    have := range (TEnv.get i σ.env : PrimTy.uint.Denote)
    show (3 : Int) < (TEnv.get i σ.env : PrimTy.uint.Denote).1 ↔ _
    unfold at'; omega))

theorem tru_and (a b : Val Sqrt Γ .bool) (h h') : tru σ (.binop .and h h' a b) =
    (tru σ a).bind fun p => if p then tru σ b else some false := by
  simp only [tru, Val.evalT, BinOp.shortT]
  rcases a.evalT σ with _ | (_ | _) <;> first | rfl | (rcases b.evalT σ with _ | (_ | _) <;> rfl)

theorem tru_or (a b : Val Sqrt Γ .bool) (h h') : tru σ (.binop .or h h' a b) =
    (tru σ a).bind fun p => if p then some true else tru σ b := by
  simp only [tru, Val.evalT, BinOp.shortT]
  rcases a.evalT σ with _ | (_ | _) <;> first | rfl | (rcases b.evalT σ with _ | (_ | _) <;> rfl)

end Eval

section
variable {Γ : Ctx}

abbrev v (i : Idx Γ (.val .uint)) : Val Sqrt Γ .uint := .simple (.local i)
abbrev l (n : Nat) (h : PrimTy.uint.inRange n = true := by decide) : Val Sqrt Γ .uint :=
  .simple (.lit n h)

/-- The loop's invariant clause, as the port's three annotations elaborate. -/
def invVal (y z x : Idx Γ (.val .uint)) : Val Sqrt Γ .bool :=
  ((l 3 <' v y) &' ((l 0 <' v z) &' (l 0 <' v x))) &'
    ((((v z =' v y) |' (v y /' (v z +' l 1) <' v z +' l 1)) &'
        (v y /' (v x +' l 1) <' v x +' l 1)) &'
      (((v z =' v y) &' (v x =' v y /' l 2 +' l 1)) |' (v x =' (v y /' v z +' v z) /' l 2)))

variable (σ : State Sqrt Γ)

theorem tru_vars (a b : Idx Γ (.val .uint)) :
    tru σ (v a <' v b) = some (decide (at' σ a < at' σ b)) := by
  rw [tru_lt, num_local, num_local, Option.bind_some, Option.bind_some]

theorem and_true (a b : Val Sqrt Γ .bool) (h h') : tru σ (.binop .and h h' a b) = some true ↔
    tru σ a = some true ∧ tru σ b = some true := by
  rw [tru_and]; rcases tru σ a with _ | (_ | _) <;> simp

theorem or_true (a b : Val Sqrt Γ .bool) (h h') : tru σ (.binop .or h h' a b) = some true ↔
    tru σ a = some true ∨ (tru σ a = some false ∧ tru σ b = some true) := by
  rw [tru_or]; rcases tru σ a with _ | (_ | _) <;> simp

/-- `y / (i + 1) < i + 1`, the port's division form of `y < (i + 1)²`. -/
theorem upper_true (y i : Idx Γ (.val .uint)) :
    tru σ (v y /' (v i +' l 1) <' v i +' l 1) = some true ↔
      at' σ i + 1 < W ∧ at' σ y / (at' σ i + 1) < at' σ i + 1 := by
  simp only [tru_lt, num_add, num_div, num_lit, num_local, Option.bind_some]
  by_cases h : at' σ i + 1 < W
  · simp only [if_true, if_false, Option.bind_some, Nat.succ_ne_zero, Option.some.injEq,
      decide_eq_true_eq, h, true_and]
  · simp only [if_false, Option.bind_none, h, false_and, reduceCtorEq]

theorem step_true (y z x : Idx Γ (.val .uint)) :
    tru σ (v x =' (v y /' v z +' v z) /' l 2) = some true ↔
      at' σ z ≠ 0 ∧ at' σ y / at' σ z + at' σ z < W ∧
        at' σ x = (at' σ y / at' σ z + at' σ z) / 2 := by
  simp only [tru_eq, num_add, num_div, num_lit, num_local, Option.bind_some]
  by_cases h0 : at' σ z = 0
  · simp only [h0, if_true, Option.bind_none, ne_eq, not_true, false_and, reduceCtorEq]
  by_cases h : at' σ y / at' σ z + at' σ z < W
  · simp only [h0, if_false, if_true, Option.bind_some, (by decide : ¬ (2 : Nat) = 0),
      Option.some.injEq, decide_eq_true_eq, ne_eq, not_false_eq_true, h, true_and]
  · simp only [h0, if_false, Option.bind_some, Option.bind_none, h, false_and, and_false,
      reduceCtorEq]

theorem or_not {P Q : Prop} (h : P ∨ Q) : P ∨ (¬ P ∧ Q) :=
  (Classical.em P).imp id fun hp => ⟨hp, h.resolve_left hp⟩

/-- **The port's invariant**, evaluated: it returns `true` exactly at `Inv`. -/
theorem inv_true (y z x : Idx Γ (.val .uint)) :
    tru σ (invVal y z x) = some true ↔ Inv (at' σ y) (at' σ z) (at' σ x) := by
  have h2 : at' σ y / 2 + 1 < W := by have := at_lt σ y; omega
  have e0 : tru σ (v z =' v y) = some (decide (at' σ z = at' σ y)) := by
    simp only [tru_eq, num_local, Option.bind_some]
  have e1 : tru σ (v x =' v y /' l 2 +' l 1) = some (decide (at' σ x = at' σ y / 2 + 1)) := by
    simp only [tru_eq, num_add, num_div, num_lit, num_local, Option.bind_some,
      if_neg (by decide : ¬ (2 : Nat) = 0), if_pos h2]
  have e2 : tru σ ((v z =' v y) &' (v x =' v y /' l 2 +' l 1)) =
      some (decide (at' σ z = at' σ y ∧ at' σ x = at' σ y / 2 + 1)) := by
    rw [tru_and, e0, e1, Option.bind_some]
    by_cases h : at' σ z = at' σ y <;> simp only [h, decide_true, decide_false, if_true,
      Bool.false_eq_true, if_false, true_and, false_and]
  rw [invVal, and_true, and_true, and_true, and_true, and_true, or_true, or_true, upper_true,
    upper_true, step_true, e0, e2]
  simp only [tru_lt, num_lit, num_local, Option.bind_some, Option.some.injEq, decide_eq_true_eq,
    decide_eq_false_iff_not]
  constructor
  · rintro ⟨⟨h3, hz, hx⟩, ⟨hu, hv⟩, hs⟩
    exact ⟨h3, ⟨hz, hx⟩, hu.imp id (·.2), hv, hs.imp id (·.2.2)⟩
  · rintro ⟨h3, ⟨hz, hx⟩, hu, hv, hs⟩
    exact ⟨⟨h3, hz, hx⟩, ⟨or_not hu, hv⟩,
      or_not (hs.imp id fun h => ⟨Nat.pos_iff_ne_zero.1 hz, h⟩)⟩

/-- A value expression returns or reverts. -/
theorem ok_or_revert {p : PrimTy} (a : Val Sqrt Γ p) :
    (∃ w, a.evalT σ = .ok w ∧ a.lower.eval σ = some w) ∨
      (a.evalT σ = .error .revert ∧ a.lower.eval σ = none) := by
  have h1 := Val.lower_evalT (σ := σ) a
  have h2 := Val.evalT_ends σ a
  revert h1 h2
  cases a.evalT σ with
  | ok w => exact fun h1 _ => .inl ⟨w, rfl, h1⟩
  | error e => cases e with
    | revert => exact fun h1 _ => .inr ⟨rfl, h1⟩
    | panic | revertWith _ => exact fun h1 _ => h1.elim
    | diverge => exact fun _ h2 => absurd rfl h2.1
    | exhausted => exact fun _ h2 => absurd rfl h2.2

theorem num_eval {a : Val Sqrt Γ .uint} {n : Nat} (h : num σ a = some n) :
    ∃ w : PrimTy.uint.Denote, a.evalT σ = .ok w ∧ a.lower.eval σ = some w ∧ w.1.toNat = n := by
  rcases ok_or_revert σ a with ⟨w, e, hw⟩ | ⟨e, _⟩ <;> rw [num, e] at h
  · exact ⟨w, e, hw, Option.some.inj h⟩
  · cases h

theorem tru_eval {a : Val Sqrt Γ .bool} {q : Bool} (h : tru σ a = some q) :
    a.evalT σ = .ok q ∧ a.lower.eval σ = some q := by
  rcases ok_or_revert σ a with ⟨w, e, hw⟩ | ⟨e, _⟩ <;> rw [tru, e] at h
  · exact Option.some.inj h ▸ ⟨e, hw⟩
  · cases h

/-- A formula `a = true` holds exactly where the condition returns `true`. -/
theorem holds_cond (a : Val Sqrt Γ .bool) (ha : a.lower.agreeB = true) :
    holds σ (.eq a.lower (Val.simple (.bool true)).lower) ↔ tru σ a = some true := by
  rw [holds_eq_of_agree ha rfl, tru]
  rcases ok_or_revert σ a with ⟨w, e, hw⟩ | ⟨e, hw⟩ <;> rw [e, hw] <;> exact Iff.rfl

section Upd
variable {σ} {m : Modality} {Δ : Ctx}

theorem upd_of_lands {U : Upd Sqrt Γ Δ} {φ : Fml Sqrt Δ} {g} {τ : State Sqrt Δ}
    (hL : U.Lands σ g τ) (h : holds τ φ) : holds σ (.upd m U φ) :=
  Upd.afterT_intro (fun he => by rw [hL.1] at he; cases he) fun _ _ hL' => (hL'.eq hL).symm ▸ h

theorem upd_decl {p : PrimTy} {x : Var} {t : Tm Sqrt Γ (.val p)} {w : p.Denote}
    {φ : Fml Sqrt (.val p :: Γ)} (hw : t.eval σ = some w) (h : holds (σ.push (t := .val p) w) φ) :
    holds σ (.upd m (Upd.nil.decl x (.val t)) φ) :=
  upd_of_lands (Upd.lands_decl (Upd.lands_nil σ) _ hw) h

theorem upd_set {p : PrimTy} {i : Idx Γ (.val p)} {t : Tm Sqrt Γ (.val p)} {w : p.Denote}
    {φ : Fml Sqrt Γ} (hw : t.eval σ = some w) (h : holds (σ.setLocal i w) φ) :
    holds σ (.upd m (Upd.nil.snoc (.local i (.val t))) φ) :=
  upd_of_lands (Upd.lands_snoc_local (Upd.lands_nil σ) _ hw) h

theorem upd_pop {e : Ext Δ Γ} {φ : Fml Sqrt Δ} (h : holds (σ.drop e) φ) :
    holds σ (.upd m (Upd.nil.pop e) φ) := upd_of_lands (Upd.lands_pop_nil e σ) h

theorem upd_drop {e : Thin Δ Γ} {φ : Fml Sqrt Δ} (h : holds (σ.thin e) φ) :
    holds σ (.upd m (Upd.nil.drop e) φ) := upd_of_lands (Upd.lands_drop_nil e σ) h

/-- `φ` holds once the local `i` is set to `n`. -/
abbrev Sets (σ : State Sqrt Γ) (i : Idx Γ (.val .uint)) (n : Nat) (φ : Fml Sqrt Γ) : Prop :=
  ∀ w : PrimTy.uint.Denote, w.1.toNat = n → holds (σ.setLocal i w) φ

variable {i a b : Idx Γ (.val .uint)} {φ : Fml Sqrt Γ}

/-- `i = a`, for a `uint` expression that returns `n`. -/
theorem upd_num (a : Val Sqrt Γ .uint) {n : Nat} (hn : num σ a = some n) (h : Sets σ i n φ) :
    holds σ (.upd m (Upd.nil.snoc (.local i (.val a.lower))) φ) :=
  let ⟨w, _, hw, e⟩ := num_eval σ hn
  upd_set hw (h w e)

theorem upd_copy (h : Sets σ i (at' σ a) φ) :
    holds σ (.upd m (Upd.nil.snoc (.local i (.val (.pvV a)))) φ) := upd_set rfl (h _ rfl)

theorem upd_div (hb : 0 < at' σ b) (h : Sets σ i (at' σ a / at' σ b) φ) : holds σ (.upd m
    (Upd.nil.snoc (.local i (.val (.app2 (.binop .div rfl) (.pvV a) (.pvV b))))) φ) :=
  upd_num (v a /' v b) (by
    rw [num_div, num_local, num_local]; exact if_neg (Nat.pos_iff_ne_zero.1 hb)) h

theorem upd_add (hw : at' σ a + at' σ b < W) (h : Sets σ i (at' σ a + at' σ b) φ) :
    holds σ (.upd m
      (Upd.nil.snoc (.local i (.val (.app2 (.binop .add rfl) (.pvV a) (.pvV b))))) φ) :=
  upd_num (v a +' v b) (by rw [num_add, num_local, num_local]; exact if_pos hw) h

theorem upd_half (h : Sets σ i (at' σ a / 2) φ) : holds σ (.upd m
    (Upd.nil.snoc (.local i (.val (.app2 (.binop .div rfl) (.pvV a) (l 2).lower)))) φ) :=
  upd_num (v a /' l 2) (by rw [num_div, num_local, num_lit]; rfl) h

theorem upd_succ (hw : at' σ a + 1 < W) (h : Sets σ i (at' σ a + 1) φ) : holds σ (.upd m
    (Upd.nil.snoc (.local i (.val (.app2 (.binop .add rfl) (.pvV a) (l 1).lower)))) φ) :=
  upd_num (v a +' l 1) (by rw [num_add, num_local, num_lit]; exact if_pos hw) h

/-- `x < z`, the loop's guard. -/
theorem upd_guard {x : Var} {φ : Fml Sqrt (.val .bool :: Γ)}
    (h : ∀ q : Bool, (q = true ↔ at' σ a < at' σ b) → holds (σ.push (t := .val .bool) q) φ) :
    holds σ (.upd m (Upd.nil.decl x (.val (.app2 (.binop .lt rfl) (.pvV a) (.pvV b)))) φ) :=
  upd_decl (tru_eval σ (tru_vars σ a b)).2 (h _ decide_eq_true_iff)

/-- `y > 3`, the port's first test. -/
theorem upd_big {i : Idx Γ (.val .bool)}
    (h : ∀ q : Bool, (q = true ↔ 3 < at' σ a) → holds (σ.setLocal (t := .val .bool) i q) φ) :
    holds σ (.upd m
      (Upd.nil.snoc (.local i (.val (.app2 (.binop .gt rfl) (.pvV a) (l 3).lower)))) φ) := by
  have e : (v a >' l 3).lower.eval σ = some _ := (tru_eval σ (tru_big σ a _ _ _)).2
  exact upd_set e (h _ decide_eq_true_iff)

/-- The premise `se = true` or `se = false` of a branch. -/
theorem holds_bool (q : Bool) {i : Idx Γ (.val .bool)} {t : Tm Sqrt Γ (.val .bool)}
    (h : holds σ (.eq (.pvV i) t)) (ht : t.eval σ = some q := by rfl) :
    (TEnv.get i σ.env : PrimTy.bool.Denote) = q := (holds_eq_of_eval rfl ht).1 h
end Upd

theorem holds_ens {y z : Idx Γ (.val .uint)} (h : Ens (at' σ y) (at' σ z)) :
    holds σ (.and (.eq (v z *' v z <=' v y).lower (Val.simple (.bool true)).lower)
      (.eq (v y /' (v z +' l 1) <' v z +' l 1).lower (Val.simple (.bool true)).lower)) := by
  refine ⟨(holds_cond σ _ rfl).2 ?_, (holds_cond σ _ rfl).2 ((upper_true σ y z).2 h.2)⟩
  rw [tru_le, num_mul, num_local, num_local, Option.bind_some, Option.bind_some,
    if_pos (Nat.lt_of_le_of_lt h.1 (at_lt σ y)), Option.bind_some, Option.bind_some,
    decide_eq_true h.1]

theorem holds_inv (y z x : Idx Γ (.val .uint)) :
    holds σ (.eq (invVal y z x).lower (Val.simple (.bool true)).lower) ↔
      Inv (at' σ y) (at' σ z) (at' σ x) := (holds_cond σ _ rfl).trans (inv_true σ y z x)
end

open scoped Scoped
local instance : InContract := ⟨Sqrt⟩

/-- The walk of `sol_prove`, its three loop leaves handed back; the `y <= 3` branch is closed. -/
def leaves : (I : Prop) ×' (P : Prop) ×' (E : Prop) ×' (I → P → E → ⊢ sqrtTarget) := by
  apply PSigma.mk; apply PSigma.mk; apply PSigma.mk; intro init step exit
  show ⊢ spec!{ sqrt }
  sol_prove
  case leaf1 => sol_leaf_keep; exact init
  case leaf2 => sol_leaf_keep; exact step
  case leaf3 => sol_leaf_keep; exact exit
  case leaf4 => sol_leaf; sol_close

local macro "skip_update" : tactic => `(tactic| first
  | refine Upd.afterT_intro (fun _ => trivial) fun _ _ _ => ?_
  | refine Modality.forallB_intro fun _ => ?_
  | refine fun _ => ?_)

/-- The assignments before the loop establish the invariant. -/
theorem inv_start {y z h x : PrimTy.uint.Denote} (hz : z.1.toNat = y.1.toNat)
    (h2 : h.1.toNat = y.1.toNat / 2) (hx : x.1.toNat = h.1.toNat + 1) (h3 : 3 < y.1.toNat) :
    Inv y.1.toNat z.1.toNat x.1.toNat := by
  rw [hx, h2, hz]; exact inv_init (range y).2 h3

/-- The assignments of one turn keep it. -/
theorem inv_turn {y z x z' q s x' : Nat} (hy : y < W) (hI : Inv y z x) (hz : z' = x)
    (hq : q = y / x) (hs : s = q + x) (hx : x' = s / 2) : Inv y z' x' := by
  rw [hx, hs, hq, hz]; exact inv_step hy hI

theorem step_leaf : leaves.2.1 := by
  show Fml.Valid _
  intro σ
  iterate 15 skip_update
  refine fun b hI => ?_
  generalize State.anon _ _ b = σ at hI ⊢
  have hI := (holds_inv σ i3 i2 .here).1 hI
  have hy := at_lt σ i3
  obtain ⟨hx, hf⟩ := newton_fits hy hI
  refine upd_guard fun _ _ _ => upd_pop (upd_copy fun wz hz _ _ => upd_div hx fun w8 h8 =>
    upd_add (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_of_eq h8) _) hf) fun w7 h7 =>
      upd_pop (upd_half fun w h => upd_pop (upd_pop ((holds_inv _ i3 i2 .here).2 ?_))))
  exact inv_turn hy hI hz h8 h7 h

theorem half_fits {n : Nat} (w : PrimTy.uint.Denote) (h : n = w.1.toNat / 2) : n + 1 < W := by
  have := (range w).2; omega

set_option hygiene false in
/-- The walk up to the loop: `result = 0; y = y; z = 0; if (y > 3) { z = y; x = y / 2 + 1;`. -/
local macro "to_loop" : tactic => `(tactic| (
  intro σ
  refine fun p _ => upd_decl rfl fun _ => upd_copy fun wy hy => upd_decl rfl fun _ =>
    upd_big fun q hq hc => upd_copy fun wz hz _ _ => upd_half fun w5 h5 =>
      upd_succ ?_ fun w h => upd_pop ?_))

theorem init_leaf : leaves.1 := by
  show Fml.Valid _
  to_loop
  · exact half_fits wy h5
  · exact (holds_inv _ i3 i2 .here).2 (inv_start hz h5 h (hq.1 (holds_bool true hc)))

theorem exit_leaf : leaves.2.2.1 := by
  show Fml.Valid _
  to_loop
  · exact half_fits wy h5
  · refine fun b hI => upd_guard fun g hg hf => upd_pop (upd_pop (upd_pop (upd_pop (upd_drop
      (upd_copy fun r hr => ?_)))))
    have hI := (holds_inv _ i3 i2 .here).1 hI
    refine holds_ens _ (y := i2) (z := i1) ?_
    show Ens p.1.toNat r.1.toNat
    rw [← show wy.1.toNat = p.1.toNat from hy, show r.1.toNat = _ from hr]
    exact inv_exit hI fun hlt =>
      absurd (hg.2 hlt) (by rw [show g = false from holds_bool false hf]; decide)

/-- **`sqrt` meets the port's specification.** -/
theorem spec_sqrt : ⊢ sqrtTarget := leaves.2.2.2 init_leaf step_leaf exit_leaf

/-! ### The total specification -/

theorem tru_nonzero {Γ : Ctx} (σ : State Sqrt Γ) (i : Idx Γ (.val .uint)) (h h' h3) :
    tru σ (.binop .neB h h' (v i) (.simple (.lit 0 h3))) = some (decide (at' σ i ≠ 0)) := by
  have := range (TEnv.get i σ.env : PrimTy.uint.Denote)
  refine congrArg some (show (!decide ((TEnv.get i σ.env : PrimTy.uint.Denote).1 = 0)) = _ from ?_)
  rw [← decide_not]
  exact decide_eq_decide.2 (by unfold at'; omega)

section Diamond
variable {Γ : Ctx} {σ : State Sqrt Γ} {m : Modality} {i a b : Idx Γ (.val .uint)}
  {φ : Fml Sqrt Γ}

/-- The variant's value and the guard, declared together under the diamond. -/
theorem upd_guard₂ {x y : Var} {c : Idx Γ (.val .uint)}
    {φ : Fml Sqrt (.val .bool :: .val .uint :: Γ)}
    (h : ∀ (u : PrimTy.uint.Denote) (q : Bool), u.1.toNat = at' σ c →
      (q = true ↔ at' σ a < at' σ b) →
      holds ((σ.push (t := .val .uint) u).push (t := .val .bool) q) φ) :
    holds σ (.upd m ((Upd.nil.decl y (.val (.pvV c))).decl x
      (.val (.app2 (.binop .lt rfl) (.pvV a) (.pvV b)))) φ) :=
  upd_of_lands (Upd.lands_decl (Upd.lands_decl (Upd.lands_nil σ) _ rfl) _
    (tru_eval σ (tru_vars σ a b)).2)
    (h _ _ rfl decide_eq_true_iff)

/-- `y != 0`. -/
theorem upd_nonzero {i : Idx Γ (.val .bool)}
    (h : ∀ q : Bool, (q = true ↔ at' σ a ≠ 0) → holds (σ.setLocal (t := .val .bool) i q) φ) :
    holds σ (.upd m
      (Upd.nil.snoc (.local i (.val (.app2 (.binop .neB rfl) (.pvV a) (l 0).lower)))) φ) :=
  upd_set (tru_eval σ (tru_nonzero σ a rfl rfl rfl)).2 (h _ decide_eq_true_iff)

/-- `z = c ? 1 : z`, the joined branches of `if (y != 0) z = 1;`. -/
theorem upd_ite {c : Idx Γ (.val .bool)} (h : ∀ w : PrimTy.uint.Denote, w.1.toNat =
      (bif (TEnv.get c σ.env : PrimTy.bool.Denote) then 1 else at' σ a) →
      holds (σ.setLocal i w) φ) :
    holds σ (.upd m
      (Upd.nil.snoc (.local i (.val (.app3 .ite (.pvV c) (l 1).lower (.pvV a))))) φ) := by
  refine upd_set (w := bif (TEnv.get c σ.env : PrimTy.bool.Denote) then PrimTy.ofLit .uint 1 rfl
    else TEnv.get a σ.env) ?_ (h _ ?_)
  · show (bif (TEnv.get c σ.env : PrimTy.bool.Denote) then _ else _ : Option _) = _
    cases (TEnv.get c σ.env : PrimTy.bool.Denote) <;> rfl
  · unfold at'
    cases (TEnv.get c σ.env : PrimTy.bool.Denote) <;> rfl

theorem holds_zero_le (σ : State Sqrt Γ) (a : Idx Γ (.val .uint)) :
    holds σ (.eq (l 0 <=' v a).lower (Val.simple (.bool true)).lower) :=
  (holds_cond σ _ rfl).2 (by
    rw [tru_le, num_lit, num_local, Option.bind_some, Option.bind_some,
      decide_eq_true (Nat.zero_le _)])

theorem holds_lt (h : at' σ a < at' σ b) :
    holds σ (.eq (v a <' v b).lower (Val.simple (.bool true)).lower) :=
  (holds_cond σ _ rfl).2 (by
    rw [tru_vars, decide_eq_true h])

end Diamond

/-- `sqrt(y)`, called into a local. -/
def sqrtCall : Fml Sqrt [] := dl!{ [ uint z = sqrt(y); ] true }

/-- The port's clause, transcribed; `holds_ens` proves it here and in the port's own exit leaf. -/
abbrev sqrtEns : Fml Sqrt [.val .uint, .oldNet, .old, .val .uint] :=
  cdlIn![uint y, old, oldNet, uint z]{ z * z <= y ∧ y / (z + 1) < z + 1 }

/-- The frame: every ledger entry. The storage has one value (`holds_frame`). -/
abbrev sqrtFrame : Fml Sqrt [.val .uint, .oldNet, .old, .val .uint] :=
  cdlIn![uint y, old, oldNet, uint z]{ ∀ uint a; net(a) = net(oldNet, a) }

theorem ens_small {y : Nat} {q : Bool} {z : Nat} (h : ¬ 3 < y) (hq : q = true ↔ y ≠ 0)
    (hz : z = bif q then 1 else 0) : Ens y z := by
  subst hz
  cases q with
  | true => exact ⟨Nat.pos_of_ne_zero (hq.1 rfl), by decide, by
      show y / 2 < 2; omega⟩
  | false =>
    have : y = 0 := Classical.byContradiction fun h => absurd (hq.2 h) (by decide)
    subst this; exact ⟨by decide, by decide, by decide⟩

local notation "i4" => Idx.there i3
local notation "i5" => Idx.there i4
local notation "i6" => Idx.there i5

/-- **What the frame says**: the whole storage, and every ledger entry, is the one the
call was entered with. The storage half is trivial: `Sqrt` declares no state variable, so
its storage has one value and the formula need not name it. -/
theorem holds_frame (τ : State Sqrt [.val .uint, .oldNet, .old, .val .uint]) :
    holds τ sqrtFrame ↔ τ.storage = (TEnv.get i2 τ.env : Storage Sqrt) ∧
      ∀ a, Tm.netOfT τ.net a = Tm.netOfT (TEnv.get i1 τ.env : Ledger) a := by
  have one : ∀ s t : Storage Sqrt, s = t := by
    intro s t; cases s; cases t; rfl
  refine ⟨fun h => ⟨one _ _, fun a => ?_⟩, fun h a => ?_⟩
  · have h := (holds_eq_of_eval (p := .bool) (y := (true : Bool)) rfl rfl).1 (h a)
    exact congrArg some (of_decide_eq_true h)
  · exact (holds_eq_of_eval (p := .bool) (y := (true : Bool)) rfl rfl).2
      (decide_eq_true (Option.some.inj (h.2 a)))

/-- **The total specification**: `requires true`, the port's `ensures`, and the frame, by the
diamond's loop rule with the port's invariant and variant. The exceptional half is empty. The
diamond sets exhaustion aside; `sqrt_run` shows that the run returns. -/
theorem sqrt_total : TotalSpec (call_part% 1 sqrtCall) (call_part% 2 sqrtCall)
    .tt sqrtEns sqrtFrame := by
  refine ⟨FunContract.ofValid' (args := call_part% 0 sqrtCall) ?_, fun _ h => absurd trivial h⟩
  sol_symex
  intro σ p _
  refine (LabelledOld.holds_snapAt .entry _ _).2 ?_
  refine (upd_decl rfl fun _ => upd_big fun q hq => ⟨fun hc =>
    upd_copy fun wz hz _ _ => upd_half fun w5 h5 => upd_succ (half_fits p h5) fun w h =>
      upd_pop ⟨?init, fun b hI => upd_guard₂ fun u g hu hg =>
        ⟨fun hg' => ?step, fun hg' => ?exit⟩⟩, fun hc => ?small⟩)
  · exact (holds_inv _ i5 i2 .here).2 (inv_start hz h5 h (hq.1 (holds_bool true hc)))
  · have hI := (holds_inv _ i5 i2 .here).1 hI
    have hlt := hg.1 (holds_bool true hg')
    clear hg' hg
    generalize State.anon _ _ b = σ at hI hu hlt ⊢
    have hy := at_lt σ i5
    obtain ⟨hx, hf⟩ := newton_fits hy hI
    refine upd_pop (upd_copy fun wz hz _ _ => upd_div hx fun w8 h8 =>
      upd_add (Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_of_eq h8) _) hf) fun w7 h7 =>
        upd_pop (upd_half fun w h => upd_pop (upd_pop
          ⟨(holds_inv _ i6 i3 i1).2 ?_, upd_guard fun _ _ _ => ⟨?_, ?_⟩⟩)))
    · exact inv_turn hy hI hz h8 h7 h
    · exact holds_zero_le _ i4
    · refine holds_lt (a := i4) (b := i1) ?_
      show wz.1.toNat < u.1.toNat
      rw [show wz.1.toNat = at' σ .here from hz, hu]; exact hlt
  · have hI := (holds_inv _ i5 i2 .here).1 hI
    refine upd_pop (upd_pop (upd_pop (upd_pop ⟨holds_ens _ (y := i3) (z := .here) ?_, ?_⟩)))
    · exact inv_exit hI fun hlt =>
        absurd (hg.2 hlt) (by rw [show g = false from holds_bool false hg']; decide)
    · exact (holds_frame _).2 ⟨rfl, fun _ => rfl⟩
  · refine fun _ => upd_nonzero fun q0 h0 => upd_ite fun w hw => upd_pop (upd_pop (upd_pop (upd_pop
      ⟨holds_ens _ (y := i3) (z := .here) ?_, (holds_frame _).2 ⟨rfl, fun _ => rfl⟩⟩)))
    have h3 : ¬ 3 < p.1.toNat := fun h => absurd (hq.2 h) (by
      rw [show q = false from holds_bool false hc]; decide)
    show Ens p.1.toNat w.1.toNat
    exact ens_small h3 h0 hw

/-! ### The run -/

section Run
open SumInvariants.FeeOnTransfer
variable {Γ Γ₁ Γ₂ : Ctx} {σ : State Sqrt Γ}

/-- The program returns, in a state where `Q` holds: no operation it evaluates
overflows or divides by zero, and its loops end. -/
abbrev Returns (σ : State Sqrt Γ) (P : Prog Sqrt Γ Γ₁) (Q : State Sqrt Γ₁ → Prop) : Prop :=
  Runs σ P.runR Q

theorem ret_nil {Q} (h : Q σ) : Returns σ (.nil : Prog Sqrt Γ Γ) Q := runs_nil.2 h

theorem ret_set {i : Idx Γ (.val .uint)} (a : Val Sqrt Γ .uint) {n : Nat} {P : Prog Sqrt Γ Γ₁}
    {Q} (hn : num σ a = some n)
    (h : ∀ w : PrimTy.uint.Denote, w.1.toNat = n → Returns (σ.setLocal i w) P Q) :
    Returns σ (.cons (.assignLocal i a) P) Q :=
  let ⟨w, hw, _, e⟩ := num_eval σ hn
  runs_seq.2 ((runs_local (eval_ok hw)).2 ⟨w, rfl, h w e⟩)

theorem ret_decl {x : Var} (a : Val Sqrt Γ .uint) {n : Nat}
    {P : Prog Sqrt (.val .uint :: Γ) Γ₁} {Q} (hn : num σ a = some n)
    (h : ∀ w : PrimTy.uint.Denote, w.1.toNat = n → Returns (σ.push (t := .val .uint) w) P Q) :
    Returns σ (.cons (.declLocal .uint x (some a)) P) Q :=
  let ⟨w, hw, _, e⟩ := num_eval σ hn
  runs_seq.2 ((runs_decl (eval_ok hw)).2 ⟨w, rfl, h w e⟩)

theorem ret_ite {c : Val Sqrt Γ .bool} {q : Bool} {A : Prog Sqrt Γ Γ₁} {B : Prog Sqrt Γ Γ₂}
    {Γ₃ : Ctx} {P : Prog Sqrt Γ Γ₃} {Q} (hc : tru σ c = some q)
    (hA : q = true → Returns σ A fun τ => Returns (τ.drop A.ext) P Q)
    (hB : q = false → Returns σ B fun τ => Returns (τ.drop B.ext) P Q) :
    Returns σ (.cons (.ite c A B) P) Q := by
  refine runs_seq.2 ((runs_ite (tru_eval σ hc).1).2 ?_)
  cases q with
  | true => exact hA rfl
  | false => exact hB rfl

theorem ret_loop {a : LoopAnn Sqrt Γ} {c : Val Sqrt Γ .bool} {B : Prog Sqrt Γ Γ₁}
    {P : Prog Sqrt Γ Γ₂} {Q} (I : State Sqrt Γ → Prop) (rank : State Sqrt Γ → Nat) (hI : I σ)
    (guard : ∀ τ, I τ → ∃ q, tru τ c = some q)
    (step : ∀ τ, I τ → tru τ c = some true →
      Returns τ B fun τ' => I (τ'.drop B.ext) ∧ rank (τ'.drop B.ext) < rank τ)
    (exit : ∀ τ, I τ → tru τ c = some false → Returns τ P Q) :
    Returns σ (.cons (.loop a c B) P) Q := by
  have back : ∀ {τ q}, c.evalT τ = .ok q → tru τ c = some q := fun h => by unfold tru; rw [h]
  obtain ⟨o, ho, h⟩ := Stmt.loop_terminates_of_wellFounded σ a c B Nat.lt_wfRel.wf rank hI
    (fun τ h => by
      obtain ⟨q, hq⟩ := guard τ h
      cases q
      · exact .inr ((tru_eval τ hq).1)
      · exact .inl ((tru_eval τ hq).1))
    (fun τ h hc => step τ h (back hc)) (G := fun τ => Returns τ P Q)
    (fun τ h hc => exit τ h (back hc))
  exact runs_seq.2 ⟨o, ho, h⟩
end Run

/-- `z = ⌊√y⌋`. -/
def Floor (y z : Nat) : Prop := z * z ≤ y ∧ y < (z + 1) * (z + 1)

theorem Ens.floor {y z : Nat} (h : Ens y z) : Floor y z := ⟨h.1, div_succ_lt.1 h.2.2⟩

/-- `y / 2 + 1`, and each operation in it, returns. -/
theorem init_defined {Γ : Ctx} (σ : State Sqrt Γ) (y : Idx Γ (.val .uint)) :
    num σ (v y /' l 2 +' l 1) = some (at' σ y / 2 + 1) := by
  have := at_lt σ y
  rw [num_add, num_div]
  exact if_pos (by omega : at' σ y / 2 + 1 < W)

/-- `(y / x + x) / 2`, and each operation in it, returns under `newton_fits`' bounds. -/
theorem step_defined {Γ : Ctx} (σ : State Sqrt Γ) {y x : Idx Γ (.val .uint)}
    (h : 0 < at' σ x ∧ at' σ y / at' σ x + at' σ x < W) :
    num σ ((v y /' v x +' v x) /' l 2) = some ((at' σ y / at' σ x + at' σ x) / 2) := by
  rw [num_div, num_add, num_div, num_local, num_local, Option.bind_some, Option.bind_some,
    if_neg (Nat.pos_iff_ne_zero.1 h.1), Option.bind_some, Option.bind_some, if_pos h.2]
  rfl

/-- The body's run from a frame: it returns with the floor square root in the
result, and the parameter, the storage and the ledger unchanged. -/
theorem body_run (σ : State Sqrt [.val .uint, .val .uint]) (h0 : at' σ .here = 0) :
    Returns σ (call_part% 2 sqrtCall) fun τ => Ens (at' σ i1) (at' τ .here) ∧
      at' τ i1 = at' σ i1 ∧ τ.storage = σ.storage ∧ τ.net = σ.net := by
  refine ret_ite (tru_big σ i1 _ _ _) (fun hq => ?_) fun hq => ?_
  · have h3 := of_decide_eq_true hq
    refine ret_set (v i1) rfl fun wz hz => ret_decl _ (init_defined _ i1) fun w h =>
      ret_loop (fun τ => Inv (at' τ i2) (at' τ i1) (at' τ .here) ∧ at' τ i2 = at' σ i1 ∧
        τ.storage = σ.storage ∧ τ.net = σ.net) (at' · i1) ⟨?_, rfl, rfl, rfl⟩
        (fun τ _ => ⟨_, tru_vars τ .here i1⟩) (fun τ hI hc => ?_)
        fun τ hI hc => ret_nil (ret_nil ?_)
    · show Inv (at' σ i1) wz.1.toNat w.1.toNat
      rw [show w.1.toNat = at' σ i1 / 2 + 1 from h, show wz.1.toNat = at' σ i1 from hz]
      exact inv_init (at_lt σ i1) h3
    · rw [tru_vars, Option.some.injEq, decide_eq_true_eq] at hc
      have hy := at_lt τ i2
      refine ret_set (v .here) rfl fun wz hz => ret_set _ (step_defined _ (y := i2) (x := .here)
        (newton_fits hy hI.1)) fun w h => ret_nil ⟨⟨?_, hI.2⟩, ?_⟩
      · show Inv (at' τ i2) wz.1.toNat w.1.toNat
        rw [show w.1.toNat = (at' τ i2 / at' τ .here + at' τ .here) / 2 from h,
          show wz.1.toNat = at' τ .here from hz]
        exact inv_step hy hI.1
      · show wz.1.toNat < at' τ i1
        rw [show wz.1.toNat = at' τ .here from hz]; exact hc
    · rw [tru_vars, Option.some.injEq, decide_eq_false_iff_not] at hc
      exact ⟨hI.2.1 ▸ inv_exit hI.1 hc, hI.2⟩
  · have h3 := of_decide_eq_false hq
    refine ret_ite (tru_nonzero σ i1 _ _ _) (fun h => ?_) fun h => ?_
    · exact ret_set (l 1) rfl fun w hw => ret_nil (ret_nil (ret_nil
        ⟨ens_small h3 decide_eq_true_iff (by rw [h]; exact hw), rfl, rfl, rfl⟩))
    · exact ret_nil (ret_nil (ret_nil
        ⟨ens_small h3 decide_eq_true_iff (by rw [h]; exact h0), rfl, rfl, rfl⟩))

/-- `sqrt(y)` run from every caller state, for every argument. -/
theorem sqrt_run (σ : State Sqrt [.val .uint]) :
    Returns ((call_part% 1 sqrtCall).enterT σ).st (call_part% 2 sqrtCall) fun τ =>
      Floor (at' σ .here) (at' τ .here) ∧ τ.storage = σ.storage ∧ τ.net = σ.net :=
  let ⟨o, h, he, _, hs⟩ := body_run ((call_part% 1 sqrtCall).enterT σ).st rfl
  ⟨o, h, he.floor, hs⟩

/-- `2 ^ 256 - 1`, the maximal `uint`. -/
def maxWord : PrimTy.uint.Denote :=
  ⟨115792089237316195423570985008687907853269984665640564039457584007913129639935, by decide⟩

theorem maxWord_toNat : maxWord.1.toNat = W - 1 := by decide

theorem max_root {z : Nat} (h : Floor (W - 1) z) : z = 2 ^ 128 - 1 := by
  obtain ⟨h1, h2⟩ := h
  refine Nat.le_antisymm (Nat.not_lt.1 fun h => ?_) (Nat.not_lt.1 fun h => ?_)
  · have := Nat.mul_le_mul (show 2 ^ 128 ≤ z by omega) (show 2 ^ 128 ≤ z by omega)
    omega
  · have := Nat.mul_le_mul (show z + 1 ≤ 2 ^ 128 - 1 by omega) (show z + 1 ≤ 2 ^ 128 - 1 by omega)
    omega

/-- **Control.** At the maximal word the run returns `2 ^ 128 - 1`. In the state it ends in
`z + 1` returns `2 ^ 128`, but the clause `y < (z + 1) * (z + 1)` reverts, so
that clause could not replace the port's division form. -/
theorem square_form_reverts (σ : State Sqrt []) :
    let σ₁ := σ.push (t := .val .uint) maxWord
    Returns ((call_part% 1 sqrtCall).enterT σ₁).st (call_part% 2 sqrtCall) fun τ =>
      at' τ .here = 2 ^ 128 - 1 ∧ num τ (v .here +' l 1) = some (2 ^ 128) ∧
        (v i1 <' (v .here +' l 1) *' (v .here +' l 1)).evalT τ = .error .revert := by
  intro σ₁
  obtain ⟨o, h, he, -⟩ := sqrt_run σ₁
  have hz : at' o.st .here = 2 ^ 128 - 1 := max_root (maxWord_toNat ▸ he)
  have h1 : num o.st (v .here +' l 1) = some (2 ^ 128) := by
    rw [num_add, num_local, num_lit, hz]; rfl
  have h2 : tru o.st (v i1 <' (v .here +' l 1) *' (v .here +' l 1)) = none := by
    rw [tru_lt, num_mul, h1, num_local]; rfl
  refine ⟨o, h, hz, h1, ?_⟩
  rcases ok_or_revert o.st (v i1 <' (v .here +' l 1) *' (v .here +' l 1)) with ⟨w, e, _⟩ | ⟨e, _⟩
  · rw [tru, e] at h2; cases h2
  · exact e

/-- info: 'Solidity.Examples.TotalSpecs.Sqrt.spec_sqrt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms spec_sqrt
/-- info: 'Solidity.Examples.TotalSpecs.Sqrt.sqrt_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sqrt_total
/-- info: 'Solidity.Examples.TotalSpecs.Sqrt.sqrt_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sqrt_run
/-- info: 'Solidity.Examples.TotalSpecs.Sqrt.square_form_reverts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms square_form_reverts

end Solidity.Examples.TotalSpecs.Sqrt
