import Solidity.Examples.Benchmark.MathLib.CeilDiv
import Solidity.Examples.TotalSpecs.Support

/-! Total specification of OpenZeppelin's `ceilDiv(a, b)` (`Benchmark/MathLib/CeilDiv.lean`),
a division by a symbolic divisor: it returns the rounded-up quotient where `a == 0 || b != 0`
(`ceilDiv_total`) and reverts otherwise; the port's `ceilDivTarget` is proved
(`ceilDivTarget_valid`), `ceilDiv(0, 0)` included. A division by zero halts by `THalt.revert`
here, with no data (`div_zero_reverts`; `docs/semantic-gaps.md`, "Panic data"), so the
exceptional half is a revert, as `TotalSpec` asks.

`sol_symex; sol_close` closes the exceptional half only: on the normal half its bounded search
stops, on the target's leaf it exhausts its heartbeats. It has no law relating `(a - 1) / b` to
`a / b` and `a % b` at a variable `b`. -/

namespace Solidity.Examples.TotalSpecs.CeilDiv

open Solidity.Examples.Benchmark.MathLib.CeilDiv
local instance : InContract := ⟨CeilDiv⟩
open scoped Scoped

/-! ## The arithmetic, over `Nat` -/

/-- Where `b` divides `a`, `(a - 1) / b + 1` is `a / b`. -/
theorem ceil_of_dvd {a b : Nat} (ha : 0 < a) (h : b ∣ a) :
    (a - 1) / b + 1 = a / b := by
  obtain ⟨n, rfl⟩ : ∃ n, a = n + 1 := ⟨a - 1, by omega⟩
  rw [Nat.succ_div, if_pos h, Nat.add_sub_cancel]

/-- Where it does not, `(a - 1) / b + 1` is `a / b + 1`. -/
theorem ceil_of_not_dvd {a b : Nat} (ha : 0 < a) (h : ¬ b ∣ a) :
    (a - 1) / b + 1 = a / b + 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, a = n + 1 := ⟨a - 1, by omega⟩
  rw [Nat.succ_div, if_neg h, Nat.add_sub_cancel, Nat.add_zero]

/-- `(a - 1) / b + 1` is the least `q` with `a <= q * b`. -/
theorem ceil_least {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    a ≤ ((a - 1) / b + 1) * b ∧ ∀ q, a ≤ q * b → (a - 1) / b + 1 ≤ q := by
  have key (q : Nat) : (a - 1) / b < q ↔ a - 1 < q * b := Nat.div_lt_iff_lt_mul hb
  exact ⟨by have := (key _).1 (Nat.lt_add_one _); omega, fun q h => (key q).2 (by omega)⟩

/-- `2²⁵⁶`, as the closer prints it. -/
local notation "W" =>
  (115792089237316195423570985008687907853269984665640564039457584007913129639936 : Int)

/-- What the body returns, over `Int` with the checked `/`. -/
def ceilZ (a b : Int) : Int := if a = 0 then 0 else (a - 1).tdiv b + 1

/-- `ceil_of_dvd`, `ceil_of_not_dvd` at the checked operations' `Int` readings, with the
bounds a `uint256` needs. -/
theorem ceilZ_spec {a b : Int} (ha : 0 < a) (hb : 0 < b) :
    (0 ≤ a.tdiv b ∧ a.tdiv b ≤ a ∧ 0 ≤ a.tmod b ∧ a.tmod b < b) ∧
      (0 ≤ (a - 1).tdiv b ∧ ceilZ a b = (a - 1).tdiv b + 1 ∧ ceilZ a b ≤ a) ∧
      (a.tmod b = 0 → ceilZ a b = a.tdiv b) ∧
      (a.tmod b ≠ 0 → ceilZ a b = a.tdiv b + 1) := by
  rw [show ceilZ a b = (a - 1).tdiv b + 1 from if_neg (by omega)]
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.le_of_lt ha)
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.le_of_lt hb)
  have hm : 0 < m := by omega
  have hk : 0 < k := by omega
  have e : (m : Int) - 1 = ((m - 1 : Nat) : Int) := by omega
  have hle := Nat.div_le_self m k
  have hlt := Nat.mod_lt m hk
  have h1 (h : m % k = 0) := ceil_of_dvd hm (Nat.dvd_of_mod_eq_zero h)
  have h2 (h : m % k ≠ 0) := ceil_of_not_dvd hm fun hd => h (Nat.mod_eq_zero_of_dvd hd)
  have hle' := Nat.div_le_self (m - 1) k
  rw [e, ← Int.ofNat_tdiv, ← Int.ofNat_tdiv, ← Int.ofNat_tmod]
  generalize m / k = q, m % k = r, (m - 1) / k = p at *
  omega

/-- `a == 0 ? 0 : (a - 1) / b + 1` as the closer evaluates it: no operation halts where
`a == 0 || b != 0`. -/
theorem body_eval {a b : Int} (ha0 : 0 ≤ a) (ha : a < W) (hb0 : 0 ≤ b) (h : a = 0 ∨ b ≠ 0)
    {z : PrimTy.uint.Denote} (hz : z = CloseS.uintOf 0) :
    (bif decide (a = 0) then some z else
      ((if 0 ≤ a - 1 ∧ a - 1 < W then some (CloseS.uintOf (a - 1)) else none).bind
        fun x => (if b = 0 then none else some (x.val.tdiv b)).bind PrimTy.uint.ofInt?).bind
          fun x => if 0 ≤ x.val + 1 ∧ x.val + 1 < W then some (CloseS.uintOf (x.val + 1))
            else none) = some (CloseS.uintOf (ceilZ a b)) := by
  subst hz
  by_cases h0 : a = 0
  · subst h0; rfl
  · have hb : b ≠ 0 := h.resolve_left h0
    obtain ⟨-, ⟨h1, h2, h3⟩, -⟩ := ceilZ_spec (a := a) (b := b) (by omega) (by omega)
    have hW : (Semantics.uintBound : Int) = W := rfl
    rw [h2] at h3 ⊢
    have e1 : 0 ≤ a - 1 ∧ a - 1 < W := by omega
    have e2 : 0 ≤ (a - 1).tdiv b ∧ (a - 1).tdiv b < W := by omega
    simp only [h0, decide_false, cond_false, Option.bind_some, CloseS.ofInt?_uint,
      CloseS.uintOf_val', hW, e1, e2, and_self, if_true, hb, if_false,
      show 0 ≤ (a - 1).tdiv b + 1 by omega, show (a - 1).tdiv b + 1 < W by omega]

/-- The value of that result. -/
theorem result_val {a b : Int} (ha0 : 0 ≤ a) (ha : a < W) (hb0 : 0 ≤ b) (h : a = 0 ∨ b ≠ 0) :
    (CloseS.uintOf (ceilZ a b)).val = ceilZ a b := by
  have hW : (Semantics.uintBound : Int) = W := rfl
  rw [CloseS.uintOf_val', hW, if_pos]
  by_cases h0 : a = 0
  · rw [ceilZ, if_pos h0]; omega
  · have := h.resolve_left h0
    obtain ⟨-, h1, -⟩ := ceilZ_spec (a := a) (b := b) (by omega) (by omega)
    omega

/-- The converse, for the box: a body that returns `n` was in one of the port's three cases. -/
theorem body_inv {a b : Int} (ha0 : 0 ≤ a) (ha : a < W) (hb0 : 0 ≤ b)
    {z n : PrimTy.uint.Denote}
    (h : (bif decide (a = 0) then some z else
      ((if 0 ≤ a - 1 ∧ a - 1 < W then some (CloseS.uintOf (a - 1)) else none).bind
        fun x => (if b = 0 then none else some (x.val.tdiv b)).bind PrimTy.uint.ofInt?).bind
          fun x => if 0 ≤ x.val + 1 ∧ x.val + 1 < W then some (CloseS.uintOf (x.val + 1))
            else none) = some n) (hz : z = CloseS.uintOf 0) :
    (a = 0 ∧ n.val = 0) ∨ (0 < a ∧ 0 < b ∧ 0 ≤ a.tdiv b ∧ 0 ≤ a.tmod b ∧ a.tmod b < b ∧
      (a.tmod b = 0 → n.val = a.tdiv b) ∧ (a.tmod b ≠ 0 → n.val = a.tdiv b + 1)) := by
  by_cases hreq : a = 0 ∨ b ≠ 0
  · rw [body_eval ha0 ha hb0 hreq hz] at h
    rw [← Option.some.inj h, result_val ha0 ha hb0 hreq]
    by_cases h0 : a = 0
    · exact .inl ⟨h0, if_pos h0⟩
    · obtain ⟨⟨h1, -, h2, h5⟩, -, h3, h4⟩ := ceilZ_spec (a := a) (b := b) (by omega) (by omega)
      exact .inr ⟨by omega, by omega, h1, h2, h5, h3, h4⟩
  · obtain ⟨h0, rfl⟩ : a ≠ 0 ∧ b = 0 := by omega
    rw [decide_eq_false h0] at h
    cases hx : (if 0 ≤ a - 1 ∧ a - 1 < W then some (CloseS.uintOf (a - 1)) else none) <;>
      (rw [hx] at h; cases h)

/-! ## The call -/

/-- A call of the port's `ceilDiv`, for its return, body and arguments (`call_part%`). -/
def ceilCall : Fml CeilDiv [] := dl!{ [ uint q; q = ceilDiv(x, y); ] true }

/-- `requires a == 0 || b != 0`. -/
def pre : Fml CeilDiv [.val .uint, .val .uint] := cdlIn![uint a, uint b]{ a = 0 ∨ b != 0 }

/-- The locals of a postcondition: the result, the snapshots, `b`, `a`. -/
abbrev Post : Ctx := [.val .uint, .oldNet, .old, .val .uint, .val .uint]

/-! The atoms of `post` over `/` and `%`, which `cdlIn!` does not read at locals. -/

/-- `a / b` -/
def quot : Tm CeilDiv Post (.val .uint) :=
  .app2 (.binop .div rfl) (.pvV (.there (.there (.there (.there .here)))))
    (.pvV (.there (.there (.there .here))))

/-- `a % b = 0` -/
def divides : Fml CeilDiv Post :=
  .eq (.app2 (.binop .mod rfl) (.pvV (.there (.there (.there (.there .here)))))
    (.pvV (.there (.there (.there .here))))) (.app0 (.lit ⟨0, by decide⟩))

/-- `r = a / b` -/
def isQuot : Fml CeilDiv Post := .eq (.pvV .here) quot

/-- `r = a / b + 1` -/
def isQuotSucc : Fml CeilDiv Post :=
  .eq (.pvV .here) (.app2 (.binop .add rfl) quot (.app0 (.lit ⟨1, by decide⟩)))

/-- The port's three clauses, the remainder ones under `b != 0`: `ensures a == 0 -> r == 0;
ensures b != 0 -> a > 0 && a % b == 0 -> r == a / b;
ensures b != 0 -> a > 0 && a % b != 0 -> r == a / b + 1;`. -/
def post : Fml CeilDiv Post := cdlIn![uint a, uint b, old, oldNet, uint r]{
  (a = 0 → r = 0) ∧
    (b != 0 → ((a > 0 ∧ ‹divides›) → ‹isQuot›)) ∧
    (b != 0 → ((a > 0 ∧ ¬ ‹divides›) → ‹isQuotSucc›)) }

/-- `assignable \nothing;`: `CeilDiv` has no state variable to equate, so the frame formula is
`true`, which says of `CeilDiv` that the whole storage is kept (`frame_iff`). -/
def frame : Fml CeilDiv Post := cdlIn![uint a, uint b, old, oldNet, uint r]{ true }

/-- `requires a == 0 || b != 0;` with `post` and `frame`, a revert otherwise, of
`return a == 0 ? 0 : (a - 1) / b + 1;`. -/
theorem ceilDiv_total :
    TotalSpec (call_part% 1 ceilCall) (call_part% 2 ceilCall) pre post frame := by
  refine TotalSpec.ofValid' (args := call_part% 0 ceilCall) ?_ ?_
  · sol_symex
    sol_spec_prep
    rename_i a ha0 ha b hb0 hb hreq _ _ _ _
    have hreq : a = 0 ∨ b ≠ 0 := by omega
    refine ⟨_, body_eval ha0 ha hb0 hreq rfl, fun _ => ?_⟩
    rw [result_val ha0 ha hb0 hreq]
    refine ⟨fun h => if_pos h, fun h1 h2 => ?_, fun h1 h2 => ?_⟩ <;>
      (have := ceilZ_spec (a := a) (b := b) (by omega) (by omega)
       generalize ceilZ a b = c, a.tdiv b = q, a.tmod b = r at *
       omega)
  · sol_symex; sol_close

/-- **The port's `ceilDivTarget` holds**: its box obligation, no `requires`, the clauses
`a == 0 -> \result == 0`, `a > 0 && a % b == 0 -> \result == a / b` and
`a > 0 && a % b != 0 -> \result == a / b + 1` for every `a`, `b`. At `a = b = 0` the body
returns `0`; at `a > 0`, `b = 0` it reverts, which the box accepts. -/
theorem ceilDivTarget_valid : ⊢ ceilDivTarget := by
  unfold ceilDivTarget
  sol_prove (steps := 128)
  sol_leaf
  sol_spec_prep
  all_goals
    have hr := ‹(bif _ then _ else _) = some _›
    replace hr := body_inv (by assumption) (by assumption) (by assumption) hr rfl
    dsimp only at hr
    omega

/-- The formula `frame` says that the whole storage is the entry one: `CeilDiv` declares no
state variable, so it has one storage. -/
theorem frame_iff {n : Ledger} {s : Storage CeilDiv}
    {τ : State CeilDiv [.val .uint, .val .uint, .val .uint]} :
    holds (τ.withOlds [.val .uint] n s) frame ↔ τ.storage = s := by
  refine ⟨fun _ => ?_, fun _ => trivial⟩
  exact match τ.storage, s with | .nil, .nil => rfl

/-- The same of the run, by `pure` rather than by the empty layout: where the body returns, the
storage and the ledger are the entry ones. -/
theorem keeps_storage (σ : State CeilDiv [.val .uint, .val .uint])
    {o} (h : Prog.run ((call_part% 1 ceilCall).enterT σ).st (call_part% 2 ceilCall) = .ok o) :
    o.st.storage = σ.storage ∧ o.st.net = σ.net :=
  (Prog.run_frame (μ := .pure) _ (by rfl) 0 h).1.keeps (by decide)

/-! ## Division by zero, and the control -/

/-- The callee's frame at `a = 0`, `b = 0`. -/
def zeros : State CeilDiv [.val .uint, .val .uint] :=
  ((State.init CeilDiv).push (t := .val .uint) ⟨0, by decide⟩).push (t := .val .uint) ⟨0, by decide⟩

/-- `ceilDiv(0, 0)` returns `0`. -/
theorem zero_zero : (Prog.run ((call_part% 1 ceilCall).enterT zeros).st (call_part% 2 ceilCall)).map
    (fun o => (o.st.env.1 : PrimTy.uint.Denote)) = .ok ⟨0, by decide⟩ := rfl

/-- Control: `requires b != 0;` is not a total specification, whatever is ensured: it owes a
revert at `ceilDiv(0, 0)`, which returns `0` (`zero_zero`). -/
theorem not_total_of_ne (ens fr : Fml CeilDiv Post) :
    ¬ TotalSpec (call_part% 1 ceilCall) (call_part% 2 ceilCall) cdlIn![uint a, uint b]{ b != 0 }
      ens fr := by
  intro h
  obtain ⟨e, he, -⟩ := h.revert zeros (fun hz => hz rfl)
  have hz := zero_zero
  rw [he] at hz
  cases hz

/-- The exact halt where `a != 0` and `b == 0`: `(a - 1) / b` ends in `THalt.revert`. -/
theorem div_zero_reverts (σ : State CeilDiv [.val .uint, .val .uint]) (h : ¬ holds σ pre) :
    Prog.run ((call_part% 1 ceilCall).enterT σ).st (call_part% 2 ceilCall) = .error .revert := by
  obtain ⟨e, he, -⟩ := ceilDiv_total.revert σ h
  rw [he, Prog.run_revertOnly (call_part% 2 ceilCall) rfl _ e he]

/-! ## Uses at a call -/

/-- `ceilDiv_total` for a call in any context `Γ`, its result assigned to any local. -/
theorem ceilDiv_total_at {Γ : Ctx} (x : Var) (res : Option (Idx Γ (.val .uint))) :
    TotalSpec (CallRet.val .uint x res) (call_part% 2 ceilCall) pre post frame :=
  ⟨fun σ h => ceilDiv_total.normal σ h, fun σ h => ceilDiv_total.revert σ h⟩

/-- `⟨ q = ceilDiv(0, 0); ⟩ q == 0`, by the total specification: `requires` holds at `b = 0`. -/
theorem zero_zero_call : ⊨ᶠ dl!{ ⟨ q = ceilDiv(0, 0); ⟩ q == 0 } := by
  total_contract .pure (ceilDiv_total_at _ _)
  all_goals (sol_symex; sol_close)

/-- `b != 0 → ⟨ q = ceilDiv(a, b); ⟩ (a > 0 → q > 0)`, by the total specification: a symbolic
divisor, and a positive dividend is never rounded to `0`. -/
theorem pos_call : ⊨ᶠ dl!{ b != 0 → ⟨ q = ceilDiv(a, b); ⟩ (a > 0 → q > 0) } := by
  total_contract .pure (ceilDiv_total_at _ _)
  · sol_symex; sol_close
  · sol_symex
    sol_spec_prep
    have ha := ‹(0 : Int) < _›
    have hb := ‹¬ _ = (0 : Int)›
    have := ceilZ_spec ha (Int.lt_iff_le_and_ne.2 ⟨by assumption, Ne.symm hb⟩)
    omega

/-- info: 'Solidity.Examples.TotalSpecs.CeilDiv.ceil_of_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ceil_of_dvd
/-- info: 'Solidity.Examples.TotalSpecs.CeilDiv.ceil_of_not_dvd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ceil_of_not_dvd
/-- info: 'Solidity.Examples.TotalSpecs.CeilDiv.ceil_least' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ceil_least
/-- info: 'Solidity.Examples.TotalSpecs.CeilDiv.ceilDiv_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ceilDiv_total
/-- info: 'Solidity.Examples.TotalSpecs.CeilDiv.ceilDivTarget_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ceilDivTarget_valid
/-- info: 'Solidity.Examples.TotalSpecs.CeilDiv.frame_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms frame_iff
/-- info: 'Solidity.Examples.TotalSpecs.CeilDiv.keeps_storage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms keeps_storage
/-- info: 'Solidity.Examples.TotalSpecs.CeilDiv.not_total_of_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms not_total_of_ne
/-- info: 'Solidity.Examples.TotalSpecs.CeilDiv.div_zero_reverts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms div_zero_reverts
/-- info: 'Solidity.Examples.TotalSpecs.CeilDiv.zero_zero_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms zero_zero_call
/-- info: 'Solidity.Examples.TotalSpecs.CeilDiv.pos_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pos_call

end Solidity.Examples.TotalSpecs.CeilDiv
