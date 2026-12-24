import Solidity.Examples.Benchmark.SolkeyOz.OZMath
import Solidity.Examples.TotalSpecs.Support
import Solidity.Syntax.CheckedExact

/-! Total specifications of the non-reverting OpenZeppelin arithmetic, the
`tryAdd`, `trySub`, `tryMul`, `tryDiv` and `tryMod` of `OZMath` (`Benchmark/SolkeyOz/OZMath.lean`).

* The run (`Returns`): from every frame the body returns `(true, v)` where the
  checked operator gives `v` and `(false, 0)` where it reverts, and changes nothing else.
* The total specifications (`_total`): `requires true`, the port's clauses for both results.
  `OZMath` has no state variable, so no formula reads its storage and the frame formula is
  `true` (`.tt`); the run keeps the whole storage (`Returns.storage`), the heap, ledger and funds.
* `tryAdd` and `tryMul` succeed exactly when the mathematical result is a `uint`
  (`_total_exact`, the bound written without overflow; `_exact`, on the integers of the run).
* The port's obligations of `trySub`, `tryMul`, `tryDiv` and `tryMod` (`spec_…`). -/

namespace Solidity.Examples.TotalSpecs.OZMath

open Solidity.Examples.Benchmark.SolkeyOz.OZMath
open Solidity.Decide (uint_val_nonneg uint_val_lt uint_inRange uint_ofInt?_eq uint_ofInt?_isSome_iff
  wrap_inRange uintBound_eq div_zero mod_zero)
open Solidity.Semantics (Word)
open scoped Scoped

local instance : InContract := ⟨OZMath⟩

/-! ## Wrapped words -/

/-- For `a > 0`: `(a *% b) / a == b` exactly when `a * b` is within `uint`. -/
theorem mulW_div_eq_iff {a : Word} (b : Word) (ha : 0 < a.val) :
    (a.val * b.val % Semantics.uintBound).tdiv a.val = b.val ↔
      a.val * b.val < Semantics.uintBound := by
  rw [← Checked.mul_uint_exact (M := Semantics.uintBound) (uint_val_nonneg a)
    (uint_val_lt a) (uint_val_nonneg b) (uint_val_lt b)]
  exact ⟨.inr, fun h => h.resolve_left (by omega)⟩

/-- `a +% b < a` exactly when `a + b` is not within `uint`. -/
theorem addW_lt_iff (a b : Word) : (a.val + b.val) % Semantics.uintBound < a.val ↔
    ¬ a.val + b.val < Semantics.uintBound := by
  rw [← Checked.add_uint_exact (M := Semantics.uintBound) (uint_val_nonneg a)
    (uint_val_lt a) (uint_val_nonneg b) (uint_val_lt b)]
  omega

/-- `a -% b` is `a - b` exactly when `b <= a`. -/
theorem subW_eq_iff (a b : Word) :
    (a.val - b.val) % Semantics.uintBound = a.val - b.val ↔ b.val ≤ a.val := by
  have hb := uint_val_nonneg b
  have ha : a.val < Semantics.uintBound := uint_val_lt a
  refine ⟨fun h => ?_, fun h => Int.emod_eq_of_lt (by omega) (by omega)⟩
  have := Int.emod_nonneg (a.val - b.val) (b := Semantics.uintBound) (by decide)
  omega

/-! ## The runs -/

/-- The parameters `a` and `b`, `b` on top. -/
abbrev Params : Ctx := [.val .uint, .val .uint]
/-- The results `success` and `r`, `r` on top. -/
abbrev Rets : Ctx := [.val .uint, .val .bool]

def zero : Word := PrimTy.ofLit .uint 0 rfl

/-- The frame with the results `(true, v)` for `some v` and `(false, 0)` for `none`. -/
def returned (σ : State OZMath Params) (o : Option Word) : State OZMath (Rets ++ Params) :=
  (σ.push (t := .val .bool) o.isSome).push (t := .val .uint) (o.getD zero)

variable {Γ Γ' Γf : Ctx} {ret : CallRet Γ Rets Γ'} {body : Prog OZMath (Rets ++ Params) Γf}

/-- **The body never reverts**: from every frame it returns `op`'s value on the arguments, or
`(false, 0)` where the checked `op` reverts, with the rest of the state (storage, heap, ledger,
funds, parameters) as it was. -/
def Returns (ret : CallRet Γ Rets Γ') (body : Prog OZMath (Rets ++ Params) Γf)
    (op : Word → Word → Option Word) : Prop :=
  ∀ σ : State OZMath Params, (Prog.run (ret.enterT σ).st body).map (fun o => o.st.drop body.ext) =
    .ok (returned σ (op σ.env.2.1 σ.env.1))

/-- The run of a body whose operators' values are given. -/
local macro "eval_body" "[" hs:term,* "]" : tactic => `(tactic|
  (unfold Prog.run
   simp [Prog.runR, CallRet.enterT, RetBinders.enterT, TRun.seq, TRun.declLocal, TRun.ite,
    TRun.assignLocal, TRun.nil, Val.evalT, Simple.evalT, TEnv.get, TEnv.set, State.push,
    State.setLocal, BinOp.shortT, TRes.ofOpt, bind, Except.bind, pure, Except.pure, Except.map,
    boolT, $[$hs:term],*]
   try rfl))

/-- The word `n` modulo `2^256`. -/
def wrap (n : Int) : Word := ⟨n % Semantics.uintBound, wrap_inRange n⟩

theorem ofInt?_wrap (n : Int) : PrimTy.uint.ofInt? (n % Semantics.uintBound) = some (wrap n) :=
  uint_ofInt?_eq (Int.emod_nonneg _ (by decide)) (Int.emod_lt_of_pos _ (by decide))

theorem ofInt?_of_lt {n : Int} (h0 : 0 ≤ n) (h : n < Semantics.uintBound) :
    PrimTy.uint.ofInt? n = some (wrap n) := by
  rw [← ofInt?_wrap, Int.emod_eq_of_lt h0 h]

theorem ofInt?_none {n : Int} (h : ¬ (0 ≤ n ∧ n < Semantics.uintBound)) :
    PrimTy.uint.ofInt? n = none := by
  rw [← Option.not_isSome_iff_eq_none, uint_ofInt?_isSome_iff]; exact h

/-- `/` and `%` read `(if b = 0 then none else some n).bind ofInt?`: a word where `b` is not `0`
(`div_zero` and `mod_zero` are the other case). -/
theorem quot_some {b : Word} {n : Int} (h : b.val ≠ 0) (h0 : 0 ≤ n) (h1 : n < Semantics.uintBound) :
    ∃ v : Word, v.val = n ∧
      (if b.val = 0 then none else some n).bind PrimTy.uint.ofInt? = some v :=
  ⟨⟨n, uint_inRange h0 h1⟩, rfl, by rw [if_neg h]; exact uint_ofInt?_eq h0 h1⟩

theorem div_some (a : Word) {b : Word} (h : b.val ≠ 0) :
    ∃ v : Word, v.val = a.val.tdiv b.val ∧ BinOp.evalT .div (p := .uint) rfl a b = some v :=
  quot_some h (Int.tdiv_nonneg (uint_val_nonneg a) (uint_val_nonneg b))
    (Int.lt_of_le_of_lt (Int.tdiv_le_self b.val (uint_val_nonneg a)) (uint_val_lt a))

theorem mod_some (a : Word) {b : Word} (h : b.val ≠ 0) :
    ∃ v : Word, v.val = a.val.tmod b.val ∧ BinOp.evalT .mod (p := .uint) rfl a b = some v :=
  quot_some h (Int.tmod_nonneg b.val (uint_val_nonneg a)) (Int.lt_trans (Int.tmod_lt_of_pos a.val
    (Int.lt_iff_le_and_ne.2 ⟨uint_val_nonneg b, h.symm⟩)) (uint_val_lt b))

theorem isSome_iff_ne {o : Option Word} {b : Word} {P : Word → Prop} (h0 : b.val = 0 → o = none)
    (h1 : b.val ≠ 0 → ∃ v, P v ∧ o = some v) : o.isSome = true ↔ b.val ≠ 0 := by
  by_cases h : b.val = 0
  · simp [h0 h, h]
  · obtain ⟨v, -, e⟩ := h1 h; simp [e, h]

/-- `b != 0` as the formula reads it. -/
theorem ne_zero_iff (b : Word) : b.val ≠ 0 ↔ ¬ some b = some (PrimTy.ofLit .uint 0 rfl) :=
  not_congr ⟨fun h => congrArg some (Subtype.ext h),
    fun h => congrArg Subtype.val (Option.some.inj h)⟩

def tryAddCall : Fml OZMath [] := dl!{ [ (bool s, uint256 r) = tryAdd(a, b); ] true }
def trySubCall : Fml OZMath [] := dl!{ [ (bool s, uint256 r) = trySub(a, b); ] true }
def tryMulCall : Fml OZMath [] := dl!{ [ (bool s, uint256 r) = tryMul(a, b); ] true }
def tryDivCall : Fml OZMath [] := dl!{ [ (bool s, uint256 r) = tryDiv(a, b); ] true }
def tryModCall : Fml OZMath [] := dl!{ [ (bool s, uint256 r) = tryMod(a, b); ] true }

/-- `uint256 c = a + b; if (c < a) { return (false, 0); }; return (true, c);` -/
theorem tryAdd_returns : Returns (call_part% 1 tryAddCall) (call_part% 2 tryAddCall)
    (BinOp.evalT .add rfl) := by
  rintro ⟨st, H, hp, ⟨b, a, u⟩, net, sb, tx⟩
  have e : BinOp.evalT .addW (p := .uint) rfl a b = some (wrap (a.val + b.val)) := ofInt?_wrap _
  have ha := uint_val_nonneg a
  have hb := uint_val_nonneg b
  have hw := addW_lt_iff a b
  show _ = Except.ok (returned _ (PrimTy.uint.ofInt? (a.val + b.val)))
  by_cases h : a.val + b.val < Semantics.uintBound
  · have c : BinOp.evalT .lt (p := .uint) rfl (wrap (a.val + b.val)) a = some false :=
      congrArg some (decide_eq_false (fun hc => hw.1 hc h))
    rw [ofInt?_of_lt (by omega) h]
    eval_body [e, c]
  · have c : BinOp.evalT .lt (p := .uint) rfl (wrap (a.val + b.val)) a = some true :=
      congrArg some (decide_eq_true (hw.2 h))
    rw [ofInt?_none (fun hc => h hc.2)]
    eval_body [e, c]

/-- `if (b > a) { return (false, 0); }; return (true, a - b);`, unchecked. -/
theorem trySub_returns : Returns (call_part% 1 trySubCall) (call_part% 2 trySubCall)
    (BinOp.evalT .sub rfl) := by
  rintro ⟨st, H, hp, ⟨b, a, u⟩, net, sb, tx⟩
  have e : BinOp.evalT .subW (p := .uint) rfl a b = some (wrap (a.val - b.val)) := ofInt?_wrap _
  have ha : a.val < Semantics.uintBound := uint_val_lt a
  have hb := uint_val_nonneg b
  show _ = Except.ok (returned _ (PrimTy.uint.ofInt? (a.val - b.val)))
  by_cases h : a.val < b.val
  · have c : BinOp.evalT .gt (p := .uint) rfl b a = some true := congrArg some (decide_eq_true h)
    rw [ofInt?_none (by omega)]
    eval_body [e, c]
  · have c : BinOp.evalT .gt (p := .uint) rfl b a = some false := congrArg some (decide_eq_false h)
    rw [ofInt?_of_lt (by omega) (by omega)]
    eval_body [e, c]

/-- `if (a == 0) { return (true, 0); }; uint256 c = a * b;
if (c / a != b) { return (false, 0); }; return (true, c);`, unchecked. -/
theorem tryMul_returns : Returns (call_part% 1 tryMulCall) (call_part% 2 tryMulCall)
    (BinOp.evalT .mul rfl) := by
  rintro ⟨st, H, hp, ⟨b, a, u⟩, net, sb, tx⟩
  have ha := uint_val_nonneg a
  have hb := uint_val_nonneg b
  show _ = Except.ok (returned _ (PrimTy.uint.ofInt? (a.val * b.val)))
  by_cases h0 : a.val = 0
  · have c : BinOp.evalT .eqB (p := .uint) rfl a (PrimTy.ofLit .uint 0 rfl) = some true :=
      congrArg some (decide_eq_true h0)
    rw [h0, Int.zero_mul]
    eval_body [c]
  · have c : BinOp.evalT .eqB (p := .uint) rfl a (PrimTy.ofLit .uint 0 rfl) = some false :=
      congrArg some (decide_eq_false h0)
    have e : BinOp.evalT .mulW (p := .uint) rfl a b = some (wrap (a.val * b.val)) := ofInt?_wrap _
    have hw := mulW_div_eq_iff b (show 0 < a.val by omega)
    obtain ⟨q, hq, d⟩ := div_some (wrap (a.val * b.val)) h0
    by_cases h : a.val * b.val < Semantics.uintBound
    · have n : BinOp.evalT .neB (p := .uint) rfl q b = some false :=
        congrArg some (by rw [decide_eq_true (hq.trans (hw.2 h))]; rfl)
      rw [ofInt?_of_lt (Int.mul_nonneg ha hb) h]
      eval_body [c, e, d, n]
    · have n : BinOp.evalT .neB (p := .uint) rfl q b = some true :=
        congrArg some (by rw [decide_eq_false (fun hc => h (hw.1 (hq.symm.trans hc)))]; rfl)
      rw [ofInt?_none (fun hc => h hc.2)]
      eval_body [c, e, d, n]

/-- The run of `if (b == 0) { return (false, 0); }; return (true, a op b);`: `op` reverts at a
zero divisor (`div0`) only (`quot`). -/
local macro "quot_returns" op:term:max div0:term:max quot:term:max : tactic => `(tactic|
  (rintro ⟨st, H, hp, ⟨b, a, u⟩, net, sb, tx⟩
   show _ = Except.ok (returned _ (BinOp.evalT $op (p := .uint) rfl a b))
   by_cases h : b.val = 0
   · have c : BinOp.evalT .eqB (p := .uint) rfl b (PrimTy.ofLit .uint 0 rfl) = some true :=
       congrArg some (decide_eq_true h)
     rw [show BinOp.evalT $op (p := .uint) rfl a b = none from $div0 rfl a b rfl h]
     eval_body [c]
   · have c : BinOp.evalT .eqB (p := .uint) rfl b (PrimTy.ofLit .uint 0 rfl) = some false :=
       congrArg some (decide_eq_false h)
     obtain ⟨v, -, e⟩ := $quot a h
     rw [e]
     eval_body [c, e]))

theorem tryDiv_returns : Returns (call_part% 1 tryDivCall) (call_part% 2 tryDivCall)
    (BinOp.evalT .div rfl) := by quot_returns BinOp.div div_zero div_some

theorem tryMod_returns : Returns (call_part% 1 tryModCall) (call_part% 2 tryModCall)
    (BinOp.evalT .mod rfl) := by quot_returns BinOp.mod mod_zero mod_some

/-! ## The total specifications -/

/-- A total specification of a body that never reverts, from the clauses where it returns. -/
theorem Returns.total {op : Word → Word → Option Word} (h : Returns ret body op)
    {ens frame : Fml OZMath (Rets ++ (Olds ++ Params))}
    (he : ∀ σ : State OZMath Params, holds
      ((returned σ (op σ.env.2.1 σ.env.1)).withOlds Rets σ.net σ.storage) (.and ens frame)) :
    TotalSpec ret body .tt ens frame := by
  refine ⟨fun σ _ => ?_, fun σ hσ => absurd trivial hσ⟩
  rw [h σ]
  exact ⟨he σ, fun hp => nomatch hp⟩

/-- **The frame**: the body returns, and keeps the whole storage. -/
theorem Returns.storage {op : Word → Word → Option Word} (h : Returns ret body op)
    (σ : State OZMath Params) :
    ∃ o, Prog.run (ret.enterT σ).st body = .ok o ∧ o.st.storage = σ.storage := by
  have hr := h σ
  revert hr
  cases Prog.run (ret.enterT σ).st body with
  | error e => exact fun hr => nomatch hr
  | ok o => exact fun hr => ⟨o, rfl, congrArg State.storage (Except.ok.inj hr)⟩

/-- `success -> r == v` and `!success -> r == 0`, `v` the checked operator's value. -/
theorem clauses (o : Option Word) : (some o.isSome = some true → some (o.getD zero) = o) ∧
    (¬ some o.isSome = some true → some (o.getD zero) = some zero) := by
  cases o <;> simp

/-- `success <-> P`, two implications as the formula reads it. -/
theorem success_iff {o : Option Word} {P : Prop} (h : o.isSome = true ↔ P) :
    (some o.isSome = some true → P) ∧ (P → some o.isSome = some true) :=
  ⟨fun hs => h.1 (Option.some.inj hs), fun hp => congrArg some (h.2 hp)⟩

/-- `requires true; ensures success -> r == a + b; ensures !success -> r == 0;` -/
theorem tryAdd_total : TotalSpec (call_part% 1 tryAddCall) (call_part% 2 tryAddCall)
    cdlIn![uint a, uint b]{ true }
    cdlIn![uint a, uint b, old, oldNet, bool success, uint r]{
      (success = true → r = a + b) ∧ (¬ success = true → r = 0) } .tt :=
  tryAdd_returns.total fun _ => ⟨clauses _, trivial⟩

/-- `requires true; ensures success <-> b <= a; ensures success -> r == a - b;
ensures !success -> r == 0;` -/
theorem trySub_total : TotalSpec (call_part% 1 trySubCall) (call_part% 2 trySubCall)
    cdlIn![uint a, uint b]{ true }
    cdlIn![uint a, uint b, old, oldNet, bool success, uint r]{
      (success = true ↔ b <= a) ∧ (success = true → r = a - b) ∧ (¬ success = true → r = 0) } .tt :=
  trySub_returns.total fun σ => ⟨⟨by
    have ha := uint_val_lt σ.env.2.1
    have hb := uint_val_nonneg σ.env.1
    refine success_iff (P := some (decide (σ.env.1.val ≤ σ.env.2.1.val)) = some true)
      ((uint_ofInt?_isSome_iff (σ.env.2.1.val - σ.env.1.val)).trans ?_)
    simp only [Option.some_inj, decide_eq_true_eq]
    omega, clauses _⟩, trivial⟩

/-- `requires true; ensures success -> r == a * b; ensures !success -> r == 0;` -/
theorem tryMul_total : TotalSpec (call_part% 1 tryMulCall) (call_part% 2 tryMulCall)
    cdlIn![uint a, uint b]{ true }
    cdlIn![uint a, uint b, old, oldNet, bool success, uint r]{
      (success = true → r = a * b) ∧ (¬ success = true → r = 0) } .tt :=
  tryMul_returns.total fun _ => ⟨clauses _, trivial⟩

/-- `requires true; ensures success <-> b != 0; ensures success -> r == a / b;
ensures !success -> r == 0;` -/
theorem tryDiv_total : TotalSpec (call_part% 1 tryDivCall) (call_part% 2 tryDivCall)
    cdlIn![uint a, uint b]{ true }
    cdlIn![uint a, uint b, old, oldNet, bool success, uint r]{
      (success = true ↔ b != 0) ∧ (success = true → r = a / b) ∧ (¬ success = true → r = 0) } .tt :=
  tryDiv_returns.total fun _ => ⟨⟨success_iff
    ((isSome_iff_ne (div_zero (p := .uint) rfl _ _ rfl ·) (div_some _)).trans
      (ne_zero_iff _)), clauses _⟩, trivial⟩

/-- `r == a % b`, a term: the notation of `cdlIn!` has no `%`. -/
def resultMod : Fml OZMath (Rets ++ (Olds ++ Params)) :=
  .eq (.pvV .here) (.app2 (.binop .mod rfl)
    (.pvV (.there (.there (.there (.there (.there .here))))))
    (.pvV (.there (.there (.there (.there .here))))))

/-- `requires true; ensures success <-> b != 0; ensures success -> r == a % b;
ensures !success -> r == 0;` -/
theorem tryMod_total : TotalSpec (call_part% 1 tryModCall) (call_part% 2 tryModCall)
    cdlIn![uint a, uint b]{ true }
    cdlIn![uint a, uint b, old, oldNet, bool success, uint r]{
      (success = true ↔ b != 0) ∧ (success = true → ‹resultMod›) ∧ 
        (¬ success = true → r = 0) } .tt :=
  tryMod_returns.total fun _ => ⟨⟨success_iff
    ((isSome_iff_ne (mod_zero (p := .uint) rfl _ _ rfl ·) (mod_some _)).trans
      (ne_zero_iff _)), clauses _⟩, trivial⟩

/-! ## Success exactly within `uint` -/

/-- `tryAdd` with `ensures success <-> a <= type(uint256).max - b`: it succeeds exactly when
`a + b` is within `uint`, written without overflow. -/
theorem tryAdd_total_exact : TotalSpec (call_part% 1 tryAddCall) (call_part% 2 tryAddCall)
    cdlIn![uint a, uint b]{ true }
    cdlIn![uint a, uint b, old, oldNet, bool success, uint r]{
      (success = true ↔
        a <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - b) ∧
      (success = true → r = a + b) ∧ (¬ success = true → r = 0) } .tt :=
  tryAdd_returns.total fun σ => ⟨⟨by
    have a0 := uint_val_nonneg σ.env.2.1
    have b0 := uint_val_nonneg σ.env.1
    have b1 := uint_val_lt σ.env.1
    have hM := uintBound_eq
    refine success_iff (P := ((PrimTy.uint.ofInt?
      (115792089237316195423570985008687907853269984665640564039457584007913129639935
      - σ.env.1.val)).bind fun y => some (decide (σ.env.2.1.val ≤ y.val))) = some true)
      ((uint_ofInt?_isSome_iff (σ.env.2.1.val + σ.env.1.val)).trans ?_)
    rw [uint_ofInt?_eq (by omega) (by omega)]
    simp only [Option.bind_some, Option.some_inj, decide_eq_true_eq]
    omega, clauses _⟩, trivial⟩

/-- `tryMul` with `ensures success <-> a == 0 || b <= type(uint256).max / a`: it succeeds
exactly when `a * b` is within `uint`, written without overflow. -/
theorem tryMul_total_exact : TotalSpec (call_part% 1 tryMulCall) (call_part% 2 tryMulCall)
    cdlIn![uint a, uint b]{ true }
    cdlIn![uint a, uint b, old, oldNet, bool success, uint r]{
      (success = true ↔ (a = 0 ∨
        b <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 / a)) ∧
      (success = true → r = a * b) ∧ (¬ success = true → r = 0) } .tt := by
  refine tryMul_returns.total fun σ => ⟨⟨?_, clauses _⟩, trivial⟩
  have a0 := uint_val_nonneg σ.env.2.1
  have b0 := uint_val_nonneg σ.env.1
  have hM := uintBound_eq
  let max : Word := PrimTy.ofLit .uint
    115792089237316195423570985008687907853269984665640564039457584007913129639935 rfl
  refine success_iff (P := ¬ (¬ some σ.env.2.1 = some (PrimTy.ofLit .uint 0 rfl) ∧
    ¬ ((BinOp.evalT .div (p := .uint) rfl max σ.env.2.1).bind fun y =>
      some (decide (σ.env.1.val ≤ y.val))) = some true))
    ((uint_ofInt?_isSome_iff (σ.env.2.1.val * σ.env.1.val)).trans ?_)
  rw [← ne_zero_iff]
  by_cases h : σ.env.2.1.val = 0
  · rw [h]; simp
  · obtain ⟨v, hv, e⟩ := div_some max h
    have hmax : max.val =
        115792089237316195423570985008687907853269984665640564039457584007913129639935 := rfl
    rw [Int.tdiv_eq_ediv_of_nonneg (uint_val_nonneg max), hmax] at hv
    have hl := Int.le_ediv_iff_mul_le (a := σ.env.1.val) (b := max.val)
      (show 0 < σ.env.2.1.val by omega)
    have := Int.mul_nonneg a0 b0
    rw [hmax, ← hv, Int.mul_comm] at hl
    simp only [e, h, Option.bind_some, Option.some_inj, decide_eq_true_eq, not_false_eq_true,
      ne_eq, true_and, Classical.not_not, hl]
    omega

/-- At a run, on integers: the body returns, `success` exactly when `n < 2^256`, and `r` is then
`n`, otherwise `0`; the rest of the state is as it was. -/
def ExactRun (ret : CallRet Γ Rets Γ') (body : Prog OZMath (Rets ++ Params) Γf)
    (σ : State OZMath Params) (n : Int) : Prop :=
  ∃ o, Prog.run (ret.enterT σ).st body = .ok o ∧ ∃ (success : Bool) (r : Word),
    o.st.drop body.ext = (σ.push (t := .val .bool) success).push (t := .val .uint) r ∧
    (success = true ↔ n < Semantics.uintBound) ∧
    r.val = if n < Semantics.uintBound then n else 0

theorem ExactRun.of_returns {σ : State OZMath Params} {n : Int}
    (h : (Prog.run (ret.enterT σ).st body).map (fun o => o.st.drop body.ext) =
      .ok (returned σ (PrimTy.uint.ofInt? n))) (h0 : 0 ≤ n) : ExactRun ret body σ n := by
  revert h
  unfold ExactRun
  cases Prog.run (ret.enterT σ).st body with
  | error e => exact fun h => nomatch h
  | ok o =>
    refine fun h => ⟨o, rfl, _, _, Except.ok.inj h, ?_⟩
    by_cases hn : n < Semantics.uintBound
    · rw [ofInt?_of_lt h0 hn, if_pos hn]
      exact ⟨iff_of_true rfl hn, Int.emod_eq_of_lt h0 hn⟩
    · rw [ofInt?_none (fun hc => hn hc.2), if_neg hn]
      exact ⟨iff_of_false Bool.false_ne_true hn, rfl⟩

/-- `tryAdd` succeeds exactly when `a + b < 2^256`. -/
theorem tryAdd_exact (σ : State OZMath Params) : ExactRun (call_part% 1 tryAddCall)
    (call_part% 2 tryAddCall) σ (σ.env.2.1.val + σ.env.1.val) :=
  .of_returns (tryAdd_returns σ) (Int.add_nonneg (uint_val_nonneg _) (uint_val_nonneg _))

/-- `tryMul` succeeds exactly when `a * b < 2^256`. -/
theorem tryMul_exact (σ : State OZMath Params) : ExactRun (call_part% 1 tryMulCall)
    (call_part% 2 tryMulCall) σ (σ.env.2.1.val * σ.env.1.val) :=
  .of_returns (tryMul_returns σ) (Int.mul_nonneg (uint_val_nonneg _) (uint_val_nonneg _))

/-! ## The port's obligations

`sol_close` does not split the merged conditional updates (`{ se3 := (se6 ? false : se3) }`),
and has no law for a wrapped product divided back; so each leaf is merged,
evaluated by `sol_close_eval` and its conditions decided here. -/

local notation "W256" =>
  (115792089237316195423570985008687907853269984665640564039457584007913129639936 : Int)

/-- The updates of an evaluated leaf, their conditions decided by the given facts. -/
local macro "leaf_simp" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp [Modality.wp, Close.optRes, CloseS.LandedAll, CloseS.uintOf, $hs,*])

/-- `ensures success <-> b <= a`, `success -> r == a - b`, `!success -> r == 0`. -/
theorem spec_trySub : ⊢ trySub_obligation := by
  unfold trySub_obligation
  sol_prove (steps := 128)
  sol_leaf; sol_merge; sol_close_eval
  intro a a0 a1 b b0 b1 _ _ _ _ _ _ _
  by_cases h : a < b
  · leaf_simp [h]
  · have l : a - b < W256 := by omega
    have g : b ≤ a := by omega
    have e := Int.emod_eq_of_lt (show 0 ≤ a - b by omega) l
    have w : PrimTy.uint.inRange (a - b) = true := uint_inRange (by omega) l
    leaf_simp [h, e, l, g, w]

/-- `ensures success -> r == a * b`, `!success -> r == 0`. -/
theorem spec_tryMul : ⊢ tryMul_obligation := by
  unfold tryMul_obligation
  sol_prove (steps := 128)
  all_goals (sol_leaf; sol_merge)
  case leaf1 =>
    sol_close_eval
    intro a a0 a1 b b0 b1 _ _ _ _ _ _ _
    by_cases h : a = 0 <;> leaf_simp [h]
  case leaf2 =>
    sol_close_eval
    intro a a0 a1 b b0 b1 _ _ _ _ _ _ _
    by_cases h : a = 0
    · leaf_simp [h]
    have hw : (a * b % W256).tdiv a = b ↔ a * b < W256 := mulW_div_eq_iff
      (a := ⟨a, uint_inRange a0 a1⟩) ⟨b, uint_inRange b0 b1⟩ (show 0 < a by omega)
    have p0 := Int.mul_nonneg a0 b0
    by_cases l : a * b < W256
    · leaf_simp [h, hw.2 l, l, p0, Int.emod_eq_of_lt p0 l]
    · leaf_simp [h, mt hw.1 l]

/-- `ensures success <-> b != 0`, `success -> r == a / b`, `!success -> r == 0`. -/
theorem spec_tryDiv : ⊢ tryDiv_obligation := by
  unfold tryDiv_obligation
  sol_prove (steps := 128)
  sol_leaf; sol_merge; sol_close_eval
  intro a a0 a1 b b0 b1 _ _ _ _ _ _ _
  by_cases h : b = 0
  · leaf_simp [h]
  · have q0 := Int.tdiv_nonneg a0 b0
    have q1 := Int.lt_of_le_of_lt (Int.tdiv_le_self b a0) a1
    leaf_simp [h, uint_ofInt?_eq q0 q1, q0, q1]

/-- `ensures success <-> b != 0`, `success -> r == a % b`, `!success -> r == 0`. -/
theorem spec_tryMod : ⊢ tryMod_obligation := by
  unfold tryMod_obligation
  sol_prove (steps := 128)
  sol_leaf; sol_merge; sol_close_eval
  intro a a0 a1 b b0 b1 _ _ _ _ _ _ _
  by_cases h : b = 0
  · leaf_simp [h]
  · have q0 := Int.tmod_nonneg b a0
    have q1 := Int.lt_trans (Int.tmod_lt_of_pos a (show 0 < b by omega)) b1
    leaf_simp [h, uint_ofInt?_eq q0 q1, q0, q1]

/-! ## Control -/

/-- `tryMul` does not succeed for all arguments: at `a = 2^255` and `b = 2` the product
is not within `uint`. -/
theorem tryMul_not_always : ¬ TotalSpec (call_part% 1 tryMulCall) (call_part% 2 tryMulCall)
    cdlIn![uint a, uint b]{ true }
    cdlIn![uint a, uint b, old, oldNet, bool success, uint r]{ success = true } .tt := by
  intro h
  let σ : State OZMath Params := (State.init OZMath).withEnv
    (PrimTy.ofLit .uint 2 rfl, PrimTy.ofLit .uint
      57896044618658097711785492504343953926634992332820282019728792003956564819968 rfl, ())
  have hn := h.normal σ trivial
  rw [tryMul_returns σ] at hn
  have hs : (PrimTy.uint.ofInt? (σ.env.2.1.val * σ.env.1.val)).isSome = true :=
    Option.some.inj hn.1.1
  have : (57896044618658097711785492504343953926634992332820282019728792003956564819968 * 2 : Int) <
    ((2 ^ 256 : Nat) : Int) := ((uint_ofInt?_isSome_iff _).1 hs).2
  have := uintBound_eq
  omega

-- Every result above rests on the standard axioms only.
open Lean Elab Command in run_elab do
  for decl in [``mulW_div_eq_iff, ``addW_lt_iff, ``subW_eq_iff, ``tryAdd_returns, ``trySub_returns,
      ``tryMul_returns, ``tryDiv_returns, ``tryMod_returns, ``tryAdd_total, ``trySub_total,
      ``tryMul_total, ``tryDiv_total, ``tryMod_total, ``tryAdd_total_exact, ``tryMul_total_exact,
      ``tryAdd_exact, ``tryMul_exact, ``spec_trySub, ``spec_tryMul, ``spec_tryDiv, ``spec_tryMod,
      ``Returns.storage, ``tryMul_not_always] do
    let deps ← collectAxioms decl
    unless deps.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "unexpected logical dependencies of {decl}: {deps}"

end Solidity.Examples.TotalSpecs.OZMath
