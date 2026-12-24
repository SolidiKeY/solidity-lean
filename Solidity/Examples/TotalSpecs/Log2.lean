import Solidity.Examples.Benchmark.MathLib.Log2
import Solidity.Examples.TotalSpecs.Support

/-!
# A total specification of the binary logarithm

The port `Examples/Benchmark/MathLib/Log2.lean` defines `NaturalSpec` and
leaves its obligation `log2Target` unknown, since the leaf joins eight
conditional updates.  Here the run of the body is followed line by line
instead: the first seven lines by `line_run`, the eighth, which does not shift
`value`, by `lastLine_run`, both for every width where the sum does not wrap.
An invariant (`Inv`) composes them, so no goal splits on two lines at once.

`log2_natural`: from every state `log2` returns, with a result that satisfies
`NaturalSpec` and is below `256`, and storage, ledger and funds as they were.
`log2_total`: the `TotalSpec` with `requires` true.  `log2Target_valid`: the
port's obligation, from `log2_run` and not from `log2_total`
(`log2_writes_param`).
-/

namespace Solidity.Examples.TotalSpecs.Log2

open Solidity.Examples.Benchmark.MathLib.Log2
open scoped Scoped

local instance : InContract := ⟨Log2⟩

/-! ## Over the naturals -/

/-- **One step**: if `value >> k` is positive, the logarithm of `value` is `k`
plus that of `value >> k`; otherwise `value` is below `2 ^ k`. -/
theorem log2_step (value k : Nat) :
    (0 < value >>> k → value.log2 = k + (value >>> k).log2) ∧
      (¬ 0 < value >>> k → value < 2 ^ k) := by
  have hp : 0 < 2 ^ k := Nat.two_pow_pos k
  rw [Nat.shiftRight_eq_div_pow]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hv : value ≠ 0 := by rintro rfl; simp at h
    have h1 := Nat.log2_self_le (Nat.ne_of_gt h)
    have h2 := Nat.lt_log2_self (n := value / 2 ^ k)
    rw [Nat.log2_eq_iff hv, Nat.add_assoc, Nat.pow_add, Nat.pow_add, Nat.mul_comm (2 ^ k),
      Nat.mul_comm (2 ^ k)]
    exact ⟨(Nat.le_div_iff_mul_le hp).1 h1, (Nat.div_lt_iff_lt_mul hp).1 h2⟩
  · exact (Nat.div_eq_zero_iff_lt hp).1 (Nat.eq_zero_of_not_pos h)

/-- The logarithm satisfies the port's specification. -/
theorem naturalSpec_log2 (value : Nat) : NaturalSpec value value.log2 :=
  ⟨by rintro rfl; exact Nat.log2_zero,
    fun h => ⟨Nat.log2_self_le (Nat.ne_of_gt h), Nat.lt_log2_self⟩⟩

/-! ## One line -/

variable {C : Contract}

abbrev U : LTy := .val .uint

/-- The number a `uint` holds. -/
abbrev nat (a : PrimTy.uint.Denote) : Nat := a.1.toNat

/-- The frame `r, ret, value` of the body: the local `result`, the return
variable and the parameter. -/
abbrev frame {Γ : Ctx} (σ : State C Γ) (r ret value : PrimTy.uint.Denote) : State C [U, U, U] :=
  σ.withEnv (r, (ret, (value, ())))

section Line

variable (k : Nat) (hk : PrimTy.uint.inRange (k : Int) = true)

/-- `value >> k` -/
abbrev shifted : Val C [U, U, U] .uint :=
  .binop .shr rfl rfl (.simple (.local (.there (.there .here)))) (.simple (.lit k hk))

/-- `value >> k > 0` -/
abbrev positive : Val C [U, U, U] .bool := .binop .gt rfl rfl (shifted k hk) (.simple (.lit 0 rfl))

/-- `value >>= k;` -/
abbrev shift : Stmt C [U, U, U] [U, U, U] := .assignLocal (.there (.there .here)) (shifted k hk)

/-- `result += k;`, unchecked. -/
abbrev bump : Stmt C [U, U, U] [U, U, U] :=
  .assignLocal .here (.binop .addW rfl rfl (.simple (.local .here)) (.simple (.lit k hk)))

/-- `if (value >> k > 0) { value >>= k; result += k; }` -/
abbrev line : Stmt C [U, U, U] [U, U, U] :=
  .ite (positive k hk) (.cons (shift k hk) (.cons (bump k hk) .nil)) .nil

/-- `if (value >> k > 0) { result += k; }`, the shape of the eighth line. -/
abbrev lastLine : Stmt C [U, U, U] [U, U, U] :=
  .ite (positive k hk) (.cons (bump k hk) .nil) .nil

end Line

theorem uint_nat (a : PrimTy.uint.Denote) : a.1 = (nat a : Int) ∧ nat a < 2 ^ 256 :=
  ⟨(Decide.uint_toNat_cast a).symm, Decide.uint_toNat_lt a⟩

theorem runSt_cons_ok {Γ Γ₁ Γ₂ : Ctx} {σ : State C Γ} {τ : State C Γ₁} {s : Stmt C Γ Γ₁}
    {P : Prog C Γ₁ Γ₂} (h : Stmt.runSt σ s = .ok τ) :
    Prog.runSt σ (.cons s P) = Prog.runSt τ P := by
  rw [Prog.runSt_cons, h]; rfl

section Run

variable {Γ : Ctx} (σ : State C Γ) (r ret value : PrimTy.uint.Denote)
  (k : Nat) (hk : PrimTy.uint.inRange (k : Int) = true)

omit ret value r in
/-- A binary operator on two simple operands, the operator kept folded. -/
theorem binop_eval {p : PrimTy} {op : BinOp} (hs : op.shortCircuits = false)
    (ha : op.accepts p = true) (a b : Simple C Γ p) :
    (Val.binop op ha rfl (.simple a) (.simple b)).evalT σ =
      TRes.ofOpt (op.evalT ha (a.evalT σ) (b.evalT σ)) := by
  simp only [Val.evalT, BinOp.shortT_none hs]
  rfl

/-- The model's `value >> k` is the shift of naturals, at every width. -/
theorem shifted_eval : ∃ w, (shifted k hk).evalT (frame σ r ret value) = .ok w ∧
    nat w = nat value >>> k := by
  obtain ⟨hv, hlt⟩ := uint_nat value
  have key : BinOp.arithInt .shr value.1 k = some ((nat value >>> k : Nat) : Int) := by
    rw [Nat.shiftRight_eq_div_pow, hv]
    simp only [BinOp.arithInt, Int.toNat_natCast]
    split
    · simp
    · have : nat value < 2 ^ k :=
        Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega))
      rw [Nat.div_eq_of_lt this, if_neg (Int.not_lt.2 (Int.natCast_nonneg _)), Int.natCast_zero]
  obtain ⟨w, hw, hw'⟩ := Decide.uint_ofInt?_some (n := ((nat value >>> k : Nat) : Int))
    (Int.natCast_nonneg _)
    (by have := Nat.shiftRight_le (nat value) k; omega)
  refine ⟨w, ?_, by rw [nat, hw', Int.toNat_natCast]⟩
  have he : (shifted k hk).evalT (frame σ r ret value) =
      TRes.ofOpt (BinOp.evalT .shr (p := .uint) rfl value (PrimTy.ofLit .uint k hk)) :=
    binop_eval _ rfl rfl _ _
  rw [he]
  simp only [BinOp.evalT, BinOp.evalNum]
  rw [show (PrimTy.ofLit .uint k hk).1 = (k : Int) from rfl, key, Option.bind_some, hw]; rfl

theorem positive_eval : (positive k hk).evalT (frame σ r ret value) =
    .ok (decide (0 < nat value >>> k)) := by
  obtain ⟨w, hw, hn⟩ := shifted_eval σ r ret value k hk
  have he : (positive k hk).evalT (frame σ r ret value) =
      ((shifted k hk).evalT (frame σ r ret value)).bind fun x => .ok (decide ((0 : Int) < x.1)) := rfl
  have := (uint_nat w).1
  rw [he, hw, ← hn]
  exact congrArg Except.ok (decide_eq_decide.2 (by omega))

/-- `result += k;` where the sum does not wrap. -/
theorem bump_run (h : nat r + k < 2 ^ 256) :
    ∃ r', Stmt.runSt (frame σ r ret value) (bump k hk) = .ok (frame σ r' ret value) ∧
      nat r' = nat r + k := by
  have hr := (uint_nat r).1
  obtain ⟨w, hw, hw'⟩ := Decide.uint_ofInt?_some (n := ((nat r + k : Nat) : Int)) (by omega) (by omega)
  refine ⟨w, ?_, by rw [nat, hw', Int.toNat_natCast]⟩
  have key : (r.1 + (k : Int)) % Semantics.uintBound = ((nat r + k : Nat) : Int) := by
    rw [hr, Semantics.uintBound]; omega
  rw [Stmt.runSt_assignLocal]
  show (TRes.ofOpt (PrimTy.uint.ofInt? ((r.1 + (k : Int)) % Semantics.uintBound))).map _ = _
  rw [key, hw]; rfl

/-- **One line, at any width**: where the sum does not wrap, it shifts
`value` and adds `k` to `result` if `value >> k` is positive, and changes
nothing otherwise. -/
theorem line_run (h : nat r + k < 2 ^ 256) :
    ∃ r' value', Stmt.runSt (frame σ r ret value) (line k hk) = .ok (frame σ r' ret value') ∧
      (nat value', nat r') = if 0 < nat value >>> k then (nat value >>> k, nat r + k)
        else (nat value, nat r) := by
  obtain ⟨w, hw, hn⟩ := shifted_eval σ r ret value k hk
  obtain ⟨r', hr, hr'⟩ := bump_run σ r ret w k hk h
  rw [Stmt.runSt_ite, positive_eval σ r ret value k hk]
  by_cases hp : 0 < nat value >>> k
  · refine ⟨r', w, ?_, by rw [if_pos hp, hn, hr']⟩
    have hs : Stmt.runSt (frame σ r ret value) (shift k hk) = .ok (frame σ r ret w) := by
      rw [Stmt.runSt_assignLocal, hw]; rfl
    show (if boolT (decide _) then _ else _) = _
    rw [decide_eq_true hp, if_pos rfl, runSt_cons_ok hs, runSt_cons_ok hr]; rfl
  · refine ⟨r, value, ?_, by rw [if_neg hp]⟩
    show (if boolT (decide _) then _ else _) = _
    rw [decide_eq_false hp]; rfl

/-- The eighth line, which leaves `value` alone. -/
theorem lastLine_run (h : nat r + k < 2 ^ 256) :
    ∃ r', Stmt.runSt (frame σ r ret value) (lastLine k hk) = .ok (frame σ r' ret value) ∧
      nat r' = if 0 < nat value >>> k then nat r + k else nat r := by
  obtain ⟨r', hr, hr'⟩ := bump_run σ r ret value k hk h
  rw [Stmt.runSt_ite, positive_eval σ r ret value k hk]
  by_cases hp : 0 < nat value >>> k
  · refine ⟨r', ?_, by rw [if_pos hp, hr']⟩
    show (if boolT (decide _) then _ else _) = _
    rw [decide_eq_true hp, if_pos rfl, runSt_cons_ok hr]; rfl
  · refine ⟨r, ?_, by rw [if_neg hp]⟩
    show (if boolT (decide _) then _ else _) = _
    rw [decide_eq_false hp]; rfl

/-! ## The eight lines -/

/-- What holds between two lines, `V` the argument and `2 ^ k` a bound on what
is left of it: `result` is the logarithm but for that of `value`, and has room
for all the widths to come. -/
structure Inv (V k r value : Nat) : Prop where
  log : V.log2 = r + value.log2
  zero : value = 0 ↔ V = 0
  below : value < 2 ^ k
  room : r + k ≤ 256

/-- A line of width `k` halves the exponent of the bound. -/
theorem line_inv {V : Nat} (hi : Inv V (k + k) (nat r) (nat value)) :
    ∃ r' value', Stmt.runSt (frame σ r ret value) (line k hk) = .ok (frame σ r' ret value') ∧
      Inv V k (nat r') (nat value') := by
  have ⟨hlog, hzero, hbelow, hroom⟩ := hi
  obtain ⟨r', value', hrun, he⟩ := line_run σ r ret value k hk (by omega)
  refine ⟨r', value', hrun, ?_⟩
  have ⟨h1, h2⟩ := log2_step (nat value) k
  split at he <;> rename_i hp <;> obtain ⟨hv, hr⟩ := Prod.mk.inj he <;> rw [hv, hr]
  · refine ⟨by have := h1 hp; omega, ⟨by omega, fun h => ?_⟩, ?_, by omega⟩
    · rw [hzero.2 h, Nat.zero_shiftRight] at hp; omega
    · rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_lt_of_lt_mul (by rwa [← Nat.pow_add])
  · exact ⟨hlog, hzero, h2 hp, by omega⟩

/-- The eighth line, of width 1, completes the logarithm. -/
theorem lastLine_inv {V : Nat} (hi : Inv V 2 (nat r) (nat value)) :
    ∃ r', Stmt.runSt (frame σ r ret value) (lastLine 1 rfl) = .ok (frame σ r' ret value) ∧
      nat r' = V.log2 ∧ nat r' < 256 := by
  have ⟨hlog, _, hbelow, hroom⟩ := hi
  obtain ⟨r', hrun, he⟩ := lastLine_run σ r ret value 1 rfl (by omega)
  refine ⟨r', hrun, ?_⟩
  have small : ∀ n : Nat, n < 2 → n.log2 = 0 := fun n h => by
    rw [Nat.log2_def, if_neg (by omega)]
  have ⟨h1, h2⟩ := log2_step (nat value) 1
  split at he <;> rename_i hp
  · have := small (nat value >>> 1) (by rw [Nat.shiftRight_eq_div_pow]; omega)
    have := h1 hp
    omega
  · have := small (nat value) (h2 hp)
    omega

end Run

/-- The body of `log2`, in any contract: it names no state variable. -/
def body : Prog C [U, U] [U, U, U] :=
  .cons (.declLocal .uint (.fresh "se" 3) (some (.simple (.lit 0 rfl))))
  (.cons (line 128 rfl) (.cons (line 64 rfl) (.cons (line 32 rfl) (.cons (line 16 rfl)
  (.cons (line 8 rfl) (.cons (line 4 rfl) (.cons (line 2 rfl) (.cons (lastLine 1 rfl)
  (.cons (.assignLocal (.there .here) (.simple (.local .here))) .nil)))))))))

def log2Call : Fml Log2 [] := dl!{ [ uint result = log2(value); ] true }

/-- `body` is what the port's `log2` elaborates to. -/
theorem body_eq : (call_part% 2 log2Call : Prog Log2 [U, U] [U, U, U]) = body := rfl

/-- **The run of `log2`** from any state, `value` the parameter: it returns
the logarithm of `value`, below `256`, and changes nothing but its locals; the
shifted `value` is zero exactly where the argument is. -/
theorem log2_run (σ : State C [U]) :
    ∃ (r value' : PrimTy.uint.Denote) (e : σ.H <+: σ.H),
      Prog.run (σ.push (t := U) (PrimTy.dflt .uint)) body = .ok ⟨frame σ r r value', e⟩ ∧
        nat r = (nat σ.env.1).log2 ∧ nat r < 256 ∧ (nat value' = 0 ↔ nat σ.env.1 = 0) := by
  have h0 : Stmt.runSt (σ.push (t := U) (PrimTy.dflt .uint))
      (.declLocal .uint (.fresh "se" 3) (some (.simple (.lit 0 rfl)))) =
      .ok (frame σ (PrimTy.dflt .uint) (PrimTy.dflt .uint) σ.env.1) := rfl
  have i0 : Inv (nat σ.env.1) (128 + 128) (nat (PrimTy.dflt .uint)) (nat σ.env.1) :=
    ⟨(Nat.zero_add _).symm, Iff.rfl, (uint_nat _).2, Nat.le_refl 256⟩
  obtain ⟨r1, v1, h1, i1⟩ := line_inv σ _ (PrimTy.dflt .uint) _ 128 rfl i0
  obtain ⟨r2, v2, h2, i2⟩ := line_inv σ _ (PrimTy.dflt .uint) _ 64 rfl i1
  obtain ⟨r3, v3, h3, i3⟩ := line_inv σ _ (PrimTy.dflt .uint) _ 32 rfl i2
  obtain ⟨r4, v4, h4, i4⟩ := line_inv σ _ (PrimTy.dflt .uint) _ 16 rfl i3
  obtain ⟨r5, v5, h5, i5⟩ := line_inv σ _ (PrimTy.dflt .uint) _ 8 rfl i4
  obtain ⟨r6, v6, h6, i6⟩ := line_inv σ _ (PrimTy.dflt .uint) _ 4 rfl i5
  obtain ⟨r7, v7, h7, i7⟩ := line_inv σ _ (PrimTy.dflt .uint) _ 2 rfl i6
  obtain ⟨r8, h8, hlog, hlt⟩ := lastLine_inv σ _ (PrimTy.dflt .uint) _ i7
  have h9 : Stmt.runSt (frame σ r8 (PrimTy.dflt .uint) v7)
      (.assignLocal (.there .here) (.simple (.local .here))) = .ok (frame σ r8 r8 v7) := rfl
  have hrun : Prog.runSt (σ.push (t := U) (PrimTy.dflt .uint)) body = .ok (frame σ r8 r8 v7) := by
    rw [body, runSt_cons_ok h0, runSt_cons_ok h1, runSt_cons_ok h2, runSt_cons_ok h3,
      runSt_cons_ok h4, runSt_cons_ok h5, runSt_cons_ok h6, runSt_cons_ok h7, runSt_cons_ok h8,
      runSt_cons_ok h9, Prog.runSt_nil]
  unfold Prog.runSt at hrun
  generalize Prog.run (σ.push (t := U) (PrimTy.dflt .uint)) body = o at hrun ⊢
  match o, hrun with
  | .ok ⟨_, e⟩, rfl => exact ⟨r8, v7, e, rfl, hlog, hlt, i7.zero⟩

/-- **`log2` meets the port's natural specification**: from every state it
returns, its result satisfies `NaturalSpec` and is below `256`, and the state
is the one it was entered with but for its locals. -/
theorem log2_natural (σ : State C [U]) :
    ∃ (o : Out C σ.H [U, U, U]) (r : PrimTy.uint.Denote),
      Prog.run (σ.push (t := U) (PrimTy.dflt .uint)) body = .ok o ∧
        TEnv.get (.there .here) o.st.env = r ∧
        NaturalSpec (nat σ.env.1) (nat r) ∧ nat r < 256 ∧ o.st.glob = σ.glob := by
  obtain ⟨r, v, e, hrun, hlog, hlt, _⟩ := log2_run σ
  exact ⟨_, r, hrun, rfl, hlog ▸ naturalSpec_log2 _, hlt, rfl⟩

/-- **Control**: the result does not determine the value, `log2(2)` and
`log2(3)` return the same. -/
theorem result_not_injective : ∃ a b : PrimTy.uint.Denote, a ≠ b ∧ ∀ σ : State C [],
    ∃ (r va vb : PrimTy.uint.Denote) (ea eb : σ.H <+: σ.H),
      Prog.run ((σ.push (t := U) a).push (t := U) (PrimTy.dflt .uint)) body =
          .ok ⟨frame σ r r va, ea⟩ ∧
        Prog.run ((σ.push (t := U) b).push (t := U) (PrimTy.dflt .uint)) body =
          .ok ⟨frame σ r r vb, eb⟩ := by
  refine ⟨PrimTy.ofLit .uint 2 rfl, PrimTy.ofLit .uint 3 rfl, by decide, fun σ => ?_⟩
  obtain ⟨r, va, ea, ha, hr, _⟩ := log2_run (σ.push (t := U) (PrimTy.ofLit .uint 2 rfl))
  obtain ⟨r', vb, eb, hb, hr', _⟩ := log2_run (σ.push (t := U) (PrimTy.ofLit .uint 3 rfl))
  have h : nat r = nat r' := hr.trans ((show Nat.log2 2 = Nat.log2 3 by decide +kernel).trans hr'.symm)
  have : r = r' := Subtype.ext (by rw [(uint_nat r).1, (uint_nat r').1, h])
  subst this
  exact ⟨r, va, vb, ea, eb, ha, hb⟩

/-! ## The specification -/

/-- The port's two clauses, read in the callee's last frame: `value == 0 -> \result == 0` and `\result < 256`. -/
def ens : Fml Log2 ([U] ++ (Olds ++ [U])) :=
  cdlIn![uint value, old, oldNet, uint result]{ (value = 0 → result = 0) ∧ result < 256 }

/-- What the two clauses say of a value `a` and a result `b`, as `holds` reads them. -/
theorem clauses {a b : PrimTy.uint.Denote} (h0 : nat a = 0 → nat b = 0) (h1 : nat b < 256) :
    (some a = some (PrimTy.dflt .uint) → some b = some (PrimTy.dflt .uint)) ∧
      some (decide (b.1 < 256)) = some true := by
  refine ⟨fun h => ?_, congrArg some (decide_eq_true (by have := (uint_nat b).1; omega))⟩
  have h := h0 (congrArg nat (Option.some.inj h))
  exact congrArg some (Subtype.ext (by rw [(uint_nat b).1, h]; rfl))

/-- **The total specification**, `requires true`: `log2` always returns, with
the port's two clauses and any `frame` that holds where the storage and the
ledger are the entry's (`old`, `oldNet`): no formula equates two storages, so
the whole storage enters through `hf`.  In `ens`, `value` is the parameter as
the body leaves it, zero exactly where the argument is; `log2_natural` speaks
of the argument. -/
theorem log2_total (frame : Fml Log2 ([U] ++ (Olds ++ [U])))
    (hf : ∀ τ : State Log2 ([U] ++ (Olds ++ [U])),
      TEnv.get (.there (.there .here)) τ.env = τ.storage →
      TEnv.get (.there .here) τ.env = τ.net → holds τ frame) :
    TotalSpec (call_part% 1 log2Call) (call_part% 2 log2Call) .tt ens frame := by
  refine ⟨fun σ _ => ?_, fun σ h => absurd trivial h⟩
  obtain ⟨r, v, e, hrun, hlog, hlt, hz⟩ := log2_run σ
  have hrun' : Prog.run ((call_part% 1 log2Call).enterT σ).st (call_part% 2 log2Call) = _ := hrun
  rw [hrun']
  refine ⟨⟨clauses (fun h => ?_) hlt, hf _ rfl rfl⟩, nofun⟩
  exact hlog.trans ((congrArg Nat.log2 (hz.1 h)).trans Nat.log2_zero)

/-- `log2_total` with a concrete frame, the ledger kept.  The storage needs no
clause of its own: `Log2` declares no state variable (`assignable_nothing`). -/
theorem log2_total_net : TotalSpec (call_part% 1 log2Call) (call_part% 2 log2Call) .tt ens
    cdlIn![uint value, old, oldNet, uint result]{ ∀ uint a; net(a) = net(oldNet, a) } :=
  log2_total _ fun τ _ h a => by
    show some (BinOp.eqB.cmpZ ((Semantics.lookupBy a τ.net).getD 0)
      ((Semantics.lookupBy a (TEnv.get (.there .here) τ.env)).getD 0)) = some true
    rw [h]
    simp only [BinOp.cmpZ, decide_true]

/-- The frame `assignable \nothing;` compiles to at `Log2` has no clause. -/
theorem assignable_nothing (ctx : SpecCtx Log2) : assignableFml Log2 ctx [] = .ok [] := rfl

/-- `log2` shifts its parameter, so the side condition of the use rules
`useTotalC` and `useTotalBoxC` fails: `ens` reads `value` where the body ends,
and `log2_total` does not give `log2Target` through them. -/
theorem log2_writes_param : writesRets 1 (body (C := Log2)) = false := rfl

/-- The call of `log2Target`, its result in a fresh local. -/
def targetCall : Stmt Log2 [U, U] [U, U, U] :=
  .call (ps := [U]) (rs := [U]) "log2" (.snoc .nil .uint (.fresh "se" 1)
    (.simple (.local (.there .here)))) (.rets (.snoc .nil .uint (.fresh "se" 2))) body

/-- **The port's obligation holds**, `log2Target`, by the run of `log2`. -/
theorem log2Target_valid : ⊨ᶠ log2Target := by
  intro σ v _
  let τ : State Log2 [U, U] := (σ.push (t := U) v).push (t := U) (PrimTy.dflt .uint)
  obtain ⟨r, v', e, hrun, hlog, hlt, _⟩ := log2_run (τ.withEnv (Δ := [U]) (v, ()))
  have hc : Stmt.runSt τ targetCall = .ok (τ.push (t := U) r) := by
    show (Except.bind (Prog.run (State.push (t := U) (τ.withEnv (Δ := [U]) (v, ()))
      (PrimTy.dflt .uint)) body) _).map _ = _
    rw [hrun]; rfl
  have hP : Prog.runSt (σ.push (t := U) v) (.cons (.declLocal .uint (.user "result") none)
      (.cons targetCall (.cons (.assignLocal (.there .here) (.simple (.local .here))) .nil))) =
      .ok ((τ.setLocal .here r).push (t := U) r) := by
    rw [runSt_cons_ok (τ := τ) rfl, runSt_cons_ok hc]; rfl
  refine (holds_modal_iff _ _ _ _).2 ?_
  show Modality.box.afterRunTR _ (Except.bind (Prog.runSt (σ.push (t := U) v) (.cons _
    (.cons targetCall _))) _)
  rw [hP]
  exact ⟨clauses (fun h => hlog.trans ((congrArg Nat.log2 h).trans Nat.log2_zero)) hlt, nofun⟩

/-- info: 'Solidity.Examples.TotalSpecs.Log2.log2_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms log2_step

/-- info: 'Solidity.Examples.TotalSpecs.Log2.line_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms line_run

/-- info: 'Solidity.Examples.TotalSpecs.Log2.log2_natural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms log2_natural

/-- info: 'Solidity.Examples.TotalSpecs.Log2.log2_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms log2_total

/-- info: 'Solidity.Examples.TotalSpecs.Log2.log2_total_net' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms log2_total_net

/-- info: 'Solidity.Examples.TotalSpecs.Log2.log2Target_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms log2Target_valid

/-- info: 'Solidity.Examples.TotalSpecs.Log2.result_not_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms result_not_injective

end Solidity.Examples.TotalSpecs.Log2
