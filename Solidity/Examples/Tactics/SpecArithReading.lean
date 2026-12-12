import Solidity.Examples.Benchmark.SolkeyOz.OZMath
import Solidity.Tools.Counterexample

/-!
# How a specification's arithmetic is read: SolKey's unbounded `int`, Lean's checked word

SolKey's `SpecCompiler` (pin `8f0bb7a5`,
`keyext.solidity.core/.../speclang/natspec/SpecCompiler.java`) compiles a
clause's `+`, `-`, `*` to KeY's `+`, `-`, `*` (`Key.arithmetic`) and `/`, `%`
to `div`, `mod` (`visitMul`, `visitAdd`), all functions on KeY's sort `int`
(`proof/rules/intHeader.key`: "arithmetic operators on mathematical
integers"; `intDiv.key`'s `div_axiom` is Euclidean division of unbounded
integers). A parameter is a KeY `int` too: the fact the obligation gives it
(`SolidityProblemSynthesizer.parameterFacts`, by `SpecCompiler.range`) is
`>= 0` for a `uint`, with no upper bound. So SolKey reads a specification
over the integers: `a + b` never overflows. (Its program arithmetic is
unbounded too: `solidityProgramRules.key` binds `v = se1 + se2` to
`se1 + se2`, and the benchmark notes "Checked arithmetic is not modelled".)

Lean's reading (`Calculus/SurfaceSpec.lean`, `docs/function-specs.md`) is
Solidity's checked arithmetic at the operands' type (but next to a ledger
entry `net(a)`, a KeY `int`), as `Calculus/SurfaceSpec.lean` already notes:
an overflowing term halts; a relation (`<`, `<=`, `>`, `>=`) or an `==` with
one halting side is false, an `==` of two halting sides holds, and `!=` is
its negation. Where no clause's intermediate leaves its type's range, the
readings agree on `+`, `-`, `*`, and on `/`, `%` of nonnegative operands with
a nonzero divisor. They also differ on signed `/`, `%` (Lean truncates toward
zero, `Int.tdiv`/`Int.tmod` in `Semantics/Ops.lean`; KeY's `div`/`mod` are
Euclidean: `-7 / 2` is `-3` against `-4`, `signedDiv_differs`) and on a zero
divisor (Lean halts; KeY's `div(a, 0)` is unspecified). Where an
intermediate leaves the range they can differ (the witnesses) or still agree
(the control).

The witnesses are the open OpenZeppelin functions of SolKey's own
`keyext.solidity.examples/contracts/real-world/OZMath.sol` (pin `8f0bb7a5`),
as the benchmark states them
(`Examples/Benchmark/SolkeyOz/OZMath.lean`):

- `ceilDiv` (`ensures a > 0 -> r * b >= a && (r - 1) * b < a`): at
  `a = 2²⁵⁶ - 1`, `b = 2` the body returns `r = 2²⁵⁵`, and `r * b = 2²⁵⁶`
  overflows a checked `uint256`, so `r * b >= a` is false (`(r - 1) * b =
  2²⁵⁶ - 2 < a` holds).
- `average` (`ensures r == (a + b) / 2`): at `a = b = 2²⁵⁶ - 1`, `a + b`
  overflows, while the body, `(a & b) + (a ^ b) / 2`, never does.

Each obligation is refuted below by the interpreter at those values, checked
by the kernel (`decide +kernel`), and each clause is shown true of the same
values over `Int`, SolKey's reading.  The certificate evaluator
`Fml.eval3C` answers `unknown` on an equation with a halting side, so the
refutation uses `evalArith`, the same evaluator deciding such an equation
where both sides are local, literal and binary-operator terms
(`arith_denote`); its place is `Tools/Counterexample.lean`, outside this
step's scope. The control, `tryAdd`
(`ensures success -> r == a + b`), is proved under Lean's reading
(`OZMath.spec_tryAdd`): the checked body reports `success` only when `a + b`
fits, so the clause reads the sum only where it does not overflow. Under
SolKey's reading the body is unbounded too: `c = a + b` is never `< a`, so
`success` always holds with `r = a + b` exactly, and the clause holds for
every argument (`tryAdd_unbounded_holds`).

These pins change no definition: they record the deviation
(`docs/solc-alignment.md`, `docs/lean-key-rule-map.md`), whose repair (a
specification read over KeY `int`) is a semantic change left to the user.
-/

namespace Solidity.Examples.Tactics.SpecArithReading

open Solidity.Tools
open Solidity.Examples.Benchmark.SolkeyOz.OZMath (OZMath)

local instance : InContract := ⟨OZMath⟩
open scoped Scoped

/-! ## Refuting an equation with a halting side

`Fml.eval3C` leaves an equation unknown when one side halts.  Over the
fragment a clause's arithmetic compiles to (locals, literals, Solidity's
binary operators) the Theory's value is the evaluation's, a halting side's
`none` included, so such an equation is decided. -/

variable {C : Contract}

/-- `o` is a literal. -/
def litOp {s : Srt} : Op0 C s → Bool
  | .lit _ => true
  | _ => false

/-- `o` is one of Solidity's binary operators. -/
def binopOp {a b s : Srt} : Op2 C a b s → Bool
  | .binop _ _ => true
  | _ => false

/-- A term of locals, literals and Solidity's binary operators. -/
def arithTm {Γ : Ctx} : {s : Srt} → Tm C Γ s → Bool
  | _, .pvV _ => true
  | _, .app0 o => litOp o
  | _, .app2 o a b => binopOp o && arithTm a && arithTm b
  | _, _ => false

/-- At a value sort, a Theory value and an evaluation agree. -/
def Agree (H : HTy) : (s : Srt) → s.TDen C → Option (s.Den C H) → Prop
  | .val _, d, x => d = x
  | _, _, _ => True

/-- `arithTm` terms: the Theory's value is the evaluation's. -/
theorem arith_agree {Γ : Ctx} (σ : State C Γ) : {s : Srt} → (t : Tm C Γ s) →
    arithTm t = true → Agree σ.H s (t.denote σ) (t.eval σ)
  | _, .pvV _, _ => rfl
  | _, .app0 o, h => by
    cases o <;> simp only [arithTm, litOp, Bool.false_eq_true] at h
    rfl
  | _, .app2 o a b, h => by
    have ea := arith_agree σ a
    have eb := arith_agree σ b
    cases o <;> simp only [arithTm, binopOp, Bool.false_eq_true, Bool.and_eq_true,
      false_and] at h
    have ea : a.denote σ = a.eval σ := ea h.1.2
    have eb : b.denote σ = b.eval σ := eb h.2
    show (a.denote σ).bind _ = (a.eval σ).bind _
    rw [ea, eb]
    rfl
  | _, .pvP _, h | _, .pvS _, h | _, .pvI _, h | _, .netOf _ _, h | _, .pvZ _, h
  | _, .app1 _ _, h | _, .app3 _ _ _ _, h => by simp only [arithTm, Bool.false_eq_true] at h

/-- A term of locals, literals and Solidity's binary operators denotes what it
evaluates to, a halting one included: `binopT` is both readings. -/
theorem arith_denote {Γ : Ctx} (σ : State C Γ) {p : PrimTy} (t : Tm C Γ (.val p))
    (h : arithTm t = true) : t.denote σ = t.eval σ :=
  arith_agree σ t h

/-- `Fml.eval3C` (`Tools/Counterexample.lean`), but an equation of two
`arithTm` sides is decided by evaluation, a halting side included: there the
Theory's value is the evaluation's (`arith_denote`), so `none = some v` is
false.  `Fml.eval3C` answers `unknown` when a side halts, since a storage read
is total in the Theory. -/
def evalArith (dom : TDom) : {Γ : Ctx} → State C Γ → Fml C Γ → Tri
  | _, _, .tt => .tt
  | _, σ, .eq a b =>
    if arithTm a && arithTm b then (if a.eval σ = b.eval σ then .tt else .ff) else
    (a.eval σ).elim .unknown fun x => (b.eval σ).elim .unknown fun y => if x = y then .tt else .ff
  | _, σ, .wellFormed t => ((Tm.app1 .wt t).eval σ).elim .ff fun _ => .tt
  | _, σ, .not φ => (evalArith dom σ φ).not
  | _, σ, .and φ ψ => (evalArith dom σ φ).and (evalArith dom σ ψ)
  | _, σ, .imp φ ψ => (evalArith dom σ φ).imp (evalArith dom σ ψ)
  | _, σ, .upd m U φ =>
    (U.applyV σ).elim (if m = .box || U.exh σ then .tt else .ff) fun τ =>
      (σ.lift? τ).elim .unknown fun σ' => if evalArith dom σ' φ = .ff then .ff else .unknown
  | _, σ, .modal m P κ φ => Tri.afterT m (fun τ => evalArith dom τ φ) (Prog.runFramesF loopFuel σ P κ)
  | _, σ, .havoc φ =>
    if evalArith dom σ φ = .ff || evalArith dom (σ.havoc σ.storage []) φ = .ff then .ff else .unknown
  | _, σ, .all _ p φ =>
    if (dom p).any fun v => evalArith dom (σ.push (t := .val p) v) φ = .ff then .ff else .unknown
  | _, σ, .bind _ _ t φ =>
    if (dom.bind σ t).any fun v => evalArith dom (σ.push v) φ = .ff then .ff else .unknown
  | _, σ, .anon xs φ =>
    if evalArith dom (σ.anon xs fun x => TEnv.get x.2 σ.env) φ = .ff then .ff else .unknown
  | _, _, .allocAll .. | _, _, .grow .. => .unknown

/-- `evalArith` is sound, as `Fml.eval3C_sound`, whose proof this follows. -/
theorem evalArith_sound (dom : TDom) : {Γ : Ctx} → (φ : Fml C Γ) → ∀ σ : State C Γ,
    (evalArith dom σ φ = .tt → holds σ φ) ∧ (evalArith dom σ φ = .ff → ¬ holds σ φ)
  | _, .tt, _ => ⟨fun _ => trivial, nofun⟩
  | _, .eq a b, σ => by
    simp only [evalArith, holds]
    split
    · rename_i hab
      simp only [Bool.and_eq_true] at hab
      rw [arith_denote σ a hab.1, arith_denote σ b hab.2]
      split <;> simp_all
    cases ha : a.eval σ with
    | none => simp only [Option.elim, reduceCtorEq, false_implies, and_self]
    | some x =>
    cases hb : b.eval σ with
    | none => simp only [Option.elim, reduceCtorEq, false_implies, and_self]
    | some y =>
      simp only [Option.elim]
      have hda : a.denote σ = some x := Tm.denote_eval σ a x ha
      have hdb : b.denote σ = some y := Tm.denote_eval σ b y hb
      rw [hda, hdb, Option.some.injEq]
      by_cases hxy : x = y
      · subst hxy
        simp only [if_true, reduceCtorEq, false_implies, and_true]
        exact fun _ => trivial
      · simp only [hxy, if_false, reduceCtorEq, false_implies, true_and]
        exact fun _ h => h
  | _, .wellFormed t, σ => by
    simp only [evalArith]
    rw [holds_wellFormed_eval]
    cases h : (Tm.app1 .wt t).eval σ <;> simp
  | _, .not φ, σ => by
    have ih := evalArith_sound dom φ σ
    simp only [evalArith, holds]
    cases h : evalArith dom σ φ <;> simp_all only [Tri.not, reduceCtorEq, false_implies, forall_const,
      true_and, and_true, and_self, implies_true, not_true_eq_false, not_false_eq_true,
      Classical.not_not]
  | _, .and φ ψ, σ => by
    have ih₁ := evalArith_sound dom φ σ
    have ih₂ := evalArith_sound dom ψ σ
    simp only [evalArith, holds]
    cases h₁ : evalArith dom σ φ <;> cases h₂ : evalArith dom σ ψ <;>
      simp_all only [Tri.and, reduceCtorEq, false_implies, forall_const, true_and, and_true,
        and_false, false_and, and_self, implies_true, not_true_eq_false, not_false_eq_true, not_and]
  | _, .imp φ ψ, σ => by
    have ih₁ := evalArith_sound dom φ σ
    have ih₂ := evalArith_sound dom ψ σ
    simp only [evalArith, holds]
    cases h₁ : evalArith dom σ φ <;> cases h₂ : evalArith dom σ ψ <;>
      simp_all only [Tri.imp, reduceCtorEq, false_implies, forall_const, true_and, and_true,
        and_self, implies_true, not_true_eq_false, not_false_eq_true, not_imp]
  | _, .upd m U φ, σ => by
    simp only [evalArith]
    show (_ → U.afterT m σ (holds · φ)) ∧ (_ → ¬ U.afterT m σ (holds · φ))
    rw [Upd.afterT_applyV]
    cases hU : U.applyV σ with
    | none =>
      cases m <;> cases U.exh σ <;> simp [Modality.onHalt]
    | some τ =>
      simp only [Option.elim]
      cases hl : σ.lift? τ with
      | none => exact ⟨fun h => Tri.noConfusion h, fun h => Tri.noConfusion h⟩
      | some σ' =>
        simp only
        split
        · rename_i hff
          obtain ⟨hg, hl'⟩ := State.lift?_spec hl
          exact ⟨fun h => Tri.noConfusion h,
            fun _ hall => (evalArith_sound dom φ σ').2 hff (hall σ' hg hl')⟩
        · exact ⟨fun h => Tri.noConfusion h, fun h => Tri.noConfusion h⟩
  | _, .modal m P κ φ, σ => by
    simp only [evalArith, holds]
    have happ := Prog.runFramesF_approx loopFuel σ P κ
    cases hr : Prog.runFramesF loopFuel σ P κ with
    | ok τ =>
      rw [hr] at happ
      rw [← happ.eq nofun]
      have ih := evalArith_sound dom φ τ
      simp only [Tri.afterT, Modality.afterRunTR]
      exact ⟨fun h => ⟨ih.1 h, nofun⟩, fun h hh => ih.2 h hh.1⟩
    | error e =>
      rw [hr] at happ
      cases e with
      | diverge => exact ⟨nofun, nofun⟩
      | panic =>
        rw [← happ.eq nofun]
        simp only [Tri.afterT, Modality.afterRunTR, reduceCtorEq, ne_eq,
          not_true_eq_false, and_false, not_false_eq_true, imp_self, and_self]
      | exhausted =>
        rw [← happ.eq nofun]
        cases m <;> simp only [Tri.afterT, Modality.afterRunTR, Modality.onTHalt, ne_eq,
          Except.error.injEq, reduceCtorEq, not_false_eq_true, and_self, implies_true,
          false_implies]
      | revert =>
        rw [← happ.eq nofun]
        cases m <;> simp only [Tri.afterT, Modality.afterRunTR, Modality.onTHalt, ne_eq,
          Except.error.injEq, reduceCtorEq, not_false_eq_true, and_self, implies_true,
          and_true, not_true_eq_false, imp_self]
      | revertWith _ =>
        rw [← happ.eq nofun]
        cases m <;> simp only [Tri.afterT, Modality.afterRunTR, Modality.onTHalt, ne_eq,
          Except.error.injEq, reduceCtorEq, not_false_eq_true, and_self, implies_true,
          and_true, not_true_eq_false, imp_self]
  | _, .havoc φ, σ => by
    simp only [evalArith, holds]
    split
    · rename_i h
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h
      refine ⟨nofun, fun _ hall => ?_⟩
      rcases h with h | h
      · exact (evalArith_sound dom φ σ).2 h
          (by simpa only [State.havoc_self] using hall σ.storage σ.net σ.selfBalance)
      · exact (evalArith_sound dom φ _).2 h (hall _ _ σ.selfBalance)
    · exact ⟨nofun, nofun⟩
  | _, .all _ p φ, σ => by
    simp only [evalArith, holds]
    split
    · rename_i h
      obtain ⟨v, _, hff⟩ := List.any_eq_true.mp h
      exact ⟨nofun, fun _ hall => (evalArith_sound dom φ _).2 (of_decide_eq_true hff) (hall v)⟩
    · exact ⟨nofun, nofun⟩
  | _, .bind m _ t φ, σ => by
    simp only [evalArith, holds]
    split
    · rename_i h
      obtain ⟨v, _, hff⟩ := List.any_eq_true.mp h
      exact ⟨nofun, fun _ hall => (evalArith_sound dom φ _).2 (of_decide_eq_true hff) (hall v)⟩
    · exact ⟨nofun, nofun⟩
  | _, .anon xs φ, σ => by
    simp only [evalArith, holds]
    split
    · rename_i h
      exact ⟨nofun, fun _ hall => (evalArith_sound dom φ _).2 h (hall _)⟩
    · exact ⟨nofun, nofun⟩
  | _, .allocAll .., _ => ⟨nofun, nofun⟩
  | _, .grow _, _ => ⟨fun h => by simp only [evalArith, reduceCtorEq] at h,
      fun h => by simp only [evalArith, reduceCtorEq] at h⟩

/-- A refutation by `evalArith`, the obligation's parameters bound to `vals`. -/
theorem not_valid_of_evalArith (dom : TDom) (vals : List (Var × Semantics.CallValue))
    (σ : State C []) {φ : Fml C []}
    (h : evalArith dom (Fml.peel vals σ φ).2.1 (Fml.peel vals σ φ).2.2 = .ff) : ¬ Fml.Valid φ :=
  Fml.not_valid_of_peel vals σ ((evalArith_sound dom _ _).2 h)

/-- `2²⁵⁶`, the first value a `uint256` does not hold. -/
abbrev W : Int := 2 ^ 256

/-- The arguments `a`, `b` as `uint256` call values. -/
def args (a b : Int) : List (Var × Semantics.CallValue) :=
  [(.user "a", .uint (PrimTy.ofIntD .uint a)), (.user "b", .uint (PrimTy.ofIntD .uint b))]

/-- The start state: `OZMath` has no state variables. -/
def start : State OZMath [] := Cand.tstate OZMath { st := .nil, args := [] }

/-! ## `ceilDiv`: false under Lean's checked reading, true under SolKey's -/

/-- `requires a >= 0 && b > 0; ensures a == 0 -> r == 0;
ensures a > 0 -> r * b >= a && (r - 1) * b < a;
function ceilDiv(uint256 a, uint256 b) … { … return a == 0 ? 0 : (a - 1) / b + 1; }`
is refuted at `a = 2²⁵⁶ - 1`, `b = 2`: `r * b = 2²⁵⁶` overflows. -/
theorem ceilDiv_checked_refuted :
    ¬ Fml.Valid Benchmark.SolkeyOz.OZMath.ceilDiv_obligation :=
  not_valid_of_evalArith (poolDom [W - 1, 2]) (args (W - 1) 2) start (by decide +kernel)

/-- The same values under SolKey's reading (KeY `int`, Euclidean `div`):
`r = (a - 1) / b + 1`, and the clause holds. -/
theorem ceilDiv_unbounded_holds :
    let a : Int := W - 1; let b : Int := 2; let r := (a - 1) / b + 1
    r * b ≥ a ∧ (r - 1) * b < a ∧ r * b ≥ W := by decide +kernel

/-! ## `average`: false under Lean's checked reading, true under SolKey's -/

/-- `requires a >= 0 && b >= 0; ensures r == (a + b) / 2;
function average(uint256 a, uint256 b) … { return (a & b) + (a ^ b) / 2; }`
is refuted at `a = b = 2²⁵⁶ - 1`: `a + b` overflows. -/
theorem average_checked_refuted :
    ¬ Fml.Valid Benchmark.SolkeyOz.OZMath.average_obligation :=
  not_valid_of_evalArith (poolDom [W - 1]) (args (W - 1) (W - 1)) start (by decide +kernel)

/-- The same values under SolKey's reading: the body's result equals the
unbounded `(a + b) / 2`, whose `a + b` leaves `uint256`. -/
theorem average_unbounded_holds :
    let a : Nat := 2 ^ 256 - 1; let b : Nat := 2 ^ 256 - 1
    (a &&& b) + (a ^^^ b) / 2 = (a + b) / 2 ∧ a + b ≥ 2 ^ 256 := by decide +kernel

/-- Signed division needs no overflow to differ: Lean's `/`, `%` truncate
(`Int.tdiv`, `Int.tmod`), KeY's `div`, `mod` are Euclidean (`Int.ediv`,
`Int.emod`, as `intDiv.key`'s `div_axiom`). -/
theorem signedDiv_differs :
    Int.tdiv (-7) 2 = -3 ∧ Int.ediv (-7) 2 = -4 ∧ Int.tmod (-7) 2 = -1 ∧ Int.emod (-7) 2 = 1 := by
  decide

/-! ## Control: `tryAdd`, the same under both readings -/

/-- `requires a >= 0 && b >= 0; ensures success -> r == a + b;
ensures !success -> r == 0; function tryAdd(uint256 a, uint256 b) …`: proved
under Lean's checked reading, where `success` is `a + b < 2²⁵⁶` and the
clause reads `a + b` only where it does not overflow. SolKey's reading agrees
for another reason: its body is unbounded, so `success` always holds and
`r = a + b` (`tryAdd_unbounded_holds`). An overflow does not by itself make
the readings differ. -/
theorem tryAdd_checked_valid : ⊢ spec!{ tryAdd } :=
  Benchmark.SolkeyOz.OZMath.spec_tryAdd

/-- The control at the witnesses' boundary values: `evalArith` does not
refute it (the checked `tryAdd` returns `(false, 0)` there). -/
theorem tryAdd_boundary_not_refuted :
    evalArith (poolDom [W - 1]) (Fml.peel (args (W - 1) (W - 1)) start (spec!{ tryAdd })).2.1
      (Fml.peel (args (W - 1) (W - 1)) start (spec!{ tryAdd })).2.2 ≠ .ff := by decide +kernel

/-- `tryAdd` under SolKey's reading, body and clause over `Int`: for
`b >= 0`, `c = a + b` is never `< a`, so the body returns `(true, a + b)`
and `success -> r == a + b` holds, `!success -> r == 0` vacuously. -/
theorem tryAdd_unbounded_holds (a b : Int) (hb : 0 ≤ b) :
    let c := a + b
    let success := !decide (c < a)
    let r := if decide (c < a) then 0 else c
    (success = true → r = a + b) ∧ (success = false → r = 0) := by
  have : ¬ (a + b < a) := by omega
  simp [this]

/--
info: 'Solidity.Examples.Tactics.SpecArithReading.ceilDiv_checked_refuted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms ceilDiv_checked_refuted
/--
info: 'Solidity.Examples.Tactics.SpecArithReading.average_checked_refuted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms average_checked_refuted

end Solidity.Examples.Tactics.SpecArithReading
