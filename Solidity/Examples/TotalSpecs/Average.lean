import Solidity.Calculus.ExactRun
import Solidity.Calculus.HashSwap
import Solidity.Examples.Benchmark.MathLib.Average
import Solidity.Examples.Tactics.SpecUnbounded
import Solidity.Examples.TotalSpecs.Support

/-!
# Total specification of the overflow-free average

`return (a & b) + (a ^ b) / 2;` (`Examples/Benchmark/MathLib/Average.lean`):

* `word_steps`: on all words each operator of the body returns, the last one
  `⌊(a + b) / 2⌋`, by the carry identity `a + b = 2 * (a & b) + (a ^ b)`
  over `Nat` (`Tactics.SpecUnbounded.add_eq_and_xor`, reused) and on words
  (`carry_words`);
* `average_total`: the `TotalSpec` with `requires true`, whose `ensures` are
  the port's two clauses;
* `average_floor`: at run level, the result is the floor of half the
  mathematical sum and lies between the arguments, and nothing else changes;
* `averageTarget_valid`, `averageTarget_proved`: the port's obligation;
* `unguarded_not_total`: without its overflow guard the first clause is no
  valid `ensures`.

`sol_close` runs out of heartbeats on the leaf that applying `average_total`
leaves of the port's obligation, so both proofs of it evaluate their leaf by
hand.
-/

namespace Solidity.Examples.TotalSpecs.Average

open Solidity.Decide
open Solidity.Examples.Benchmark.MathLib.Average
open Solidity.Examples.Tactics.SpecUnbounded (add_eq_and_xor)
local instance : InContract := ⟨Average⟩
open scoped Scoped

/-! ## The body on words -/

abbrev Word := PrimTy.uint.Denote

def two : Word := ⟨2, by decide⟩

/-- `type(uint256).max`. -/
def maxWord : Word :=
  ⟨115792089237316195423570985008687907853269984665640564039457584007913129639935, by decide⟩

/-- `⌊(a + b) / 2⌋` over the integers, a word for all words `a`, `b`. -/
def floorHalf (a b : Word) : Word :=
  ⟨(a.val + b.val) / 2, uint_inRange (by have := uint_val_nonneg a; have := uint_val_nonneg b; omega)
    (by have := uint_val_lt a; have := uint_val_lt b; omega)⟩

theorem half_eval {x w : Word} (h : w.val = x.val / 2) : BinOp.evalT .div rfl x two = some w :=
  uint_ofInt?_of_val (h.trans (Int.tdiv_eq_ediv_of_nonneg (uint_val_nonneg x)).symm)

theorem parity_eval {x w : Word} (h : w.val = x.val % 2) : BinOp.evalT .mod rfl x two = some w :=
  uint_ofInt?_of_val (h.trans (Int.tmod_eq_emod_of_nonneg (uint_val_nonneg x)).symm)

theorem add_eval {x y w : Word} (h : w.val = x.val + y.val) : BinOp.evalT .add rfl x y = some w :=
  uint_ofInt?_of_val h

theorem mul_eval {x y w : Word} (h : w.val = x.val * y.val) : BinOp.evalT .mul rfl x y = some w :=
  uint_ofInt?_of_val h

/-- The carry identity on words, at the model's `&` and `^` (`Semantics.uintBitwise`). -/
theorem carry_words (a b : Word) : a.val + b.val =
    2 * Semantics.uintBitwise (· &&& ·) a.val b.val + Semantics.uintBitwise (· ^^^ ·) a.val b.val := by
  have := add_eq_and_xor a.val.toNat b.val.toNat
  have := uint_toNat_cast a
  have := uint_toNat_cast b
  rw [bitwise_toNat, bitwise_toNat]
  omega

/-- **The body never overflows**: `a & b`, `a ^ b`, `(a ^ b) / 2` and their
checked sum all return, the sum `⌊(a + b) / 2⌋`. -/
theorem word_steps (a b : Word) : ∃ c x h : Word,
    BinOp.evalT .band rfl a b = some c ∧ BinOp.evalT .bxor rfl a b = some x ∧
    BinOp.evalT .div rfl x two = some h ∧ BinOp.evalT .add rfl c h = some (floorHalf a b) := by
  have carry := carry_words a b
  rw [bitwise_toNat, bitwise_toNat] at carry
  have ha := uint_toNat_lt a
  have hx := Nat.xor_lt_two_pow ha (uint_toNat_lt b)
  have hc := Nat.lt_of_le_of_lt (Nat.and_le_left (m := b.val.toNat)) ha
  have h1 := band_val rfl a b
  have h2 := bxor_val rfl a b
  generalize a.val.toNat &&& b.val.toNat = c at *
  generalize a.val.toNat ^^^ b.val.toNat = x at *
  have hs : (a.val + b.val) / 2 = (c : Int) + (x : Int) / 2 := by omega
  rw [uint_ofInt?_eq (Int.natCast_nonneg _) (Int.ofNat_lt.2 hc)] at h1
  rw [uint_ofInt?_eq (Int.natCast_nonneg _) (Int.ofNat_lt.2 hx)] at h2
  exact ⟨_, _, ⟨(x : Int) / 2, uint_inRange (by omega) (by omega)⟩, h1, h2, half_eval rfl,
    add_eval hs⟩

/-! ## The run -/

def averageCall : Fml Average [] := dl!{ [ uint r = average(x, y); ] true }

/-- `r = (a & b) + (a ^ b) / 2;`, the inlined body. -/
abbrev averageBody := call_part% 2 averageCall

/-- `b`, `a`: the newest first. -/
abbrev Params : Ctx := [.val .uint, .val .uint]

/-- The state the body leaves: the entry state `σ` and the result. -/
def after (σ : State Average Params) : State Average (.val .uint :: Params) :=
  σ.push (t := .val .uint) (floorHalf σ.env.2.1 σ.env.1)

/-- Every call that returns one word enters the body with it at `0`. -/
theorem enter_eq {Γ Γ' : Ctx} (ret : CallRet Γ [.val .uint] Γ') (σ : State Average Params) :
    ret.enterT σ = ⟨σ.push (t := .val .uint) (PrimTy.dflt .uint), List.prefix_refl _⟩ := by
  cases ret with
  | val => rfl
  | rets bs => cases bs with | snoc bs => cases bs; rfl

theorem average_run (σ : State Average Params) :
    Prog.run (σ.push (t := .val .uint) (PrimTy.dflt .uint)) averageBody =
      .ok ⟨after σ, List.prefix_refl _⟩ := by
  obtain ⟨c, x, h, hc, hx, hh, hr⟩ := word_steps σ.env.2.1 σ.env.1
  refine (Prog.run_cons_ok (P := .nil) (σ := σ.push (t := .val .uint) (PrimTy.dflt .uint))
    (o := ⟨after σ, List.prefix_refl _⟩) ?_).trans rfl
  show ((TRes.ofOpt (BinOp.evalT .band rfl σ.env.2.1 σ.env.1)).bind fun c =>
    ((TRes.ofOpt (BinOp.evalT .bxor rfl σ.env.2.1 σ.env.1)).bind fun x =>
      TRes.ofOpt (BinOp.evalT .div rfl x two)).bind fun h =>
        TRes.ofOpt (BinOp.evalT .add rfl c h)).bind _ = _
  rw [hc, hx]
  show ((TRes.ofOpt (BinOp.evalT .div rfl x two)).bind fun h =>
        TRes.ofOpt (BinOp.evalT .add rfl c h)).bind _ = _
  rw [hh]
  show (TRes.ofOpt (BinOp.evalT .add rfl c h)).bind _ = _
  rw [hr]
  rfl

/-- **The floor of the average, for all words**, those with
`a + b > type(uint256).max` included: from every state the body returns a
word `w = ⌊(a + b) / 2⌋` over the integers, between `a` and `b`, and leaves
the entry state (storage, ledger, memory, parameters) with `w` on top. -/
theorem average_floor {Γ Γ' : Ctx} (ret : CallRet Γ [.val .uint] Γ') (σ : State Average Params) :
    ∃ (w : Word) (o : Out Average (ret.enterT σ).st.H (.val .uint :: Params)),
      Prog.run (ret.enterT σ).st averageBody = .ok o ∧ o.st = σ.push (t := .val .uint) w ∧
      w.val = (σ.env.2.1.val + σ.env.1.val) / 2 ∧
      min σ.env.2.1.val σ.env.1.val ≤ w.val ∧ w.val ≤ max σ.env.2.1.val σ.env.1.val := by
  rw [enter_eq ret σ]
  exact ⟨_, _, average_run σ, rfl, rfl, by simp only [floorHalf]; omega,
    by simp only [floorHalf]; omega⟩

/-- The largest sum, `2 * type(uint256).max`, does not fit a word, and its half does. -/
theorem floorHalf_max : BinOp.evalT .add rfl maxWord maxWord = none ∧
    floorHalf maxWord maxWord = maxWord := by
  decide +kernel

/-! ## The total specification -/

/-- The result, the snapshots `oldNet` and `old`, the parameters. -/
abbrev Post : Ctx := .val .uint :: (Olds ++ Params)

/-- `a <= type(uint256).max - b -> \result == (a + b) / 2`. -/
def guardedClause : Fml Average Post := cdlIn![uint a, uint b, old, oldNet, uint r]{
  a <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - b →
    r = (a + b) / 2 }

/-- `\result == a / 2 + b / 2 + (a % 2) * (b % 2)` at the locals `a`, `b`,
`r`, as a term: the formula notation has no `%`. -/
abbrev exactFml {Δ : Ctx} (a b r : Idx Δ (.val .uint)) : Fml Average Δ :=
  let a := .pvV a
  let b := .pvV b
  let n2 := .app0 (.lit two)
  .eq (.pvV r) (.app2 (.binop .add rfl)
    (.app2 (.binop .add rfl) (.app2 (.binop .div rfl) a n2) (.app2 (.binop .div rfl) b n2))
    (.app2 (.binop .mul rfl) (.app2 (.binop .mod rfl) a n2) (.app2 (.binop .mod rfl) b n2)))

def exactClause : Fml Average Post :=
  exactFml (.there (.there (.there (.there .here)))) (.there (.there (.there .here))) .here

/-- What `guardedClause` says of the words `a`, `b` and the result `r`. -/
def GuardedAt (a b r : Word) : Prop :=
  (BinOp.evalT .sub rfl maxWord b).bind (BinOp.evalT .le rfl a) = some true →
    some r = (BinOp.evalT .add rfl a b).bind fun s => BinOp.evalT .div rfl s two

/-- What `exactClause` says of the words `a`, `b` and the result `r`. -/
def ExactAt (a b r : Word) : Prop :=
  some r =
    ((BinOp.evalT .div rfl a two).bind fun x => (BinOp.evalT .div rfl b two).bind
      (BinOp.evalT .add rfl x)).bind fun s =>
    ((BinOp.evalT .mod rfl a two).bind fun x => (BinOp.evalT .mod rfl b two).bind
      (BinOp.evalT .mul rfl x)).bind fun m => BinOp.evalT .add rfl s m

theorem holds_exactFml {Δ : Ctx} (τ : State Average Δ) (a b r : Idx Δ (.val .uint)) :
    holds τ (exactFml a b r) ↔ ExactAt (TEnv.get a τ.env) (TEnv.get b τ.env) (TEnv.get r τ.env) :=
  Iff.rfl

/-- `guardedClause` at the locals `a`, `b`, `r`. -/
abbrev guardedFml {Δ : Ctx} (a b r : Idx Δ (.val .uint)) : Fml Average Δ :=
  .imp (.eq (.app2 (.binop .le rfl) (.pvV a) (.app2 (.binop .sub rfl) (.app0 (.lit maxWord)) (.pvV b)))
      (.app0 (.lit (p := .bool) true)))
    (.eq (.pvV r) (.app2 (.binop .div rfl) (.app2 (.binop .add rfl) (.pvV a) (.pvV b))
      (.app0 (.lit two))))

theorem holds_guardedFml {Δ : Ctx} (τ : State Average Δ) (a b r : Idx Δ (.val .uint)) :
    holds τ (guardedFml a b r) ↔
      GuardedAt (TEnv.get a τ.env) (TEnv.get b τ.env) (TEnv.get r τ.env) := Iff.rfl

theorem guardedAt_floorHalf (a b : Word) : GuardedAt a b (floorHalf a b) := by
  intro hg
  have hb := uint_val_lt b
  have hb0 := uint_val_nonneg b
  have ha0 := uint_val_nonneg a
  rw [show BinOp.evalT .sub rfl maxWord b = some ⟨maxWord.val - b.val,
    uint_inRange (by simp only [maxWord]; omega) (by simp only [maxWord]; omega)⟩ from
      uint_ofInt?_of_val rfl] at hg
  have hle : a.val ≤ maxWord.val - b.val := of_decide_eq_true (Option.some.inj hg)
  simp only [maxWord] at hle
  rw [add_eval (w := ⟨a.val + b.val, uint_inRange (by omega) (by omega)⟩) rfl]
  exact (half_eval rfl).symm

theorem exactAt_floorHalf (a b : Word) : ExactAt a b (floorHalf a b) := by
  unfold ExactAt
  have hb := uint_val_lt b
  have ha := uint_val_lt a
  have hb0 := uint_val_nonneg b
  have ha0 := uint_val_nonneg a
  have hm : a.val % 2 * (b.val % 2) = if a.val % 2 = 1 ∧ b.val % 2 = 1 then 1 else 0 := by
    rcases Int.emod_two_eq a.val with h | h <;> rcases Int.emod_two_eq b.val with h' | h' <;>
      simp [h, h']
  have hsum : (a.val + b.val) / 2 = a.val / 2 + b.val / 2 + a.val % 2 * (b.val % 2) := by
    rw [hm]; split <;> omega
  rw [half_eval (w := ⟨a.val / 2, uint_inRange (by omega) (by omega)⟩) rfl,
    half_eval (w := ⟨b.val / 2, uint_inRange (by omega) (by omega)⟩) rfl,
    parity_eval (w := ⟨a.val % 2, uint_inRange (by omega) (by omega)⟩) rfl,
    parity_eval (w := ⟨b.val % 2, uint_inRange (by omega) (by omega)⟩) rfl]
  simp only [Option.bind_some]
  rw [add_eval (w := ⟨a.val / 2 + b.val / 2, uint_inRange (by omega) (by omega)⟩) rfl,
    mul_eval (w := ⟨a.val % 2 * (b.val % 2), uint_inRange (by rw [hm]; split <;> omega)
      (by rw [hm]; split <;> omega)⟩) rfl]
  exact (add_eval hsum).symm

/-- `Average` has one storage, since it has no state variable: `true` is its
whole-storage frame, and no formula states `storage = old`. -/
theorem storage_eq (s t : Storage Average) : s = t := by
  cases s; cases t; rfl

/-- `requires true; ensures a <= type(uint256).max - b -> \result == (a + b) / 2;
ensures \result == a / 2 + b / 2 + (a % 2) * (b % 2);`:
`average` always returns, with both clauses.  The frame is `true`, the whole
storage by `storage_eq` (`average_floor` keeps the rest of the state too), and
with `requires true` the revert half is empty. -/
theorem average_total {Γ Γ' : Ctx} (ret : CallRet Γ [.val .uint] Γ') :
    TotalSpec ret averageBody cdlIn![uint a, uint b]{ true }
      (.and guardedClause exactClause) cdlIn![uint a, uint b, old, oldNet, uint r]{ true } := by
  refine ⟨fun σ _ => ?_, fun σ h => absurd trivial h⟩
  rw [enter_eq ret σ, average_run σ]
  exact ⟨⟨⟨guardedAt_floorHalf _ _, exactAt_floorHalf _ _⟩, trivial⟩, nofun⟩

/-! ## The port's obligation -/

theorem holds_local {Γ : Ctx} {m : Modality} {σ : State Average Γ} {i : Idx Γ (.val .uint)}
    {t : Tm Average Γ (.val .uint)} {φ : Fml Average Γ} (v : Word)
    (h : holds (σ.setLocal i v) φ) (ht : t.eval σ = some v := by rfl)
    (hp : (Upd.snoc .nil (.local i (.val t))).pushFree = true := by rfl) :
    holds σ (.upd m (.snoc .nil (.local i (.val t))) φ) :=
  (Upd.afterT_local1 m σ i t hp _).2 (by rw [ht]; exact h)

theorem holds_declare {Γ : Ctx} {m : Modality} {σ : State Average Γ} {x : Var}
    {t : Tm Average Γ (.val .uint)} {φ : Fml Average (.val .uint :: Γ)} (v : Word)
    (h : holds (σ.push (t := .val .uint) v) φ) (ht : t.eval σ = some v := by rfl)
    (hp : (Upd.decl .nil x (.val t)).pushFree = true := by rfl) :
    holds σ (.upd m (.decl .nil x (.val t)) φ) :=
  (Upd.afterT_decl1 m σ x t hp _).2 (by rw [ht]; exact h)

/-- `land v by e`: the update in front stores `v`, the value `e` evaluates its
term to; a hidden binder before it is any value. -/
local macro "land " v:term:max " by " e:term:max : tactic => `(tactic| first
  | refine holds_declare $v ?_ (ht := by exact $e)
  | refine holds_local $v ?_ (ht := by exact $e)
  | (intro _; refine holds_local $v ?_ (ht := by exact $e))
  | (intro _ _; refine holds_local $v ?_ (ht := by exact $e)))

/-- `averageTarget` by `average_total` at the call (`useTotalBoxC`). -/
theorem averageTarget_valid : ⊨ᶠ averageTarget := by
  unfold averageTarget
  sol_step
  total_contract .pure (average_total _)
  · sol_symex; sol_close
  · sol_symex
    intro σ a b _
    land (PrimTy.dflt .uint) by rfl
    land a by rfl
    land b by rfl
    refine (Upd.afterT_lands_iff (U := snapOld) (g := State.globG _) (τ := State.snap _)
      ⟨rfl, rfl, fun i => by rcases i with _ | _ | _ <;> rfl⟩ _ _).2 ?_
    intro r h
    refine (Upd.afterT_lands_iff (Upd.lands_drop_nil _ _) _ _).2 ?_
    land r by rfl
    have he := (holds_exactFml _ _ _ _).1 h.1.2
    have hg := (holds_guardedFml _ _ _ _).1 h.1.1
    exact ⟨(holds_guardedFml _ _ _ _).2 hg, (holds_exactFml _ _ _ _).2 he⟩

/-- `averageTarget` as a derivation, the form the census records. -/
theorem averageTarget_proved : ⊢ averageTarget := by
  sol_prove (steps := 128)
  sol_leaf
  intro σ a b _
  obtain ⟨c, x, h, hc, hx, hh, hr⟩ := word_steps a b
  land (PrimTy.dflt .uint) by rfl
  land a by rfl
  land b by rfl
  land (PrimTy.dflt .uint) by rfl
  land c by hc
  land x by hx
  land h by hh
  refine (holds_upd_popNil _ _ _ _).2 ?_
  land (floorHalf a b) by hr
  iterate 3 refine (holds_upd_popNil _ _ _ _).2 ?_
  refine (Upd.afterT_lands_iff (Upd.lands_drop_nil _ _) _ _).2 ?_
  land (floorHalf a b) by rfl
  exact ⟨guardedAt_floorHalf a b, exactAt_floorHalf a b⟩

/-! ## Control: the guard is needed -/

/-- `\result == (a + b) / 2`, checked at `uint256`. -/
def unguardedClause : Fml Average Post := cdlIn![uint a, uint b, old, oldNet, uint r]{
  r = (a + b) / 2 }

/-- At `a = b = type(uint256).max` the body returns and the clause's `a + b`
overflows, so not even the box contract holds. -/
theorem unguarded_not_box {Γ Γ' : Ctx} (ret : CallRet Γ [.val .uint] Γ') (frame : Fml Average Post) :
    ¬ FunContract ret averageBody .tt (.and unguardedClause frame) .box := by
  intro h
  have h' := h ((State.init Average).withEnv (maxWord, maxWord, ())) trivial
  rw [enter_eq ret, average_run] at h'
  have h1 : some (floorHalf maxWord maxWord) =
    (BinOp.evalT .add rfl maxWord maxWord).bind fun s => BinOp.evalT .div rfl s two := h'.1.1
  rw [floorHalf_max.1] at h1
  cases h1

/-- **`ensures \result == (a + b) / 2` is false of `average`**, with any frame. -/
theorem unguarded_not_total {Γ Γ' : Ctx} (ret : CallRet Γ [.val .uint] Γ')
    (frame : Fml Average Post) : ¬ TotalSpec ret averageBody .tt unguardedClause frame :=
  fun h => unguarded_not_box ret frame h.box

/-- info: 'Solidity.Examples.TotalSpecs.Average.carry_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms carry_words
/-- info: 'Solidity.Examples.TotalSpecs.Average.word_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms word_steps
/-- info: 'Solidity.Examples.TotalSpecs.Average.average_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms average_floor
/-- info: 'Solidity.Examples.TotalSpecs.Average.average_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms average_total
/-- info: 'Solidity.Examples.TotalSpecs.Average.averageTarget_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms averageTarget_valid
/-- info: 'Solidity.Examples.TotalSpecs.Average.averageTarget_proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms averageTarget_proved
/-- info: 'Solidity.Examples.TotalSpecs.Average.unguarded_not_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms unguarded_not_total

end Solidity.Examples.TotalSpecs.Average
