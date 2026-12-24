import Solidity.Examples.Benchmark.FixedPoint.BondingCurve
import Solidity.Examples.SumInvariants.Withdrawal
import Solidity.Examples.TotalSpecs.Support

namespace Solidity.Examples.TotalSpecs.BondingCurve

open Solidity.Examples.Benchmark.FixedPoint.BondingCurve
open MappingSum SumInvariants.Withdrawal
open scoped Scoped
local instance : InContract := ⟨BondingCurve⟩

/-! ## The pool balance -/

/-- `getPoolBalance(s)` at slope `m` and initial price `p`, each division truncating. -/
def pool (m p s : Int) : Int :=
  m * (s * s / 1000000000000000000) / 1000000000000000000 * 1000000000000000000
    / 2000000000000000000 + s * p / 1000000000000000000

/-- No product and not the sum of `pool` exceeds a word. -/
def Fits (m p s : Int) : Prop :=
  s * s < Semantics.uintBound ∧ m * (s * s / 1000000000000000000) < Semantics.uintBound ∧
  m * (s * s / 1000000000000000000) / 1000000000000000000 * 1000000000000000000
    < Semantics.uintBound ∧
  s * p < Semantics.uintBound ∧ pool m p s < Semantics.uintBound

section Math
variable {m p s t : Int}

theorem square_mono (hs : 0 ≤ s) (h : s ≤ t) :
    s * s / 1000000000000000000 ≤ t * t / 1000000000000000000 :=
  Int.ediv_le_ediv (by decide) (Int.mul_le_mul h h hs (Int.le_trans hs h))

/-- **The pool balance is monotone in the supply.** -/
theorem pool_mono (hm : 0 ≤ m) (hp : 0 ≤ p) (hs : 0 ≤ s) (h : s ≤ t) : pool m p s ≤ pool m p t := by
  have h₁ := Int.mul_le_mul_of_nonneg_left (square_mono hs h) hm
  have h₂ := Int.mul_le_mul_of_nonneg_right h hp
  unfold pool; omega

theorem pool_nonneg (hm : 0 ≤ m) (hp : 0 ≤ p) (hs : 0 ≤ s) : 0 ≤ pool m p s := by
  have h₁ := Int.mul_nonneg hm (Int.ediv_nonneg (Int.mul_nonneg hs hs)
    (by decide : (0 : Int) ≤ 1000000000000000000))
  have h₂ := Int.mul_nonneg hs hp
  unfold pool; omega

/-- A smaller supply fits where a larger one does. -/
theorem Fits.mono (hm : 0 ≤ m) (hp : 0 ≤ p) (hs : 0 ≤ s) (h : s ≤ t) (hf : Fits m p t) :
    Fits m p s := by
  have h₀ := Int.mul_le_mul h h hs (Int.le_trans hs h)
  have h₁ := Int.mul_le_mul_of_nonneg_left (square_mono hs h) hm
  have h₂ := Int.mul_le_mul_of_nonneg_right h hp
  have h₃ := pool_mono hm hp hs h
  unfold Fits at *; omega

/-- `Fits` is the conjunction of the checks of the source's operations, in their order. -/
theorem fits_steps (hm : 0 ≤ m) (hp : 0 ≤ p) (hs : 0 ≤ s) :
    (((((0 ≤ s * s ∧ s * s < Semantics.uintBound) ∧
        0 ≤ m * (s * s / 1000000000000000000) ∧
        m * (s * s / 1000000000000000000) < Semantics.uintBound) ∧
      0 ≤ m * (s * s / 1000000000000000000) / 1000000000000000000 * 1000000000000000000 ∧
      m * (s * s / 1000000000000000000) / 1000000000000000000 * 1000000000000000000
        < Semantics.uintBound) ∧
      (0 ≤ s * p ∧ s * p < Semantics.uintBound) ∧
      0 ≤ pool m p s ∧ pool m p s < Semantics.uintBound)) ↔ Fits m p s := by
  have h₁ := Int.mul_nonneg hs hs
  have h₂ := Int.mul_nonneg hm (Int.ediv_nonneg h₁ (by decide : (0 : Int) ≤ 1000000000000000000))
  have h₃ := Int.mul_nonneg hs hp
  have h₄ := pool_nonneg hm hp hs
  unfold Fits; omega

/-- `a * b` fits in a word exactly if `a = 0 ∨ b <= max / a`, which cannot overflow. -/
theorem mul_fits {a b : Int} (ha : 0 ≤ a) : a * b < Semantics.uintBound ↔
    a = 0 ∨ b ≤ (Semantics.uintBound - 1) / a := by
  by_cases h : a = 0
  · subst h; simp [Semantics.uintBound]
  · rw [Int.le_ediv_iff_mul_le (by omega), Int.mul_comm b a]; omega

/-- **The condition as a clause can say it**: three bounds, none of which overflows. -/
theorem fits_iff (hm : 0 ≤ m) (hp : 0 ≤ p) (hs : 0 ≤ s) : Fits m p s ↔
    s ≤ 340282366920938463463374607431768211455 ∧
    (s = 0 ∨ p ≤ (Semantics.uintBound - 1) / s) ∧
    (s * s / 1000000000000000000 = 0 ∨
      m ≤ (Semantics.uintBound - 1) / (s * s / 1000000000000000000)) := by
  have hq := Int.ediv_nonneg (Int.mul_nonneg hs hs) (by decide : (0 : Int) ≤ 1000000000000000000)
  have hsq : s * s < Semantics.uintBound ↔ s ≤ 340282366920938463463374607431768211455 := by
    unfold Semantics.uintBound; constructor <;> intro h
    · refine Int.not_lt.1 fun h' => ?_
      have := Int.mul_le_mul (Int.add_one_le_of_lt h') (Int.add_one_le_of_lt h') (by decide) hs
      omega
    · have := Int.mul_le_mul h h hs (by decide); omega
  rw [← mul_fits hs, ← mul_fits hq, ← hsq, Int.mul_comm _ m]
  have h₁ := Int.mul_nonneg hm hq
  have h₂ := Int.mul_nonneg hs hp
  unfold Fits pool Semantics.uintBound; omega

end Math

/-! ## Reading runs and clauses -/
section General
variable {C : Contract} {Γ Δ : Ctx} {σ : State C Γ} {b P Q : Prop} {v w : Int}

/-- `r` is a word of value `v` exactly if `b`, and otherwise a revert. -/
def Evals (r : TRes Word) (b : Prop) (v : Int) : Prop :=
  match r with | .ok x => b ∧ x.val = v | .error e => ¬ b ∧ e = .revert

theorem Evals.ofInt {n : Int} : Evals (TRes.ofOpt (PrimTy.uint.ofInt? n))
    (0 ≤ n ∧ n < Semantics.uintBound) n := by
  show Evals (TRes.ofOpt (if h : PrimTy.uint.inRange n = true then
    some (⟨n, h⟩ : Word) else none)) _ _
  split
  · exact ⟨of_decide_eq_true ‹_›, rfl⟩
  · exact ⟨fun h => ‹¬ _› (decide_eq_true h), rfl⟩

theorem Evals.congr {r : TRes Word} (h : Evals r P v) (hb : P ↔ Q) (hv : v = w) : Evals r Q w := by
  subst hv; unfold Evals at *; split at h <;> exact ⟨by simpa [hb] using h.1, h.2⟩

theorem Evals.bind {r : TRes Word} {k : Word → TRes Word} (h : Evals r P v)
    (hk : ∀ x : Word, x.val = v → Evals (k x) Q w) : Evals (r >>= k) (P ∧ Q) w := by
  unfold Evals at h; split at h
  · exact (hk _ h.2).congr ⟨fun q => ⟨h.1, q⟩, And.right⟩ rfl
  · exact ⟨fun q => h.1 q.1, h.2⟩

theorem Evals.cases {r : TRes Word} (h : Evals r b v) :
    (b ∧ ∃ x : Word, x.val = v ∧ r = .ok x) ∨ (¬ b ∧ r = .error .revert) := by
  unfold Evals at h; split at h
  · exact .inl ⟨h.1, _, h.2, rfl⟩
  · exact .inr ⟨h.1, by rw [h.2]⟩

variable {x y : Val C Γ .uint}

theorem Evals.add {h h'} (hx : Evals (x.evalT σ) P v) (hy : Evals (y.evalT σ) Q w) :
    Evals ((Val.binop .add h h' x y).evalT σ)
      (P ∧ Q ∧ 0 ≤ v + w ∧ v + w < Semantics.uintBound) (v + w) :=
  hx.bind fun _ e => hy.bind fun _ e' => by subst e e'; exact .ofInt

theorem Evals.sub {h h'} (hx : Evals (x.evalT σ) P v) (hy : Evals (y.evalT σ) Q w) :
    Evals ((Val.binop .sub h h' x y).evalT σ)
      (P ∧ Q ∧ 0 ≤ v - w ∧ v - w < Semantics.uintBound) (v - w) :=
  hx.bind fun _ e => hy.bind fun _ e' => by subst e e'; exact .ofInt

theorem Evals.mul {h h'} (hx : Evals (x.evalT σ) P v) (hy : Evals (y.evalT σ) Q w) :
    Evals ((Val.binop .mul h h' x y).evalT σ)
      (P ∧ Q ∧ 0 ≤ v * w ∧ v * w < Semantics.uintBound) (v * w) :=
  hx.bind fun _ e => hy.bind fun _ e' => by subst e e'; exact .ofInt

/-- Division of words by one that is not zero: it returns, truncating. -/
theorem div_word (a c : Word) (hc : 0 < c.val) :
    ∃ d : Word, BinOp.evalT .div (p := .uint) rfl a c = some d ∧ d.val = a.val / c.val := by
  have ha := word_bounds a
  have h₁ := Int.ediv_nonneg ha.1 (Int.le_of_lt hc)
  have h₂ := Int.ediv_le_self c.val ha.1
  refine ⟨⟨a.val / c.val, decide_eq_true ⟨h₁, Int.lt_of_le_of_lt h₂ ha.2⟩⟩, ?_, rfl⟩
  show (if c.val = 0 then none else some (Int.tdiv a.val c.val)).bind PrimTy.uint.ofInt? = _
  rw [if_neg (by omega), Int.tdiv_eq_ediv_of_nonneg ha.1]
  exact dif_pos _

theorem Evals.div {h h'} (hx : Evals (x.evalT σ) P v) (hy : Evals (y.evalT σ) Q w) (hw : 0 < w) :
    Evals ((Val.binop .div h h' x y).evalT σ) (P ∧ Q) (v / w) := by
  refine (hx.bind fun a e => hy.bind (Q := True) fun c e' => ?_).congr (by simp) rfl
  obtain ⟨d, hd, e''⟩ := div_word a c (by omega)
  subst e e'
  show Evals (TRes.ofOpt (BinOp.evalT .div (p := .uint) rfl a c)) _ _
  rw [hd]; exact ⟨trivial, e''⟩

theorem Evals.simple {a : Simple C Γ .uint} : Evals ((Val.simple a).evalT σ) True (a.evalT σ).val :=
  ⟨trivial, rfl⟩

theorem Evals.lit {n : Int} {h} : Evals ((Val.simple (.lit n h) : Val C Γ .uint).evalT σ) True n :=
  ⟨trivial, rfl⟩

theorem Evals.root {n : Name} {h : C.rootType n = some (.prim .uint)} :
    Evals ((Val.read (.root n h)).evalT σ) True (readWord σ.storage (.ofRoot n h)) := by
  rw [eval_read (p := .ofRoot n h) rfl rfl]; exact ⟨trivial, rfl⟩

variable {Ξ : Ctx} {R : State C Δ → Prop}

theorem Ends.mono {step : TStep C Γ Δ} {Q R : State C Δ → Prop} (h : Ends σ step P Q)
    (hb : P ↔ b) (hq : b → ∀ t, Q t → R t) : Ends σ step b R := by
  unfold SumInvariants.Withdrawal.Ends at *; revert h
  cases step σ <;> exact fun h => ⟨by simpa [hb] using h.1, by first | exact h.2 | exact hq (hb.1 h.1) _ h.2⟩

/-- `uint x = e;`, then `next`. -/
theorem declStep {e : Val C Γ .uint} {next : TStep C (.val .uint :: Γ) Δ}
    (he : Evals (e.evalT σ) P v) (hb : b → P)
    (h : P → ∀ r : Word, r.val = v → Ends (σ.push (t := .val .uint) r) next b R) :
    Ends σ (TRun.seq (TRun.declLocal .uint (some e)) next) b R := by
  rcases he.cases with ⟨hp, r, hr, hv⟩ | ⟨hp, hv⟩
  · refine .seq (o := ⟨_, List.prefix_refl _⟩) ?_ (h hp r hr)
    show (e.evalT σ >>= _) = _; rw [hv]; rfl
  · refine .stop ?_ (hp ∘ hb)
    show (e.evalT σ >>= _) = _; rw [hv]; rfl

/-- `n op= e;` at a state variable, then `next`. -/
theorem opStep {n : Name} {h : C.rootType n = some (.prim .uint)} {op : BinOp}
    {a : Simple C Γ .uint} {next : TStep C Γ Δ}
    (he : Evals (TRes.ofOpt (compoundT op .uint
      (readWord σ.storage (.ofRoot n h)) (a.evalT σ).val)) P v) (hb : b → P)
    (k : P → ∀ t, readWord t (.ofRoot n h) = v →
      (∀ q : SRef C (.prim .uint), n ≠ q.root → readWord t q = readWord σ.storage q) →
      Ends (σ.withStorage t) next b R) :
    Ends σ (TRun.seq (TRun.opAssign op (.root n h) (.simple a)) next) b R := by
  have hf := find_word σ.storage (p := .ofRoot n h) rfl
  have run : TRun.opAssign op (.root n h) (.simple a) σ =
      (TRes.ofOpt (compoundT op .uint (readWord σ.storage (.ofRoot n h)) (a.evalT σ).val) >>=
        fun x => TRes.ofOpt (σ.storage.save (.ofRoot n h) (.prim x)) >>= fun t =>
          pure ⟨σ.withStorage t, List.prefix_refl _⟩) := by
    show opStoreT σ op (SRef.ofRoot n h) (a.evalT σ) = _
    unfold opStoreT; rw [hf]; rfl
  rcases he.cases with ⟨hp, x, hx, hr⟩ | ⟨hp, hr⟩
  · obtain ⟨t, ht⟩ := Storage.save_of_find hf (.prim x)
    refine .seq (o := ⟨σ.withStorage t, List.prefix_refl _⟩) ?_ (k hp t ((read_save ht).trans hx)
      fun q hq => SumInvariants.Burnable.root_frame hq ht)
    rw [run, hr, ok_bind, ht]; rfl
  · exact .stop (by rw [run, hr]; rfl) (hp ∘ hb)

/-- `i = e;` for a simple `e`, then `next`. -/
theorem localStep {i : Idx Γ (.val .uint)} {a : Simple C Γ .uint} {next : TStep C Γ Δ}
    (h : Ends (σ.setLocal i (a.evalT σ)) next b R) :
    Ends σ (TRun.seq (TRun.assignLocal i (.simple a)) next) b R :=
  .seq (o := ⟨σ.setLocal i (a.evalT σ), List.prefix_refl _⟩) rfl h

end General

/-! ## The runs -/

/-- `slope` and `initialPrice`: `price`; `totalPurchased` and `reserve`. -/
abbrev slope : SRef BondingCurve (.prim .uint) := .ofRoot "slope" rfl
abbrev price : SRef BondingCurve (.prim .uint) := .ofRoot "initialPrice" rfl
abbrev supply : SRef BondingCurve (.prim .uint) := .ofRoot "totalPurchased" rfl
abbrev reserve : SRef BondingCurve (.prim .uint) := .ofRoot "reserve" rfl

def poolCall : Fml BondingCurve [] := dl!{ [ getPoolBalance(s); ] true }
def buyCall : Fml BondingCurve [] := dl!{ [ buy(n); ] true }
def sellCall : Fml BondingCurve [] := dl!{ [ sell(n); ] true }
/-- The three function bodies. -/
def poolBody := call_part% 2 poolCall
def buyBody := call_part% 2 buyCall
def sellBody := call_part% 2 sellCall

section Runs
variable {Γ Δ : Ctx}

/-- The pool balance and its overflow condition at the storage `s`. -/
abbrev poolAt (s : Storage BondingCurve) (n : Int) : Int :=
  pool (readWord s slope) (readWord s price) n
abbrev FitsAt (s : Storage BondingCurve) (n : Int) : Prop :=
  Fits (readWord s slope) (readWord s price) n

/-- The body of `getPoolBalance`: exactly where `Fits` it returns `pool`. -/
theorem pool_run (τ : State BondingCurve [.val .uint, .val .uint]) :
    let n := (TEnv.get (.there .here) τ.env : Word).val
    (FitsAt τ.storage n ∧ ∃ r : Word, r.val = poolAt τ.storage n ∧
      Prog.runC poolBody τ = .ok ⟨τ.setLocal .here r, List.prefix_refl _⟩) ∨
    (¬ FitsAt τ.storage n ∧ Prog.runC poolBody τ = .error .revert) := by
  intro n
  have hn := word_bounds (TEnv.get (.there .here) τ.env : Word)
  have hm := bounds τ.storage slope
  have hp := bounds τ.storage price
  have key : ∀ e : Val BondingCurve [.val .uint, .val .uint] .uint,
      Evals (e.evalT τ) (FitsAt τ.storage n) (poolAt τ.storage n) →
      let run := Prog.runC (.cons (.assignLocal .here e) .nil) τ
      (FitsAt τ.storage n ∧ ∃ r : Word, r.val = poolAt τ.storage n ∧
        run = .ok ⟨τ.setLocal .here r, List.prefix_refl _⟩) ∨
      (¬ FitsAt τ.storage n ∧ run = .error .revert) := by
    intro e he
    simp only [Prog.runC, Stmt.runC, TRun.seq, TRun.assignLocal]
    rcases he.cases with ⟨hb, r, hr, h⟩ | ⟨hb, h⟩
    · exact .inl ⟨hb, r, hr, by rw [h]; rfl⟩
    · exact .inr ⟨hb, by rw [h]; rfl⟩
  have d : (0 : Int) < 1000000000000000000 := by decide
  refine key _ (.congr (.add (.div (.mul (.div (.mul .root (.div (.mul .simple .simple) .lit d))
    .lit d) .lit) .lit (by decide : (0 : Int) < 2000000000000000000))
    (.div (.mul .simple .root) .lit d)) ?_ rfl)
  simp only [true_and, and_true]
  exact fits_steps hm.1 hp.1 hn.1

/-- `i = getPoolBalance(e);`, then `next`: the call changes the local `i` alone. -/
theorem poolStep {σ : State BondingCurve Γ} {e : Val BondingCurve Γ .uint} {b P : Prop} {n : Int}
    {x y : Var} {i : Idx Γ (.val .uint)} {next : TStep BondingCurve Γ Δ}
    {R : State BondingCurve Δ → Prop} (he : Evals (e.evalT σ) P n)
    (hb : b → P ∧ FitsAt σ.storage n)
    (h : P ∧ FitsAt σ.storage n → ∀ r : Word, r.val = poolAt σ.storage n → Ends (σ.setLocal i r) next b R) :
    Ends σ (TRun.seq (TRun.call (.snoc .nil .uint x e) (.val .uint y (some i))
      (Prog.ext poolBody) (Prog.runC poolBody)) next) b R := by
  rcases he.cases with ⟨hp, a, rfl, ha⟩ | ⟨hp, ha⟩
  · have hargs : (Args.snoc .nil .uint x e).evalT σ = .ok (a, ()) := by
      show (e.evalT σ >>= _) = _; rw [ha]; rfl
    have hrun := (TRun.call_eq (.snoc .nil .uint x e) (.val .uint y (some i))
      (Prog.ext poolBody) (Prog.runC poolBody) σ).trans
      ((congrArg (· >>= _) hargs).trans ((ok_bind ..).trans (TRun.callFrom_eq ..)))
    rcases pool_run ((σ.withEnv (Δ := [.val .uint]) (a, ())).push (t := .val .uint)
      (PrimTy.dflt .uint)) with ⟨hf, r, hr, h'⟩ | ⟨hf, h'⟩
    · refine .seq (o := ⟨σ.setLocal i r, List.prefix_refl _⟩)
        (hrun.trans ((congrArg (Except.map _) h').trans ?_)) (h ⟨hp, hf⟩ r hr)
      show Except.ok (Out.mk (σ.withEnv (TEnv.set i r (TEnv.wk _ Γ σ.env))) _) = _
      congr 2; rw [TEnv.wk_self]; rfl
    · exact .stop (hrun.trans (congrArg (Except.map _) h')) fun h => hf (hb h).2
  · refine .stop ((TRun.call_eq ..).trans ?_) fun h => hp (hb h).1
    rw [show (Args.snoc .nil .uint x e).evalT σ = .error .revert by
      show (e.evalT σ >>= _) = _; rw [ha]; rfl]
    rfl

/-- `buy(n)` can run: the new supply is a word, its pool balance does not overflow, and the
reserve can take the cost. -/
def BuyOk (s : Storage BondingCurve) (n : Int) : Prop :=
  readWord s supply + n < Semantics.uintBound ∧ FitsAt s (readWord s supply + n) ∧
  readWord s reserve + (poolAt s (readWord s supply + n) - poolAt s (readWord s supply))
    < Semantics.uintBound

/-- `sell(n)` can run: `n` is at most the supply, whose pool balance does not overflow, and the
reserve covers the refund. -/
def SellOk (s : Storage BondingCurve) (n : Int) : Prop :=
  n ≤ readWord s supply ∧ FitsAt s (readWord s supply) ∧
  poolAt s (readWord s supply) - poolAt s (readWord s supply - n) ≤ readWord s reserve

/-- From `s` to `t`: the new supply is `a`, the new reserve `r`, and the prices stay. -/
structure Moves (s t : Storage BondingCurve) (a r : Int) : Prop where
  supply : readWord t supply = a
  reserve : readWord t reserve = r
  slope : readWord t slope = readWord s slope
  price : readWord t price = readWord s price

/-- The common end of `buy` and `sell`: `totalPurchased op= n; reserve op= x; return x;`. -/
theorem finish {op : BinOp} {f : Int → Int → Int} {ha hq ha' hq' b}
    (hf : ∀ x y, compoundT op .uint x y = PrimTy.uint.ofInt? (f x y))
    (ρ : State BondingCurve [.val .uint, .val .uint, .val .uint, .val .uint, .val .uint]) :
    let x := (TEnv.get .here ρ.env : Word)
    let n := (TEnv.get (.there (.there (.there (.there .here)))) ρ.env : Word)
    let a := f (readWord ρ.storage supply) n.val
    let r := f (readWord ρ.storage reserve) x.val
    (b ↔ (0 ≤ a ∧ a < Semantics.uintBound) ∧ 0 ≤ r ∧ r < Semantics.uintBound) →
    Ends ρ (Prog.runC (.cons (.opAssign op ha hq (.root "totalPurchased" rfl)
        (.simple (.local (.there (.there (.there (.there .here)))))))
      (.cons (.opAssign op ha' hq' (.root "reserve" rfl) (.simple (.local .here)))
      (.cons (.assignLocal (.there (.there (.there .here))) (.simple (.local .here))) .nil)))) b
      fun t => TEnv.get (.there (.there (.there .here))) t.env = x ∧
        TEnv.get (.there (.there (.there (.there .here)))) t.env = n ∧
        Moves ρ.storage t.storage a r := by
  intro x n a r hb
  have ev : ∀ u v, Evals (TRes.ofOpt (compoundT op .uint u v))
      (0 ≤ f u v ∧ f u v < Semantics.uintBound) (f u v) := fun u v => by rw [hf]; exact .ofInt
  refine opStep (ev _ _) (fun h => (hb.1 h).1) fun h₁ t ht ft => ?_
  have e : f (readWord t reserve) x.val = r :=
    congrArg (f · _) (ft reserve (by exact (by decide : "totalPurchased" ≠ "reserve")))
  refine opStep ((ev _ _).congr (Q := 0 ≤ r ∧ r < Semantics.uintBound) (by
    show 0 ≤ f (readWord t reserve) x.val ∧ f (readWord t reserve) x.val < _ ↔ _; rw [e]) e)
    (fun h => (hb.1 h).2) fun h₂ u hu fu => localStep (.nil (hb.2 ⟨h₁, h₂⟩) ⟨rfl, rfl, ?_, hu, ?_, ?_⟩)
  · exact (fu supply (by exact (by decide : "reserve" ≠ "totalPurchased"))).trans ht
  · exact (fu slope (by exact (by decide : "reserve" ≠ "slope"))).trans
      (ft slope (by exact (by decide : "totalPurchased" ≠ "slope")))
  · exact (fu price (by exact (by decide : "reserve" ≠ "initialPrice"))).trans
      (ft price (by exact (by decide : "totalPurchased" ≠ "initialPrice")))

/-- What `buy` and `sell` leave from the entry `τ`: the result `c`, the parameter kept, and the
new supply `a` and reserve `r`. -/
def Leaves (τ : State BondingCurve [.val .uint, .val .uint]) (c a r : Int)
    (t : State BondingCurve [.val .uint, .val .uint, .val .uint, .val .uint, .val .uint]) : Prop :=
  (TEnv.get (.there (.there (.there .here))) t.env : Word).val = c ∧
  TEnv.get (.there (.there (.there (.there .here)))) t.env = TEnv.get (.there .here) τ.env ∧
  Moves τ.storage t.storage a r

/-- **`buy(n)` in every state**: it returns exactly if `BuyOk`, and otherwise reverts. The cost is
the pool balance at the new supply less that at the old one. -/
theorem buy_ends (τ : State BondingCurve [.val .uint, .val .uint]) :
    let n := (TEnv.get (.there .here) τ.env : Word).val
    let s := readWord τ.storage supply
    let c := poolAt τ.storage (s + n) - poolAt τ.storage s
    Ends τ (Prog.runC buyBody) (BuyOk τ.storage n)
      (Leaves τ c (s + n) (readWord τ.storage reserve + c)) := by
  intro n s c
  have hn := word_bounds (TEnv.get (.there .here) τ.env : Word)
  have hs := bounds τ.storage supply
  have hr := bounds τ.storage reserve
  have hm := bounds τ.storage slope
  have hp := bounds τ.storage price
  have hle : s ≤ s + n := Int.le_add_of_nonneg_right hn.1
  have hc₀ : 0 ≤ c := Int.sub_nonneg_of_le (pool_mono hm.1 hp.1 hs.1 hle)
  refine .seq (o := ⟨_, List.prefix_refl _⟩) rfl ?_
  refine poolStep (i := .here) .root
    (fun h => ⟨trivial, Fits.mono hm.1 hp.1 hs.1 hle h.2.1⟩) fun _ c₁ hc₁ => ?_
  refine .seq (o := ⟨_, List.prefix_refl _⟩) rfl ?_
  refine poolStep (i := .here) (.add .root .simple)
    (fun h => ⟨⟨trivial, trivial, Int.le_trans hs.1 hle, h.1⟩, h.2.1⟩) fun hb c₂ hc₂ => ?_
  have hd : c₂.val - c₁.val = c := by rw [hc₁, hc₂]; rfl
  have hw := word_bounds c₁
  have hw' := word_bounds c₂
  refine declStep (v := c) ((Evals.sub .simple .simple).congr (Q := True)
    ⟨fun _ => trivial, fun _ => ⟨trivial, trivial, hd ▸ hc₀, by
      show c₂.val - c₁.val < _; omega⟩⟩ hd) (fun _ => trivial) fun _ x hx => ?_
  have er : readWord τ.storage reserve + x.val = readWord τ.storage reserve + c := by rw [hx]
  refine Ends.mono (finish (fun _ _ => rfl) _ Iff.rfl) ⟨fun h => ⟨hb.1.2.2.2, hb.2, ?_⟩,
    fun h => ⟨hb.1.2.2, ?_⟩⟩ fun _ t h => ⟨(congrArg Subtype.val h.1).trans hx, h.2.1, ?_⟩
  · exact Int.lt_of_le_of_lt (Int.le_of_eq er.symm) h.2.2
  · exact (congrArg (fun v => 0 ≤ v ∧ v < Semantics.uintBound) er).mpr
      ⟨Int.add_nonneg hr.1 hc₀, h.2.2⟩
  · exact (congrArg (Moves τ.storage t.storage (s + n)) er).mp h.2.2

/-- **`sell(n)` in every state**: it returns exactly if `SellOk`, and otherwise reverts. The refund
is the pool balance at the old supply less that at the new one. -/
theorem sell_ends (τ : State BondingCurve [.val .uint, .val .uint]) :
    let n := (TEnv.get (.there .here) τ.env : Word).val
    let s := readWord τ.storage supply
    let c := poolAt τ.storage s - poolAt τ.storage (s - n)
    Ends τ (Prog.runC sellBody) (SellOk τ.storage n)
      (Leaves τ c (s - n) (readWord τ.storage reserve - c)) := by
  intro n s c
  have hn := word_bounds (TEnv.get (.there .here) τ.env : Word)
  have hs := bounds τ.storage supply
  have hr := bounds τ.storage reserve
  have hm := bounds τ.storage slope
  have hp := bounds τ.storage price
  have hle : s - n ≤ s := Int.sub_le_self s hn.1
  have hlt : s - n < Semantics.uintBound := Int.lt_of_le_of_lt hle hs.2
  refine .seq (o := ⟨_, List.prefix_refl _⟩) rfl ?_
  refine poolStep (i := .here) (.sub .root .simple) (fun h => ⟨⟨trivial, trivial,
    Int.sub_nonneg_of_le h.1, hlt⟩, Fits.mono hm.1 hp.1 (Int.sub_nonneg_of_le h.1) hle h.2.1⟩)
    fun hb₁ c₁ hc₁ => ?_
  have hc₀ : 0 ≤ c := Int.sub_nonneg_of_le (pool_mono hm.1 hp.1 hb₁.1.2.2.1 hle)
  refine .seq (o := ⟨_, List.prefix_refl _⟩) rfl ?_
  refine poolStep (i := .here) .root (fun h => ⟨trivial, h.2.1⟩) fun hb c₂ hc₂ => ?_
  have hd : c₂.val - c₁.val = c := by rw [hc₁, hc₂]; rfl
  have hw := word_bounds c₁
  have hw' := word_bounds c₂
  refine declStep (v := c) ((Evals.sub .simple .simple).congr (Q := True)
    ⟨fun _ => trivial, fun _ => ⟨trivial, trivial, hd ▸ hc₀, by
      show c₂.val - c₁.val < _; omega⟩⟩ hd) (fun _ => trivial) fun _ x hx => ?_
  have er : readWord τ.storage reserve - x.val = readWord τ.storage reserve - c := by rw [hx]
  refine Ends.mono (finish (fun _ _ => rfl) _ Iff.rfl) ⟨fun h => ⟨Int.le_of_sub_nonneg h.1.1, hb.2,
    ?_⟩, fun h => ⟨hb₁.1.2.2, ?_⟩⟩ fun _ t h => ⟨(congrArg Subtype.val h.1).trans hx, h.2.1, ?_⟩
  · exact Int.le_of_sub_nonneg (Int.le_trans h.2.1 (Int.le_of_eq er))
  · exact (congrArg (fun v => 0 ≤ v ∧ v < Semantics.uintBound) er).mpr
      ⟨Int.sub_nonneg_of_le h.2.2, Int.lt_of_le_of_lt (Int.sub_le_self _ hc₀) hr.2⟩
  · exact (congrArg (Moves τ.storage t.storage (s - n)) er).mp h.2.2

end Runs

/-! ## The clauses -/
section Clauses
variable {C : Contract} {Γ : Ctx} {σ : State C Γ} {a b m p : Tm C Γ (.val .uint)} {v w x y : Int}

/-- The clause term `t` is defined at `σ`, with value `v`. -/
def Den (σ : State C Γ) (t : Tm C Γ (.val .uint)) (v : Int) : Prop :=
  ∃ x : Word, t.denote σ = some x ∧ x.val = v

abbrev num (n : Int) (h : PrimTy.uint.inRange n = true) : Tm C Γ (.val .uint) := .app0 (.lit (PrimTy.uint.ofLit n h))
theorem Den.num {n h} : Den σ (num n h) n := ⟨_, rfl, rfl⟩
theorem Den.local {i : Idx Γ (.val .uint)} : Den σ (.pvV i) (TEnv.get i σ.env : Word).val :=
  ⟨_, rfl, rfl⟩
/-- A state variable, read in the storage that `s` denotes. -/
theorem Den.root {n : Name} {h : C.rootType n = some (.prim .uint)} {s : Tm C Γ .st}
    {st : Storage C} (hs : s.eval σ = some st) :
    Den σ (.app2 .find s (.app0 (.root n h))) (readWord st (.ofRoot n h)) := by
  refine ⟨word st (.ofRoot n h), (Tm.denote_eval σ (.app2 .find s (.app0 (.root n h))) _ ?_ :), rfl⟩
  show Op2.eval σ.glob .find (s.eval σ) (some (SRef.ofRoot n h)) = _
  rw [hs]; show (do let v ← st.find (SRef.ofRoot n h); some v.view) = _; rw [find_word _ rfl]; rfl

theorem Den.now {n : Name} {h : C.rootType n = some (.prim .uint)} :
    Den σ (.app2 .find (.app0 .storage) (.app0 (.root n h))) (readWord σ.storage (.ofRoot n h)) :=
  .root rfl
theorem Den.old {n : Name} {h : C.rootType n = some (.prim .uint)} {i : Idx Γ .old} :
    Den σ (.app2 .find (.pvS i) (.app0 (.root n h)))
      (readWord (TEnv.get i σ.env : Storage C) (.ofRoot n h)) := .root rfl

/-- An operator on two defined terms, by what it computes on their words. -/
theorem Den.op {t : Tm C Γ (.val .uint)} {g : Word → Word → Option Word} {z : Int}
    (ht : t.denote σ = (a.denote σ).bind fun x => (b.denote σ).bind (g x)) (ha : Den σ a v)
    (hb : Den σ b w) (hg : ∀ x y : Word, x.val = v → y.val = w → ∃ d, g x y = some d ∧ d.val = z) :
    Den σ t z := by
  obtain ⟨x, hx, ex⟩ := ha; obtain ⟨y, hy, ey⟩ := hb; obtain ⟨d, hd, e⟩ := hg x y ex ey
  exact ⟨d, by rw [ht, hx, hy]; exact hd, e⟩
/-- Where the exact result is a word, the checked conversion gives it. -/
theorem ofInt_some {z : Int} (h₀ : 0 ≤ z) (h₁ : z < Semantics.uintBound) :
    ∃ d : Word, PrimTy.uint.ofInt? z = some d ∧ d.val = z :=
  ⟨⟨z, decide_eq_true ⟨h₀, h₁⟩⟩, dif_pos _, rfl⟩
theorem Den.add {h} (ha : Den σ a v) (hb : Den σ b w) (hz : v + w < Semantics.uintBound) :
    Den σ (.app2 (.binop .add h) a b) (v + w) := .op rfl ha hb fun x y ex ey => by
  subst ex ey; exact ofInt_some (Int.add_nonneg (word_bounds x).1 (word_bounds y).1) hz
theorem Den.sub {h} (ha : Den σ a v) (hb : Den σ b w) (hz : w ≤ v) :
    Den σ (.app2 (.binop .sub h) a b) (v - w) := .op rfl ha hb fun x y ex ey => by
  subst ex ey; exact ofInt_some (Int.sub_nonneg_of_le hz)
    (Int.lt_of_le_of_lt (Int.sub_le_self _ (word_bounds y).1) (word_bounds x).2)
theorem Den.mul {h} (ha : Den σ a v) (hb : Den σ b w) (hz : v * w < Semantics.uintBound) :
    Den σ (.app2 (.binop .mul h) a b) (v * w) := .op rfl ha hb fun x y ex ey => by
  subst ex ey; exact ofInt_some (Int.mul_nonneg (word_bounds x).1 (word_bounds y).1) hz
theorem Den.div {h} (ha : Den σ a v) (hb : Den σ b w) (hz : 0 < w) :
    Den σ (.app2 (.binop .div h) a b) (v / w) := .op rfl ha hb fun x y ex ey => by
  subst ex ey; exact div_word x y hz

theorem holds_same (ha : Den σ a v) (hb : Den σ b w) : holds σ (.eq a b) ↔ v = w := by
  obtain ⟨x, hx, rfl⟩ := ha; obtain ⟨y, hy, rfl⟩ := hb
  rw [holds_eq, hx, hy]
  exact ⟨fun h => congrArg Subtype.val (Option.some.inj h), fun h => congrArg some (Subtype.ext h)⟩
theorem holds_le {h} (ha : Den σ a v) (hb : Den σ b w) :
    holds σ (.eq (.app2 (.binop .le h) a b) (.app0 (.lit true))) ↔ v ≤ w := by
  obtain ⟨x, hx, rfl⟩ := ha; obtain ⟨y, hy, rfl⟩ := hb
  rw [holds_eq]
  show (a.denote σ).bind (fun x => (b.denote σ).bind _) = _ ↔ _
  rw [hx, hy]; show some (decide _) = some true ↔ _; simp
theorem holds_or {φ ψ : Fml C Γ} :
    holds σ (.not (.and (.not φ) (.not ψ))) ↔ holds σ φ ∨ holds σ ψ := by
  show ¬ (¬ _ ∧ ¬ _) ↔ _; exact Classical.not_and_iff_not_or_not.trans (by simp)

abbrev bin (op : BinOp) (a b : Tm C Γ (.val .uint)) (h : op.accepts .uint = true := by rfl) :=
  Tm.app2 (Op2.binop op h) a b
/-- The clause terms of `pool` and of the square in it. -/
abbrev squareTm (a : Tm C Γ (.val .uint)) : Tm C Γ (.val .uint) :=
  bin .div (bin .mul a a) (num 1000000000000000000 rfl)
abbrev poolTm (m p a : Tm C Γ (.val .uint)) : Tm C Γ (.val .uint) :=
  bin .add (bin .div (bin .mul (bin .div (bin .mul m (squareTm a)) (num 1000000000000000000 rfl))
    (num 1000000000000000000 rfl)) (num 2000000000000000000 rfl))
    (bin .div (bin .mul a p) (num 1000000000000000000 rfl))
abbrev leF (a b : Tm C Γ (.val .uint)) : Fml C Γ := .eq (bin .le a b) (.app0 (.lit true))
abbrev orF (φ ψ : Fml C Γ) : Fml C Γ := .not (.and (.not φ) (.not ψ))
abbrev maxTm : Tm C Γ (.val .uint) :=
  num 115792089237316195423570985008687907853269984665640564039457584007913129639935 rfl
/-- The clause of `Fits`, as `fits_iff` has it. -/
abbrev fitsF (m p a : Tm C Γ (.val .uint)) : Fml C Γ :=
  .and (leF a (num 340282366920938463463374607431768211455 rfl))
    (.and (orF (.eq a (num 0 rfl)) (leF p (bin .div maxTm a)))
      (orF (.eq (squareTm a) (num 0 rfl)) (leF m (bin .div maxTm (squareTm a)))))

theorem Den.nonneg (ha : Den σ a v) : 0 ≤ v := by obtain ⟨x, -, rfl⟩ := ha; exact (word_bounds x).1

theorem Den.pool (hm : Den σ m x) (hp : Den σ p y) (ha : Den σ a v) (hf : Fits x y v) :
    Den σ (poolTm m p a) (pool x y v) :=
  have d : (0 : Int) < 1000000000000000000 := by decide
  .add (.div (.mul (.div (.mul hm (.div (.mul ha ha hf.1) .num d) hf.2.1) .num d) .num hf.2.2.1)
    .num (by decide)) (.div (.mul ha hp hf.2.2.2.1) .num d) hf.2.2.2.2

theorem holds_fits (hm : Den σ m x) (hp : Den σ p y) (ha : Den σ a v) :
    holds σ (fitsF m p a) ↔ Fits x y v := by
  have hv := ha.nonneg
  have bound {b : Tm C Γ (.val .uint)} {w z} {c : Tm C Γ (.val .uint)} (hb : Den σ b w)
      (hc : Den σ c z) : holds σ (orF (.eq b (num 0 rfl)) (leF c (bin .div maxTm b))) ↔
        w = 0 ∨ z ≤ (Semantics.uintBound - 1) / w :=
    holds_or.trans <| (or_congr_left (holds_same hb .num)).trans <| by
      by_cases h : w = 0
      · simp only [h, true_or]
      · exact or_congr_right (holds_le hc (.div .num hb (by have := hb.nonneg; omega)))
  rw [fits_iff hm.nonneg hp.nonneg hv]
  refine (and_congr_left' (holds_le ha .num)).trans (and_congr_right fun h => ?_)
  have hsq := Int.mul_le_mul h h hv (by decide)
  exact and_congr (bound ha hp) (bound (.div (.mul ha ha (Int.lt_of_le_of_lt hsq (by decide)))
    .num (by decide)) hm)

end Clauses

/-! ## The total specifications -/

/-- A total specification from what the body does in every state. -/
theorem ends_of_or {C : Contract} {Γ Δ : Ctx} {σ : State C Γ} {step : TStep C Γ Δ} {b : Prop}
    {Q : State C Δ → Prop} (h : (b ∧ ∃ o, step σ = .ok o ∧ Q o.st) ∨
      (¬ b ∧ step σ = .error .revert)) : Ends σ step b Q := by
  unfold SumInvariants.Withdrawal.Ends
  rcases h with ⟨hb, o, e, hq⟩ | ⟨hb, e⟩ <;> rw [e]
  · exact ⟨hb, hq⟩
  · exact ⟨hb, rfl⟩

theorem ofEnds {C : Contract} {Γ rs Γ' ps Γf : Ctx} {ret : CallRet Γ rs Γ'}
    {body : Prog C (rs ++ ps) Γf} {req : Fml C ps} {ens frame : Fml C (rs ++ (Olds ++ ps))}
    {P : State C ps → Prop} {Q : State C ps → State C Γf → Prop}
    (h : ∀ σ, Ends (ret.enterT σ).st body.runC (P σ) (Q σ)) (hreq : ∀ σ, holds σ req ↔ P σ)
    (hens : ∀ σ, P σ → ∀ t, Q σ t →
      holds ((t.drop body.ext).withOlds rs σ.net σ.storage) (.and ens frame)) :
    TotalSpec ret body req ens frame := by
  constructor
  · intro σ hq
    obtain ⟨o, ho⟩ := (h σ).iff.2 ((hreq σ).1 hq)
    rw [show Prog.run _ body = .ok o by unfold Prog.run; rw [Prog.runR_eq]; exact ho]
    exact ⟨hens σ ((hreq σ).1 hq) _ ((h σ).ok ho).2, nofun⟩
  · intro σ hq
    exact ⟨_, by unfold Prog.run; rw [Prog.runR_eq]; exact (h σ).reverts (hq ∘ (hreq σ).2), .inl rfl⟩

/-- The frame of a callee with one parameter, as its `ensures` reads it. -/
abbrev Frame : Ctx := [.val .uint, .oldNet, .old, .val .uint]

/-- `requires` of `getPoolBalance(s)`: `Fits`, by `fits_iff`. -/
def poolReq := cdlIn![uint s]{ (s <= 340282366920938463463374607431768211455 ∧
        (s = 0 ∨ initialPrice <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 / s) ∧
        (s * s / 1000000000000000000 = 0 ∨ slope <=
          115792089237316195423570985008687907853269984665640564039457584007913129639935 / (s * s / 1000000000000000000))) }
/-- `ensures`: the pool balance. -/
def poolEns : Fml BondingCurve Frame :=
  cdlIn![uint s, old, oldNet, uint r]{ r = (find(old, slope) * (s * s / 1000000000000000000) / 1000000000000000000
          * 1000000000000000000 / 2000000000000000000 + s * find(old, initialPrice) / 1000000000000000000) }
/-- `slope` and `initialPrice` are not assigned. -/
def pricesKept : Fml BondingCurve Frame := cdlIn![uint s, old, oldNet, uint r]{
  find(storage, slope) = find(old, slope) ∧
  find(storage, initialPrice) = find(old, initialPrice) }
/-- No state variable is assigned. -/
def allKept : Fml BondingCurve Frame := .and pricesKept cdlIn![uint s, old, oldNet, uint r]{
  find(storage, totalPurchased) = find(old, totalPurchased) ∧
  find(storage, reserve) = find(old, reserve) }
/-- `requires` of `buy(n)`: `BuyOk`. -/
def buyReq := cdlIn![uint n]{ n <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 - totalPurchased ∧
      ((totalPurchased + n) <= 340282366920938463463374607431768211455 ∧
        ((totalPurchased + n) = 0 ∨ initialPrice <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 / (totalPurchased + n)) ∧
        ((totalPurchased + n) * (totalPurchased + n) / 1000000000000000000 = 0 ∨ slope <=
          115792089237316195423570985008687907853269984665640564039457584007913129639935 / ((totalPurchased + n) * (totalPurchased + n) / 1000000000000000000))) ∧
      reserve <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 -
        ((slope * ((totalPurchased + n) * (totalPurchased + n) / 1000000000000000000) / 1000000000000000000
          * 1000000000000000000 / 2000000000000000000 + (totalPurchased + n) * initialPrice / 1000000000000000000)
        - (slope * (totalPurchased * totalPurchased / 1000000000000000000) / 1000000000000000000
          * 1000000000000000000 / 2000000000000000000 + totalPurchased * initialPrice / 1000000000000000000)) }
/-- `ensures`: the result is the difference of the pool balances, by which the reserve grows. -/
def buyEns : Fml BondingCurve Frame := cdlIn![uint n, old, oldNet, uint r]{
      r = (find(old, slope) * ((find(old, totalPurchased) + n) * (find(old, totalPurchased) + n) / 1000000000000000000) / 1000000000000000000
          * 1000000000000000000 / 2000000000000000000 + (find(old, totalPurchased) + n) * find(old, initialPrice) / 1000000000000000000)
        - (find(old, slope) * (find(old, totalPurchased) * find(old, totalPurchased) / 1000000000000000000) / 1000000000000000000
          * 1000000000000000000 / 2000000000000000000 + find(old, totalPurchased) * find(old, initialPrice) / 1000000000000000000) ∧
      find(storage, totalPurchased) = find(old, totalPurchased) + n ∧
      find(storage, reserve) = find(old, reserve) + r }
/-- `requires` of `sell(n)`: `SellOk`. -/
def sellReq := cdlIn![uint n]{ n <= totalPurchased ∧
      (totalPurchased <= 340282366920938463463374607431768211455 ∧
        (totalPurchased = 0 ∨ initialPrice <= 115792089237316195423570985008687907853269984665640564039457584007913129639935 / totalPurchased) ∧
        (totalPurchased * totalPurchased / 1000000000000000000 = 0 ∨ slope <=
          115792089237316195423570985008687907853269984665640564039457584007913129639935 / (totalPurchased * totalPurchased / 1000000000000000000))) ∧
      (slope * (totalPurchased * totalPurchased / 1000000000000000000) / 1000000000000000000
          * 1000000000000000000 / 2000000000000000000 + totalPurchased * initialPrice / 1000000000000000000)
        - (slope * ((totalPurchased - n) * (totalPurchased - n) / 1000000000000000000) / 1000000000000000000
          * 1000000000000000000 / 2000000000000000000 + (totalPurchased - n) * initialPrice / 1000000000000000000) <= reserve }
/-- `ensures`: the result is the difference of the pool balances, by which the reserve falls. -/
def sellEns : Fml BondingCurve Frame := cdlIn![uint n, old, oldNet, uint r]{
      r = (find(old, slope) * (find(old, totalPurchased) * find(old, totalPurchased) / 1000000000000000000) / 1000000000000000000
          * 1000000000000000000 / 2000000000000000000 + find(old, totalPurchased) * find(old, initialPrice) / 1000000000000000000)
        - (find(old, slope) * ((find(old, totalPurchased) - n) * (find(old, totalPurchased) - n) / 1000000000000000000) / 1000000000000000000
          * 1000000000000000000 / 2000000000000000000 + (find(old, totalPurchased) - n) * find(old, initialPrice) / 1000000000000000000) ∧
      find(storage, totalPurchased) = find(old, totalPurchased) - n ∧
      find(storage, reserve) = find(old, reserve) - r }

/-- `ensures` and frame of `getPoolBalance` at a frame `ρ`, the storage unchanged. -/
theorem poolEns_of (ρ : State BondingCurve Frame) {n : Int}
    (hn : (TEnv.get (.there (.there (.there .here))) ρ.env : Word).val = n)
    (hs : (TEnv.get (.there (.there .here)) ρ.env : Storage BondingCurve) = ρ.storage)
    (hf : FitsAt ρ.storage n) (hr : (TEnv.get .here ρ.env : Word).val = poolAt ρ.storage n) :
    holds ρ (.and poolEns allKept) := by
  subst hn; rw [← hs] at hf hr
  have same {n h} := (holds_same (Den.now (σ := ρ) (n := n) (h := h))
    (.old (i := .there (.there .here)))).2 (by rw [hs])
  exact ⟨(holds_same .local (.pool .old .old .local hf)).2 hr, ⟨same, same⟩, same, same⟩

/-- **The total specification of `getPoolBalance`.** -/
theorem pool_total : TotalSpec (call_part% 1 poolCall) poolBody poolReq poolEns allKept := by
  refine ofEnds (P := fun σ => FitsAt σ.storage (TEnv.get .here σ.env : Word).val)
    (Q := fun σ t => ∃ r : Word, r.val = poolAt σ.storage (TEnv.get .here σ.env : Word).val ∧
      t = (σ.push (t := .val .uint) (PrimTy.dflt .uint)).setLocal .here r) (fun σ => ?_)
    (fun σ => holds_fits .now .now .local) fun σ hf t ⟨r, hr, ht⟩ => ?_
  · refine ends_of_or ?_
    rcases pool_run (σ.push (t := .val .uint) (PrimTy.dflt .uint)) with ⟨h, r, hr, e⟩ | ⟨h, e⟩
    · exact .inl ⟨h, _, e, r, hr, rfl⟩
    · exact .inr ⟨h, e⟩
  · subst ht; exact poolEns_of _ rfl rfl hf hr

/-- `buy`'s `ensures` and frame, read at the end `ρ` of a call that could run. -/
theorem buyEns_iff (ρ : State BondingCurve Frame) {n : Int}
    (hn : (TEnv.get (.there (.there (.there .here))) ρ.env : Word).val = n) :
    let so : Storage BondingCurve := TEnv.get (.there (.there .here)) ρ.env
    let s := readWord so supply
    let c := poolAt so (s + n) - poolAt so s
    BuyOk so n → (holds ρ (.and buyEns pricesKept) ↔ (TEnv.get .here ρ.env : Word).val = c ∧
      Moves so ρ.storage (s + n) (readWord so reserve + c)) := by
  intro so s c ok
  have hw := word_bounds (TEnv.get (.there (.there (.there .here))) ρ.env : Word)
  have L : Den ρ (.pvV (.there (.there (.there .here)))) n := hn ▸ .local
  have hs := (bounds so supply).1
  have hm := (bounds so slope).1
  have hp := (bounds so price).1
  have hle : s ≤ s + n := Int.le_add_of_nonneg_right (hn ▸ hw.1)
  refine Iff.trans (and_congr (Iff.trans (and_congr (holds_same .local (.sub
    (.pool .old .old (.add .old L ok.1) ok.2.1)
    (.pool .old .old .old (ok.2.1.mono hm hp hs hle)) (pool_mono hm hp hs hle))) Iff.rfl)
    (and_congr_right fun hr => and_congr (holds_same .now (.add .old L ok.1))
      (holds_same .now (.add .old .local (by rw [hr]; exact ok.2.2)))))
    (and_congr (holds_same .now .old) (holds_same .now .old))) ?_
  exact ⟨fun ⟨⟨h₁, h₂, h₃⟩, h₄, h₅⟩ => ⟨h₁, h₂, h₃.trans (congrArg _ h₁), h₄, h₅⟩,
    fun ⟨h₁, h⟩ => ⟨⟨h₁, h.supply, h.reserve.trans (congrArg _ h₁.symm)⟩, h.slope, h.price⟩⟩

/-- `sell`'s `ensures` and frame, read at the end `ρ` of a call that could run. -/
theorem sellEns_iff (ρ : State BondingCurve Frame) {n : Int}
    (hn : (TEnv.get (.there (.there (.there .here))) ρ.env : Word).val = n) :
    let so : Storage BondingCurve := TEnv.get (.there (.there .here)) ρ.env
    let s := readWord so supply
    let c := poolAt so s - poolAt so (s - n)
    SellOk so n → (holds ρ (.and sellEns pricesKept) ↔ (TEnv.get .here ρ.env : Word).val = c ∧
      Moves so ρ.storage (s - n) (readWord so reserve - c)) := by
  intro so s c ok
  have hw := word_bounds (TEnv.get (.there (.there (.there .here))) ρ.env : Word)
  have L : Den ρ (.pvV (.there (.there (.there .here)))) n := hn ▸ .local
  have hm := (bounds so slope).1
  have hp := (bounds so price).1
  have h₀ : 0 ≤ s - n := Int.sub_nonneg_of_le ok.1
  have hle : s - n ≤ s := Int.sub_le_self _ (hn ▸ hw.1)
  refine Iff.trans (and_congr (Iff.trans (and_congr (holds_same .local (.sub
    (.pool .old .old .old ok.2.1)
    (.pool .old .old (.sub .old L ok.1) (ok.2.1.mono hm hp h₀ hle))
    (pool_mono hm hp h₀ hle))) Iff.rfl)
    (and_congr_right fun hr => and_congr (holds_same .now (.sub .old L ok.1))
      (holds_same .now (.sub .old .local (by rw [hr]; exact ok.2.2)))))
    (and_congr (holds_same .now .old) (holds_same .now .old))) ?_
  exact ⟨fun ⟨⟨h₁, h₂, h₃⟩, h₄, h₅⟩ => ⟨h₁, h₂, h₃.trans (congrArg _ h₁), h₄, h₅⟩,
    fun ⟨h₁, h⟩ => ⟨⟨h₁, h.supply, h.reserve.trans (congrArg _ h₁.symm)⟩, h.slope, h.price⟩⟩

theorem buyReq_iff (σ : State BondingCurve [.val .uint]) :
    holds σ buyReq ↔ BuyOk σ.storage (TEnv.get .here σ.env : Word).val := by
  have hn := (word_bounds (TEnv.get .here σ.env : Word)).1
  have hs := bounds σ.storage supply
  have hr := bounds σ.storage reserve
  have hm := (bounds σ.storage slope).1
  have hp := (bounds σ.storage price).1
  have hle := Int.le_add_of_nonneg_right (a := readWord σ.storage supply) hn
  have hc := pool_mono hm hp hs.1 hle
  refine Iff.trans (b := _ ∧ FitsAt σ.storage (readWord σ.storage supply + (TEnv.get .here σ.env : Word).val) ∧
      readWord σ.storage reserve ≤ Semantics.uintBound - 1 -
        (poolAt σ.storage (readWord σ.storage supply + (TEnv.get .here σ.env : Word).val) -
          poolAt σ.storage (readWord σ.storage supply))) (and_congr_right fun h => ?_) ?_
  · have h := (holds_le .local (.sub .num .now (Int.le_sub_one_of_lt hs.2))).1 h
    have h' : _ ≤ Semantics.uintBound - 1 - readWord σ.storage supply := h
    have hlt : readWord σ.storage supply + _ < Semantics.uintBound :=
      Int.lt_of_le_sub_one (Int.add_le_of_le_sub_left h')
    refine Iff.trans (and_congr (holds_fits .now .now (.add .now .local hlt)) Iff.rfl)
      (and_congr_right fun hf => holds_le .now (.sub .num (.sub (.pool .now .now
        (.add .now .local hlt) hf) (.pool .now .now .now (hf.mono hm hp hs.1 hle)) hc) ?_))
    have h₁ := pool_nonneg hm hp hs.1
    have h₂ : poolAt σ.storage (readWord σ.storage supply + (TEnv.get .here σ.env : Word).val) <
      Semantics.uintBound := hf.2.2.2.2
    show poolAt σ.storage (readWord σ.storage supply + (TEnv.get .here σ.env : Word).val) -
      poolAt σ.storage (readWord σ.storage supply) ≤ Semantics.uintBound - 1
    unfold poolAt at *; omega
  · refine Iff.trans (and_congr (holds_le .local (.sub .num .now (Int.le_sub_one_of_lt hs.2)))
      Iff.rfl) ?_
    show _ ≤ Semantics.uintBound - 1 - readWord σ.storage supply ∧ _ ↔ _
    unfold BuyOk; constructor <;> exact fun h => ⟨by omega, h.2.1, by omega⟩

theorem sellReq_iff (σ : State BondingCurve [.val .uint]) :
    holds σ sellReq ↔ SellOk σ.storage (TEnv.get .here σ.env : Word).val := by
  have hn := (word_bounds (TEnv.get .here σ.env : Word)).1
  have hm := (bounds σ.storage slope).1
  have hp := (bounds σ.storage price).1
  have hle := Int.sub_le_self (readWord σ.storage supply) hn
  refine Iff.trans (and_congr (holds_le .local .now) Iff.rfl) (and_congr_right fun h =>
    Iff.trans (and_congr (holds_fits .now .now .now) Iff.rfl) (and_congr_right fun hf => ?_))
  have h₀ := Int.sub_nonneg_of_le h
  exact holds_le (.sub (.pool .now .now .now hf) (.pool .now .now (.sub .now .local h)
    (hf.mono hm hp h₀ hle)) (pool_mono hm hp h₀ hle)) .now

/-- **The total specification of `buy`.** -/
theorem buy_total : TotalSpec (call_part% 1 buyCall) buyBody buyReq buyEns pricesKept :=
  ofEnds (fun _ => buy_ends _) buyReq_iff fun σ ok t h => by
    exact (buyEns_iff ((t.drop (Prog.ext buyBody)).withOlds [.val .uint] σ.net σ.storage)
      (congrArg Subtype.val h.2.1) ok).2 ⟨h.1, h.2.2⟩

/-- **The total specification of `sell`**, for any body that runs as `sellBody` does: inlined after
another call, the locals of `sell` get other names, which no run reads. -/
theorem sell_total {body : Prog BondingCurve _ _} (hr : body.runC = sellBody.runC := by rfl)
    (he : body.ext = sellBody.ext := by rfl) :
    TotalSpec (call_part% 1 sellCall) body sellReq sellEns pricesKept :=
  ofEnds (fun _ => hr ▸ sell_ends _) sellReq_iff fun σ ok t h => by
    rw [he]
    exact (sellEns_iff ((t.drop (Prog.ext sellBody)).withOlds [.val .uint] σ.net σ.storage)
      (congrArg Subtype.val h.2.1) ok).2 ⟨h.1, h.2.2⟩

/-! ## Buy, then sell -/
section Compose
variable {C : Contract} {Γ Γ' Γf Γ₂ Γ₀ : Ctx} {m : Modality} {σ : State C Γ}
  {κ : Frames C Γ₂ Γ₀} {φ : Fml C Γ₀}

/-- A statement that ends, then the rest. -/
theorem holds_step {s : Stmt C Γ Γ'} {τ : State C Γ'} {ω : Prog C Γ' Γ₂}
    (hs : Stmt.runSt σ s = .ok τ) (h : holds τ (.modal m ω κ φ)) :
    holds σ (.modal m (.cons s ω) κ φ) := by
  rw [holds_modal_iff] at *; rw [Prog.runSt_cons, hs]; exact h

/-- `i = f(e);` by the total specification of `f`, at a state: where `requires` holds, the rest
from every storage and result that `ensures` and the frame allow. Where it fails, `f` reverts,
which the box accepts. -/
theorem holds_call_total {f : Name} {x y z : Var} {Δ : Ctx} {res : Option (Idx Δ (.val .uint))} {e : Val C Γ .uint} {i : Idx Γ (.val .uint)}
    {body : Prog C [.val .uint, .val .uint] Γf} {req : Fml C [.val .uint]}
    {ens frame : Fml C [.val .uint, .oldNet, .old, .val .uint]} {ω : Prog C Γ Γ₂} {a : Word}
    (hs : TotalSpec (.val .uint z res) body req ens frame) (ha : e.evalT σ = .ok a)
    (hq : m = .diamond → holds (σ.withEnv (Δ := [.val .uint]) (a, ())) req)
    (k : holds (σ.withEnv (Δ := [.val .uint]) (a, ())) req → ∀ st nt sb, ∀ r : Word,
      holds (((σ.withEnv (Δ := [.val .uint]) (a, ())).snap.havoc st nt sb).push (t := .val .uint) r)
        (.and ens frame) → holds ((σ.havoc st nt sb).setLocal i r) (.modal m ω κ φ))
    (hμ : Prog.within .nonpayable body = true := by rfl)
    (hw : writesRets 1 body = true := by rfl) :
    holds σ (.modal m (.cons (.call f (.snoc .nil .uint x e) (.val .uint y (some i)) body) ω)
      κ φ) := by
  rw [holds_modal_iff, Prog.runSt_cons]
  show m.afterRunTR _ ((((TRun.call (ps := [.val .uint]) (rs := [.val .uint]) _ _
    body.ext body.runR σ).map (·.st)).bind _).bind _)
  have hargs : (Args.snoc .nil .uint x e).evalT σ = .ok (a, ()) := by
    show (e.evalT σ >>= _) = _; rw [ha]; rfl
  rw [TRun.call_eq, hargs, ok_bind, TRun.callFrom_eq]
  let τ := σ.withEnv (Δ := [.val .uint]) (a, ())
  show m.afterRunTR _ (((Except.map _ (Except.map _
    (body.runR (τ.push (t := .val .uint) (PrimTy.dflt .uint))))).bind _).bind _)
  by_cases hr : holds τ req
  · have hn := hs.normal _ hr
    have hf := fun o => Prog.run_frame (σ := τ.push (t := .val .uint) (PrimTy.dflt .uint))
      (o := o) body hμ 0
    revert hn hf
    show Modality.diamond.afterRunTR _ (Except.map _ (body.runR (τ.push _))) → _ → _
    cases hB : body.runR (τ.push (t := .val .uint) (PrimTy.dflt .uint)) with
    | error e' =>
      intro hn _
      obtain rfl : e' = .exhausted := hn.1
      exact ⟨by cases m <;> first | trivial | rfl, nofun⟩
    | ok o =>
      intro hn hf
      obtain ⟨hg, hag⟩ := hf o hB
      obtain ⟨⟨st, H', heap, env, net, sb, tx⟩, ext⟩ := o
      obtain ⟨hH, hheap, -, htx, -⟩ := hg
      dsimp only [State.push, State.withEnv, τ] at hH hheap htx hag
      subst hH; cases hheap
      have hps : (TEnv.drop body.ext env).2 = (a, ()) :=
        TLocAgree.drop_eq (ρ := [.val .uint]) (ps := [.val .uint]) (H := σ.H) (C := C)
          (e := (PrimTy.dflt .uint, (a, ()))) hag hw
      have h₁ : (State.drop body.ext ⟨st, σ.H, σ.heap, env, net, sb, tx⟩).withOlds [.val .uint]
          σ.net σ.storage = (τ.snap.havoc st net sb).push (t := .val .uint)
            (TEnv.drop body.ext env).1 := by
        refine State.ext' rfl rfl HEq.rfl (heq_of_eq ?_) rfl rfl htx
        show ((TEnv.drop body.ext env).1, TEnv.olds σ.net σ.storage (TEnv.drop body.ext env).2) = _
        rw [hps]; rfl
      have h := k hr st net sb (TEnv.drop body.ext env).1 (h₁ ▸ hn.1)
      have h₂ : (σ.havoc st net sb).setLocal i (TEnv.drop body.ext env).1 =
          (⟨st, σ.H, σ.heap, env, net, sb, tx⟩ : State C Γf).withEnv
            (CallRet.leaveT σ.env (CallRet.val .uint y (some i))
              (TEnv.take [LTy.val .uint] (TEnv.drop body.ext env))) :=
        State.ext' rfl rfl HEq.rfl HEq.rfl rfl rfl htx.symm
      rw [holds_modal_iff, h₂] at h
      dsimp only [TRun.callLeave, bind, Except.bind, Except.map, pure, Except.pure]
      rw [TEnv.wk_self]
      exact h
  · obtain ⟨e', he, h⟩ := hs.revert _ hr
    rw [show body.runR (τ.push (t := .val .uint) (PrimTy.dflt .uint)) = .error e' from he]
    cases m with
    | box => exact ⟨trivial, fun hp => by cases hp; rcases h with h | ⟨_, h⟩ <;> cases h⟩
    | diamond => exact (hr (hq rfl)).elim

end Compose

/-- What buying `n` leaves can be sold: the condition of `sell` after `buy`. -/
theorem SellOk.of_buy {s t : Storage BondingCurve} {n : Word} (h : BuyOk s n.val)
    (hm : Moves s t (readWord s supply + n.val) (readWord s reserve +
      (poolAt s (readWord s supply + n.val) - poolAt s (readWord s supply)))) :
    SellOk t n.val := by
  unfold SellOk FitsAt poolAt
  rw [hm.supply, hm.reserve, hm.slope, hm.price, Int.add_sub_cancel]
  exact ⟨Int.le_add_of_nonneg_left (bounds s supply).1, h.2.1,
    Int.le_add_of_nonneg_left (bounds s reserve).1⟩

/-- At the end of a program its postcondition is read. -/
theorem holds_end {φ : Fml C Γ} (h : holds σ φ) : holds σ (.modal m .nil .nil φ) :=
  (holds_modal_iff ..).2 (by cases m <;> exact ⟨h, nofun⟩)

/-- `uint x = r;` for a state variable `r`. -/
theorem read_step {x : Var} {n : Name} {hn : C.rootType n = some (.prim .uint)} {ω : Prog C _ Γ₂}
    (h : holds (σ.push (t := .val .uint) (word σ.storage (.ofRoot n hn))) (.modal m ω κ φ)) :
    holds σ (.modal m (.cons (.declLocal .uint x (some (.read (.root n hn)))) ω) κ φ) :=
  holds_step ((Stmt.runSt_declLocal ..).trans (congrArg _ (eval_read rfl rfl))) h

section Use
variable {Γ Γ₂ Γ₀ : Ctx} {m : Modality} {σ : State BondingCurve Γ} {κ : Frames BondingCurve Γ₂ Γ₀}
  {φ : Fml BondingCurve Γ₀} {x y : Var} {e : Val BondingCurve Γ .uint} {i : Idx Γ (.val .uint)}
  {ω : Prog BondingCurve Γ Γ₂} {n : Word} {s : Storage BondingCurve}

/-- `i = buy(e);` by `buy_total`. -/
theorem buy_call (hs : σ.storage = s) (hn : e.evalT σ = .ok n) (hq : m = .diamond → BuyOk s n.val)
    (k : let c := poolAt s (readWord s supply + n.val) - poolAt s (readWord s supply)
      BuyOk s n.val → ∀ t nt sb (r : Word), r.val = c →
        Moves s t (readWord s supply + n.val) (readWord s reserve + c) →
        holds ((σ.havoc t nt sb).setLocal i r) (.modal m ω κ φ)) :
    holds σ (.modal m (.cons (.call "buy" (.snoc .nil .uint x e) (.val .uint y (some i)) buyBody)
      ω) κ φ) := by
  subst hs; exact holds_call_total buy_total hn (fun h => (buyReq_iff _).2 (hq h)) fun hr t nt sb r h =>
    have ok := (buyReq_iff _).1 hr
    have h := (buyEns_iff (((σ.withEnv (Δ := [.val .uint]) (n, ())).snap.havoc t nt sb).push
      (t := .val .uint) r) rfl ok).1 h
    k ok t nt sb r h.1 h.2

/-- `i = sell(e);` by `sell_total`. -/
theorem sell_call {body} (hr : Prog.runC body = Prog.runC sellBody) (he : Prog.ext body = Prog.ext sellBody)
    (hμ : Prog.within .nonpayable body = true) (hw : writesRets 1 body = true) (hs : σ.storage = s) (hn : e.evalT σ = .ok n) (hq : m = .diamond → SellOk s n.val)
    (k : let c := poolAt s (readWord s supply) - poolAt s (readWord s supply - n.val)
      SellOk s n.val → ∀ t nt sb (r : Word), r.val = c →
        Moves s t (readWord s supply - n.val) (readWord s reserve - c) →
        holds ((σ.havoc t nt sb).setLocal i r) (.modal m ω κ φ)) :
    holds σ (.modal m (.cons (.call "sell" (.snoc .nil .uint x e) (.val .uint y (some i)) body)
      ω) κ φ) := by
  subst hs; refine holds_call_total (sell_total hr he) hn (hμ := hμ) (hw := hw) (fun h => (sellReq_iff _).2 (hq h)) fun hr t nt sb r h =>
    have ok := (sellReq_iff _).1 hr
    have h := (sellEns_iff (((σ.withEnv (Δ := [.val .uint]) (n, ())).snap.havoc t nt sb).push
      (t := .val .uint) r) rfl ok).1 h
    k ok t nt sb r h.1 h.2

end Use

/-- **The round trip**: the port's `roundTrip_obligation`, by `buy_total` and `sell_total`. -/
theorem roundTrip : Fml.Valid roundTrip_obligation := by
  intro σ n
  refine read_step (read_step (holds_step rfl ?_))
  refine buy_call (s := σ.storage) (n := n) rfl rfl nofun fun ok st nt sb a ha hm => ?_
  refine holds_step rfl ?_
  refine sell_call (m := .box) (s := st) (n := n) rfl rfl rfl rfl rfl rfl nofun
    fun _ t nt' sb' b hb hm' => ?_
  refine read_step (read_step ?_)
  have e₁ : readWord t supply = readWord σ.storage supply := by
    rw [hm'.supply, hm.supply, Int.add_sub_cancel]
  have e₂ : a.val = b.val := by
    rw [ha, hb]; unfold poolAt; rw [hm.supply, hm.slope, hm.price, Int.add_sub_cancel]
  have e₃ : readWord t reserve = readWord σ.storage reserve := by
    rw [hm'.reserve, ← hb, ← e₂, hm.reserve, ← ha, Int.add_sub_cancel]
  exact holds_end ⟨(holds_same .local .local).2 (show readWord t supply = readWord σ.storage supply from e₁),
    (holds_same .local .local).2 (show readWord t reserve = readWord σ.storage reserve from e₃),
    (holds_same .local .local).2 (show a.val = b.val from e₂)⟩

/-- **After a successful `buy(n)`, `sell(n)` returns**, and refunds the cost. -/
theorem sell_after_buy : Fml.Valid (C := BondingCurve)
    dl!{ [ uint a = buy(n); ] ⟨ uint b = sell(n); ⟩ a == b } := by
  intro σ n
  refine holds_step rfl (buy_call (s := σ.storage) (n := n) rfl rfl nofun fun ok st _ _ a ha hm =>
    holds_end (holds_step rfl ?_))
  refine sell_call (m := .diamond) (s := st) (n := n) rfl rfl rfl rfl rfl rfl
    (fun _ => .of_buy ok hm) fun _ t _ _ b hb _ => holds_end ?_
  refine (holds_same .local .local).2 (show a.val = b.val from ?_)
  rw [ha, hb]; unfold poolAt; rw [hm.supply, hm.slope, hm.price, Int.add_sub_cancel]

/-! ## Control: a reserve too small -/

theorem exists_write {C : Contract} (s : Storage C) (n : Name)
    (h : C.rootType n = some (.prim .uint)) (v : Word) :
    ∃ t : Storage C, readWord t (.ofRoot n h) = v.val ∧
      ∀ q : SRef C (.prim .uint), n ≠ q.root → readWord t q = readWord s q :=
  have ⟨t, ht⟩ := Storage.save_of_find (find_word s (p := .ofRoot n h) rfl) (.prim v)
  ⟨t, read_save ht, fun _ hq => SumInvariants.Burnable.root_frame hq ht⟩

/-- **The reserve bound of `sell` is needed**: in a state with slope `0`, price `1e18`, supply `1`
and reserve `0`, one token is at most the supply and the pool balance does not overflow, but the
refund is `1` and `sell(1)` reverts. -/
theorem sell_reserve_needed : ∃ σ : State BondingCurve [.val .uint, .val .uint],
    let n := (TEnv.get (.there .here) σ.env : Word).val
    let s := readWord σ.storage supply
    n ≤ s ∧ FitsAt σ.storage s ∧
      readWord σ.storage reserve < poolAt σ.storage s - poolAt σ.storage (s - n) ∧
      Prog.runC sellBody σ = .error .revert := by
  obtain ⟨t, hp, ht⟩ := exists_write (Storage.init BondingCurve) "initialPrice" rfl
    ⟨1000000000000000000, by decide⟩
  obtain ⟨u, hs, hu⟩ := exists_write t "totalPurchased" rfl ⟨1, by decide⟩
  have ep : readWord u price = 1000000000000000000 :=
    (hu price (by exact (by decide : "totalPurchased" ≠ "initialPrice"))).trans hp
  have em : readWord u slope = 0 := (hu slope (by exact (by decide : "totalPurchased" ≠ "slope"))).trans
    ((ht slope (by exact (by decide : "initialPrice" ≠ "slope"))).trans rfl)
  have er : readWord u reserve = 0 :=
    (hu reserve (by exact (by decide : "totalPurchased" ≠ "reserve"))).trans
      ((ht reserve (by exact (by decide : "initialPrice" ≠ "reserve"))).trans rfl)
  have es : readWord u supply = 1 := hs
  have hc : poolAt u 1 - poolAt u (1 - 1) = 1 := by unfold poolAt; rw [em, ep]; decide
  let σ : State BondingCurve [.val .uint, .val .uint] :=
    { storage := u, H := [], heap := Heap.empty, env := (PrimTy.dflt .uint, (⟨1, by decide⟩, ())) }
  have hr : readWord u reserve < poolAt u (readWord u supply) - poolAt u (readWord u supply - 1) := by
    rw [es, hc, er]; decide
  exact ⟨σ, Int.le_of_eq es.symm, by show FitsAt u (readWord u supply); unfold FitsAt; rw [es, em, ep]; unfold Fits; decide, hr,
    (sell_ends σ).reverts fun h => Int.not_le.2 hr h.2.2⟩

#print axioms roundTrip
end Solidity.Examples.TotalSpecs.BondingCurve
