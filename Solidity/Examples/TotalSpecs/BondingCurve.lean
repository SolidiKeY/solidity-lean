import Solidity.Examples.Benchmark.FixedPoint.BondingCurve
import Solidity.Examples.SumInvariants.Withdrawal
import Solidity.Examples.TotalSpecs.Support

/-!
# Bonding curve: total specifications and the round trip

Of the port `Benchmark/FixedPoint/BondingCurve.lean`, which is unchanged. `pool` is
`getPoolBalance` over the integers with the source's truncations, `Fits` that none of its steps
overflows. `pool_does`, `buy_does` and `sell_does` say when each function returns, and what it then
leaves; where it does not return it reverts. `buy` and `sell` use only `pool_does` of
`getPoolBalance`.

`pool_total`, `buy_total` and `sell_total` follow as total specifications, which speak only of the
parameter, the result and the four state variables. The clause of `Fits` is `fitsF`: clause arithmetic is checked,
so it bounds the supply by a constant, and price and slope by quotients (`fits_iff`).
`sol_symex; sol_close` runs out of heartbeats on `getPoolBalance` with this clause, so the
specifications are proved from the runs.

`roundTrip` proves the port's `roundTrip_obligation`, which `sol_prove` leaves open (the port's
status still says unknown). It composes `buy_total` and `sell_total` (`TotalSpec.call`). Of the
bodies it uses three checks: `Prog.within .nonpayable`, which refuses every write to memory and
every allocation, among other statements, and by which a run keeps the heap and the transaction;
`writesRets`, by which the parameter is not assigned; and that the inlined `sell` has the run
and the locals of `sellBody`. The `getPoolBalance` chains of `buy` and `sell` are never compared: both are `pool`.
Being a box, it says nothing where `buy` reverts. `sell_after_buy`, composed likewise, adds that the
sale cannot fail after a `buy` that returned.
-/
namespace Solidity.Examples.TotalSpecs.BondingCurve
open Solidity.Examples.Benchmark.FixedPoint.BondingCurve
open MappingSum SumInvariants.Withdrawal
open scoped Scoped
local instance : InContract := ⟨BondingCurve⟩

/-! ## The pool balance -/

local notation "wad" => 1000000000000000000

abbrev IsWord (n : Int) : Prop := 0 ≤ n ∧ n < Semantics.uintBound

/-- `getPoolBalance(s)` at slope `m` and initial price `p`, each division truncating. -/
def pool (m p s : Int) : Int :=
  m * (s * s / wad) / wad * wad / 2000000000000000000 + s * p / wad

/-- No step of `pool` leaves the words. The divisions cannot. -/
def Fits (m p s : Int) : Prop :=
  IsWord (s * s) ∧ IsWord (m * (s * s / wad)) ∧ IsWord (m * (s * s / wad) / wad * wad) ∧
  IsWord (s * p) ∧ IsWord (pool m p s)

section Math
variable {m p s t : Int}

/-- **The pool balance is monotone in the supply**, for a slope, price and supply not negative. -/
theorem pool_mono (hm : 0 ≤ m) (hp : 0 ≤ p) (hs : 0 ≤ s) (h : s ≤ t) : pool m p s ≤ pool m p t := by
  have h₁ := Int.mul_le_mul_of_nonneg_left (Int.ediv_le_ediv (c := wad) (by decide)
    (Int.mul_le_mul h h hs (Int.le_trans hs h))) hm
  have h₂ := Int.mul_le_mul_of_nonneg_right h hp
  unfold pool; omega

/-- A smaller supply fits where a larger one does, if slope, price and supply are not negative. -/
theorem Fits.mono (hm : 0 ≤ m) (hp : 0 ≤ p) (hs : 0 ≤ s) (h : s ≤ t) (hf : Fits m p t) :
    Fits m p s := by
  have h₀ := Int.mul_le_mul h h hs (Int.le_trans hs h)
  have h₁ := Int.mul_le_mul_of_nonneg_left (Int.ediv_le_ediv (c := wad) (by decide) h₀) hm
  have h₂ := Int.mul_le_mul_of_nonneg_right h hp
  have h₃ := Int.mul_nonneg hs hs
  have h₄ := Int.mul_nonneg hm (Int.ediv_nonneg h₃ (by decide : (0 : Int) ≤ wad))
  have h₅ := Int.mul_nonneg hs hp
  unfold Fits IsWord pool at *; omega

/-- What the supply between `s` and `t` costs is a word if `t` fits, and slope, price and `s` are not
negative. -/
theorem Fits.cost (hm : 0 ≤ m) (hp : 0 ≤ p) (hs : 0 ≤ s) (h : s ≤ t) (hf : Fits m p t) :
    IsWord (pool m p t - pool m p s) := by
  have h₁ := pool_mono hm hp hs h
  have h₂ := (hf.mono hm hp hs h).2.2.2.2
  have h₃ := hf.2.2.2.2
  unfold IsWord at *; omega

end Math

/-! ## Checked arithmetic, in a run and in a clause -/
section General
variable {C : Contract} {Γ Δ Γf : Ctx} {σ : State C Γ} {b P Q : Prop} {v w x y : Int}
  {r r' : TRes Word}

/-- `r` is a word of value `v` exactly if `b`, and otherwise a revert. -/
def Evals (r : TRes Word) (b : Prop) (v : Int) : Prop :=
  match r with | .ok x => b ∧ x.val = v | .error e => ¬ b ∧ e = .revert

/-- `r op r'` as the source checks it. -/
abbrev opR (op : BinOp) (r r' : TRes Word) : TRes Word :=
  r >>= fun x => r' >>= fun y => TRes.ofOpt (compoundT op .uint x.val y.val)

theorem Evals.ofInt {n : Int} : Evals (TRes.ofOpt (PrimTy.uint.ofInt? n)) (IsWord n) n := by
  show Evals (TRes.ofOpt (if h : PrimTy.uint.inRange n = true then
    some (⟨n, h⟩ : Word) else none)) _ _
  split
  · exact ⟨of_decide_eq_true ‹_›, rfl⟩
  · exact ⟨fun h => ‹¬ _› (decide_eq_true h), rfl⟩
theorem Evals.congr (h : Evals r P v) (hb : P ↔ Q) (hv : v = w) : Evals r Q w := by
  rwa [← hv, ← propext hb]
theorem Evals.cases (h : Evals r b v) :
    (b ∧ ∃ x : Word, x.val = v ∧ r = .ok x) ∨ (¬ b ∧ r = .error .revert) := by
  unfold Evals at h; split at h
  · exact .inl ⟨h.1, _, h.2, rfl⟩
  · exact .inr ⟨h.1, by rw [h.2]⟩
theorem Evals.app {op : BinOp} {R : Prop} {z : Int} (hx : Evals r P v) (hy : Evals r' Q w)
    (h : IsWord v → Evals (TRes.ofOpt (compoundT op .uint v w)) R z) :
    Evals (opR op r r') (P ∧ Q ∧ R) z := by
  obtain ⟨hp, x, rfl, rfl⟩ | ⟨hp, rfl⟩ := hx.cases
  · obtain ⟨hq, y, rfl, rfl⟩ | ⟨hq, rfl⟩ := hy.cases
    · exact (h (word_bounds x)).congr ⟨fun h => ⟨hp, hq, h⟩, (·.2.2)⟩ rfl
    · exact ⟨(hq ·.2.1), rfl⟩
  · exact ⟨(hp ·.1), rfl⟩
theorem Evals.add (hx : Evals r P v) (hy : Evals r' Q w) :
    Evals (opR .add r r') (P ∧ Q ∧ IsWord (v + w)) (v + w) := hx.app hy fun _ => .ofInt
theorem Evals.sub (hx : Evals r P v) (hy : Evals r' Q w) :
    Evals (opR .sub r r') (P ∧ Q ∧ IsWord (v - w)) (v - w) := hx.app hy fun _ => .ofInt
theorem Evals.mul (hx : Evals r P v) (hy : Evals r' Q w) :
    Evals (opR .mul r r') (P ∧ Q ∧ IsWord (v * w)) (v * w) := hx.app hy fun _ => .ofInt
/-- Division by a word that is not zero returns, truncating, exactly if both operands do. -/
theorem Evals.div (hx : Evals r P v) (hy : Evals r' Q w) (hw : 0 < w) :
    Evals (opR .div r r') (P ∧ Q ∧ True) (v / w) := hx.app hy fun hv => by
  show Evals (TRes.ofOpt ((if w = 0 then none else some (Int.tdiv v w)).bind _)) _ _
  rw [if_neg (by omega), Int.tdiv_eq_ediv_of_nonneg hv.1]
  exact Evals.ofInt.congr (iff_true_intro ⟨Int.ediv_nonneg hv.1 (Int.le_of_lt hw),
    Int.lt_of_le_of_lt (Int.ediv_le_self w hv.1) hv.2⟩) rfl
theorem Evals.lit {n : Int} {h} : Evals (.ok ⟨n, h⟩) True n := ⟨trivial, rfl⟩
theorem Evals.local {i : Idx Γ (.val .uint)} :
    Evals (.ok (TEnv.get i σ.env)) True (TEnv.get i σ.env : Word).val := ⟨trivial, rfl⟩
theorem Evals.root {n : Name} {h : C.rootType n = some (.prim .uint)} :
    Evals ((Val.read (.root n h)).evalT σ) True (readWord σ.storage (.ofRoot n h)) := by
  rw [eval_read (p := .ofRoot n h) rfl rfl]; exact ⟨trivial, rfl⟩

/-- `pool`, as a run and a clause compute it. -/
abbrev poolR (m p s : TRes Word) : TRes Word :=
  let c := .ok ⟨wad, by decide⟩
  opR .add (opR .div (opR .mul (opR .div (opR .mul m (opR .div (opR .mul s s) c)) c) c)
    (.ok ⟨2000000000000000000, by decide⟩)) (opR .div (opR .mul s p) c)
/-- It returns exactly if every step is a word. -/
theorem Evals.pool {m p s : TRes Word} (hm : Evals m True x) (hp : Evals p True y)
    (hs : Evals s True v) : Evals (poolR m p s) (Fits x y v) (pool x y v) :=
  have d : (0 : Int) < wad := by decide
  .congr (.add (.div (.mul (.div (.mul hm (.div (.mul hs hs) .lit d)) .lit d) .lit) .lit
    (by decide)) (.div (.mul hs hp) .lit d)) (by simp only [Fits, IsWord, pool.eq_def,
      true_and, and_true, and_assoc]) rfl

/-! ## Reading a run -/
variable {R : State C Δ → Prop}

/-- `uint x = e;`, then `next`. -/
theorem declStep {e : Val C Γ .uint} {next : TStep C (.val .uint :: Γ) Δ}
    (he : Evals (e.evalT σ) P v) (hb : b → P)
    (h : P → ∀ r : Word, r.val = v → Ends (σ.push (t := .val .uint) r) next b R) :
    Ends σ (TRun.seq (TRun.declLocal .uint (some e)) next) b R := by
  obtain ⟨hp, r, hr, e⟩ | ⟨hp, e⟩ := he.cases
  · refine .seq (o := ⟨_, List.prefix_refl _⟩) ?_ (h hp r hr)
    show (_ >>= _) = _; rw [e]; rfl
  · refine .stop ?_ (hp ∘ hb)
    show (_ >>= _) = _; rw [e]; rfl
/-- `i = e;`, then `next`. -/
theorem localStep {i : Idx Γ (.val .uint)} {e : Val C Γ .uint} {next : TStep C Γ Δ}
    (he : Evals (e.evalT σ) P v) (hb : b → P)
    (h : P → ∀ r : Word, r.val = v → Ends (σ.setLocal i r) next b R) :
    Ends σ (TRun.seq (TRun.assignLocal i e) next) b R := by
  obtain ⟨hp, r, hr, e⟩ | ⟨hp, e⟩ := he.cases
  · refine .seq (o := ⟨σ.setLocal i r, List.prefix_refl _⟩) ?_ (h hp r hr)
    show (_ >>= _) = _; rw [e]; rfl
  · refine .stop ?_ (hp ∘ hb)
    show (_ >>= _) = _; rw [e]; rfl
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
  obtain ⟨hp, x, hx, hr⟩ | ⟨hp, hr⟩ := he.cases
  · obtain ⟨t, ht⟩ := Storage.save_of_find hf (.prim x)
    refine .seq (o := ⟨σ.withStorage t, List.prefix_refl _⟩) ?_ (k hp t ((read_save ht).trans hx)
      fun q hq => SumInvariants.Burnable.root_frame hq ht)
    rw [run, hr, ok_bind, ht]; rfl
  · exact .stop (by rw [run, hr]; rfl) (hp ∘ hb)

variable {E : Ext [.val .uint, .val .uint] Γf} {B : TStep C [.val .uint, .val .uint] Γf}
  {ok : Storage C → Int → Prop} {G : Storage C → Int → Storage C → Int → Prop}

/-- What a function body `B` of one `uint` parameter and one `uint` result does in every state: from
the storage `s` and the argument `n` it returns exactly if `ok s n`, and otherwise reverts. It then
leaves a storage `t` and a result `r` with `G s n t r`, and all else as it was. -/
def Does (E : Ext [.val .uint, .val .uint] Γf) (B : TStep C [.val .uint, .val .uint] Γf)
    (ok : Storage C → Int → Prop) (G : Storage C → Int → Storage C → Int → Prop) : Prop :=
  ∀ σ : State C [.val .uint], let n := (TEnv.get .here σ.env : Word).val
    Ends (σ.push (t := .val .uint) (PrimTy.dflt .uint)) B (ok σ.storage n) fun o =>
      ∃ t, ∃ r : Word, G σ.storage n t r.val ∧
        o.drop E = (σ.withStorage t).push (t := .val .uint) r

/-- `i = f(e);`, then `next`, by what the body of `f` does. -/
theorem Does.call (hd : Does E B ok G) {e : Val C Γ .uint} {x y : Var} {i : Idx Γ (.val .uint)}
    {next : TStep C Γ Δ} (he : Evals (e.evalT σ) P v) (hb : b → P ∧ ok σ.storage v)
    (h : P → ok σ.storage v → ∀ t (r : Word), G σ.storage v t r.val →
      Ends ((σ.withStorage t).setLocal i r) next b R) :
    Ends σ (TRun.seq (TRun.call (.snoc .nil .uint x e) (.val .uint y (some i)) E B) next) b R := by
  have hargs : (Args.snoc .nil .uint x e).evalT σ = e.evalT σ >>= fun a => .ok (a, ()) := rfl
  obtain ⟨hp, a, rfl, ha⟩ | ⟨hp, ha⟩ := he.cases
  · have run := (TRun.call_eq (.snoc .nil .uint x e) (.val .uint y (some i)) E B σ).trans
      ((congrArg (· >>= _) (hargs.trans (by rw [ha]; rfl))).trans
        ((ok_bind (a, ()) _).trans (TRun.callFrom_eq ..)))
    have hB := hd (σ.withEnv (Δ := [.val .uint]) (a, ()))
    unfold SumInvariants.Withdrawal.Ends at hB; split at hB <;> rename_i o hr
    · obtain ⟨hok, t, r, hG, ho⟩ := hB
      refine .seq (o := ⟨(σ.withStorage t).setLocal i r, List.prefix_refl _⟩)
        (run.trans ((congrArg (Except.map _) hr).trans ?_)) (h hp hok t r hG)
      obtain ⟨⟨t', H, heap, env, net, sb, tx⟩, ext⟩ := o
      change State.mk t' H heap (TEnv.drop E env) net sb tx =
        State.mk t σ.H σ.heap
          (show TEnv C σ.H [.val .uint, .val .uint] from (r, (a, ()))) σ.net σ.selfBalance σ.tx at ho
      injection ho with h₁ h₂ h₃ h₄ h₅ h₆ h₇
      subst h₁ h₂ h₅ h₆ h₇; cases h₃
      show Except.ok (Out.mk (State.mk _ _ _ (TEnv.set i (TEnv.drop E env).1
        (TEnv.wk _ Γ σ.env)) _ _ _) _) = _
      rw [h₄, TEnv.wk_self]; rfl
    · exact .stop (run.trans ((congrArg (Except.map _) hr).trans (by rw [hB.2]; rfl)))
        fun h => hB.1 (hb h).2
  · exact .stop ((TRun.call_eq ..).trans (by rw [hargs, ha]; rfl)) fun h => hp (hb h).1

end General

/-! ## The three functions, in every state -/

abbrev slope : SRef BondingCurve (.prim .uint) := .ofRoot "slope" rfl
abbrev price : SRef BondingCurve (.prim .uint) := .ofRoot "initialPrice" rfl
abbrev supply : SRef BondingCurve (.prim .uint) := .ofRoot "totalPurchased" rfl
abbrev reserve : SRef BondingCurve (.prim .uint) := .ofRoot "reserve" rfl

def poolCall : Fml BondingCurve [] := dl!{ [ getPoolBalance(s); ] true }
def buyCall : Fml BondingCurve [] := dl!{ [ buy(n); ] true }
def sellCall : Fml BondingCurve [] := dl!{ [ sell(n); ] true }
def poolBody := call_part% 2 poolCall
def buyBody := call_part% 2 buyCall
def sellBody := call_part% 2 sellCall

section Runs
variable {s t : Storage BondingCurve} {n : Int}

/-- The pool balance and its overflow condition at the storage `s`. -/
abbrev poolAt (s : Storage BondingCurve) (n : Int) : Int :=
  pool (readWord s slope) (readWord s price) n
abbrev FitsAt (s : Storage BondingCurve) (n : Int) : Prop :=
  Fits (readWord s slope) (readWord s price) n

/-- `getPoolBalance(n)` returns `pool`, exactly where no step overflows. -/
theorem pool_does : Does (Prog.ext poolBody) (Prog.runC poolBody) FitsAt
    fun s n t r => t = s ∧ r = poolAt s n := fun _ =>
  localStep (.pool .root .root .local) id fun hf r hr => .nil hf ⟨_, r, ⟨rfl, hr⟩, rfl⟩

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

/-- The common end of `buy` and `sell`, after both calls of `getPoolBalance`:
`uint x = hi - lo; totalPurchased op= n; reserve op= x; return x;`. -/
theorem trade_end {op : BinOp} {f : Int → Int → Int} {h h' ha hq ha' hq' x} {b : Prop} {c : Int}
    (hf : ∀ x y, compoundT op .uint x y = PrimTy.uint.ofInt? (f x y))
    (σ : State BondingCurve [.val .uint, .val .uint, .val .uint, .val .uint])
    {Q : State BondingCurve [.val .uint, .val .uint, .val .uint, .val .uint, .val .uint] → Prop}
    (hc : (TEnv.get .here σ.env : Word).val - (TEnv.get (.there .here) σ.env : Word).val = c)
    (hw : IsWord c) :
    let a := f (readWord σ.storage supply) (TEnv.get (.there (.there (.there .here))) σ.env : Word).val
    let r := f (readWord σ.storage reserve) c
    (b ↔ IsWord a ∧ IsWord r) → (∀ t (x : Word), x.val = c → Moves σ.storage t a r →
      Q (((σ.push (t := .val .uint) x).withStorage t).setLocal (.there (.there (.there .here))) x)) →
    Ends σ (Prog.runC (.cons (.declLocal .uint x (some (.binop .sub h h' (.simple (.local .here))
        (.simple (.local (.there .here))))))
      (.cons (.opAssign op ha hq (.root "totalPurchased" rfl)
        (.simple (.local (.there (.there (.there (.there .here)))))))
      (.cons (.opAssign op ha' hq' (.root "reserve" rfl) (.simple (.local .here)))
      (.cons (.assignLocal (.there (.there (.there .here))) (.simple (.local .here))) .nil))))) b Q := by
  intro a r hb k
  have ev : ∀ u v, Evals (TRes.ofOpt (compoundT op .uint u v)) (IsWord (f u v)) (f u v) :=
    fun u v => by rw [hf]; exact .ofInt
  refine declStep (.sub .local .local) (fun _ => ⟨trivial, trivial, hc ▸ hw⟩) fun _ x hx => ?_
  replace hx := hx.trans hc
  refine opStep (ev _ _) (fun h => (hb.1 h).1) fun h₁ t ht ft => ?_
  have e : f (readWord t reserve) x.val = r := congr (congrArg f
    (ft reserve (by exact (by decide : "totalPurchased" ≠ "reserve")))) hx
  refine opStep ((ev _ _).congr (Iff.of_eq (congrArg IsWord e)) e) (fun h => (hb.1 h).2)
    fun h₂ u hu fu => localStep .local (fun _ => trivial) fun _ y hy => ?_
  cases Subtype.ext hy
  refine .nil (hb.2 ⟨h₁, h₂⟩) (k u x hx ⟨?_, hu, ?_, ?_⟩)
  · exact (fu supply (by exact (by decide : "reserve" ≠ "totalPurchased"))).trans ht
  · exact (fu slope (by exact (by decide : "reserve" ≠ "slope"))).trans
      (ft slope (by exact (by decide : "totalPurchased" ≠ "slope")))
  · exact (fu price (by exact (by decide : "reserve" ≠ "initialPrice"))).trans
      (ft price (by exact (by decide : "totalPurchased" ≠ "initialPrice")))

/-- **`buy(n)`** returns exactly if `BuyOk`. The cost is the pool balance at the new supply less that
at the old one. -/
theorem buy_does : Does (Prog.ext buyBody) (Prog.runC buyBody) BuyOk fun s n t r =>
    let c := poolAt s (readWord s supply + n) - poolAt s (readWord s supply)
    r = c ∧ Moves s t (readWord s supply + n) (readWord s reserve + c) := by
  intro σ n
  have hs := bounds σ.storage supply
  have hm := (bounds σ.storage slope).1
  have hp := (bounds σ.storage price).1
  have hle := Int.le_add_of_nonneg_right (a := readWord σ.storage supply)
    (word_bounds (TEnv.get .here σ.env : Word)).1
  refine .seq (o := ⟨_, List.prefix_refl _⟩) rfl (pool_does.call (i := .here) .root
    (fun h => ⟨trivial, h.2.1.mono hm hp hs.1 hle⟩) fun _ _ t₁ c₁ h₁ => ?_)
  obtain ⟨rfl, hc₁⟩ := h₁
  refine .seq (o := ⟨_, List.prefix_refl _⟩) rfl (pool_does.call (i := .here) (.add .root .local)
    (fun h => ⟨⟨trivial, trivial, Int.le_trans hs.1 hle, h.1⟩, h.2.1⟩) fun hb hf t₂ c₂ h₂ => ?_)
  obtain ⟨rfl, hc₂⟩ := h₂
  have hw := hf.cost hm hp hs.1 hle
  exact trade_end (f := (· + ·)) (fun _ _ => rfl) _
    (by exact congr (congrArg HSub.hSub hc₂) hc₁) hw
    ⟨fun h => ⟨hb.2.2, Int.add_nonneg (bounds σ.storage reserve).1 hw.1, h.2.2⟩,
      fun h => ⟨h.1.2, hf, h.2.2⟩⟩ fun t r hr hm => ⟨t, r, ⟨hr, hm⟩, rfl⟩

/-- **`sell(n)`** returns exactly if `SellOk`. The refund is the pool balance at the old supply less
that at the new one. -/
theorem sell_does : Does (Prog.ext sellBody) (Prog.runC sellBody) SellOk fun s n t r =>
    let c := poolAt s (readWord s supply) - poolAt s (readWord s supply - n)
    r = c ∧ Moves s t (readWord s supply - n) (readWord s reserve - c) := by
  intro σ n
  have hs := bounds σ.storage supply
  have hr := bounds σ.storage reserve
  have hm := (bounds σ.storage slope).1
  have hp := (bounds σ.storage price).1
  have hle := Int.sub_le_self (readWord σ.storage supply)
    (word_bounds (TEnv.get .here σ.env : Word)).1
  refine .seq (o := ⟨_, List.prefix_refl _⟩) rfl (pool_does.call (i := .here) (.sub .root .local)
    (fun h => ⟨⟨trivial, trivial, Int.sub_nonneg_of_le h.1, Int.lt_of_le_of_lt hle hs.2⟩,
      h.2.1.mono hm hp (Int.sub_nonneg_of_le h.1) hle⟩) fun hb _ t₁ c₁ h₁ => ?_)
  obtain ⟨rfl, hc₁⟩ := h₁
  refine .seq (o := ⟨_, List.prefix_refl _⟩) rfl (pool_does.call (i := .here) .root
    (fun h => ⟨trivial, h.2.1⟩) fun _ hf t₂ c₂ h₂ => ?_)
  obtain ⟨rfl, hc₂⟩ := h₂
  have hw := hf.cost hm hp hb.2.2.1 hle
  exact trade_end (f := (· - ·)) (fun _ _ => rfl) _
    (by exact congr (congrArg HSub.hSub hc₂) hc₁) hw
    ⟨fun h => ⟨hb.2.2, Int.sub_nonneg_of_le h.2.2, Int.lt_of_le_of_lt (Int.sub_le_self _ hw.1) hr.2⟩,
      fun h => ⟨Int.le_of_sub_nonneg h.1.1, hf, Int.le_of_sub_nonneg h.2.1⟩⟩
    fun t r hr hm => ⟨t, r, ⟨hr, hm⟩, rfl⟩

/-- What buying `n` leaves can be sold. -/
theorem SellOk.of_buy (h : BuyOk s n)
    (hm : Moves s t (readWord s supply + n) (readWord s reserve +
      (poolAt s (readWord s supply + n) - poolAt s (readWord s supply)))) : SellOk t n := by
  unfold SellOk FitsAt poolAt
  rw [hm.supply, hm.reserve, hm.slope, hm.price, Int.add_sub_cancel]
  exact ⟨Int.le_add_of_nonneg_left (bounds s supply).1, h.2.1,
    Int.le_add_of_nonneg_left (bounds s reserve).1⟩

/-- The refund of what was just bought is its cost. -/
theorem refund_eq {r : Int} (h : Moves s t (readWord s supply + n) r) :
    poolAt s (readWord s supply + n) - poolAt s (readWord s supply) =
      poolAt t (readWord t supply) - poolAt t (readWord t supply - n) := by
  unfold poolAt; rw [h.supply, h.slope, h.price, Int.add_sub_cancel]

/-! ## Control: a reserve too small -/

theorem exists_write (s : Storage BondingCurve) (n : Name)
    (h : BondingCurve.rootType n = some (.prim .uint)) (v : Word) :
    ∃ t, readWord t (.ofRoot n h) = v.val ∧
      ∀ q : SRef BondingCurve (.prim .uint), n ≠ q.root → readWord t q = readWord s q :=
  have ⟨t, ht⟩ := Storage.save_of_find (find_word s (p := .ofRoot n h) rfl) (.prim v)
  ⟨t, read_save ht, fun _ hq => SumInvariants.Burnable.root_frame hq ht⟩

/-- **The reserve bound of `sell` is needed**: in some typed state `n` is at most the supply, whose pool
balance does not overflow, but the refund exceeds the reserve and `sell(n)` reverts. The proof takes
slope `0`, price `1e18`, supply `1`, reserve `0` and `n = 1`. No function of the contract sets the price. -/
theorem sell_reserve_needed : ∃ σ : State BondingCurve [.val .uint],
    let n := (TEnv.get .here σ.env : Word).val
    let s := readWord σ.storage supply
    n ≤ s ∧ FitsAt σ.storage s ∧
      readWord σ.storage reserve < poolAt σ.storage s - poolAt σ.storage (s - n) ∧
      Prog.runC sellBody (σ.push (t := .val .uint) (PrimTy.dflt .uint)) = .error .revert := by
  obtain ⟨t, hp, ht⟩ := exists_write (Storage.init BondingCurve) "initialPrice" rfl
    ⟨wad, by decide⟩
  obtain ⟨u, hs, hu⟩ := exists_write t "totalPurchased" rfl ⟨1, by decide⟩
  have es : readWord u supply = 1 := hs
  have ep : readWord u price = wad :=
    (hu price (by exact (by decide : "totalPurchased" ≠ "initialPrice"))).trans hp
  have em : readWord u slope = 0 := (hu slope (by exact (by decide : "totalPurchased" ≠ "slope"))).trans
    ((ht slope (by exact (by decide : "initialPrice" ≠ "slope"))).trans rfl)
  have er : readWord u reserve = 0 :=
    (hu reserve (by exact (by decide : "totalPurchased" ≠ "reserve"))).trans
      ((ht reserve (by exact (by decide : "initialPrice" ≠ "reserve"))).trans rfl)
  let σ : State BondingCurve [.val .uint] :=
    { storage := u, H := [], heap := Heap.empty, env := (⟨1, by decide⟩, ()) }
  have hr : readWord u reserve < poolAt u (readWord u supply) - poolAt u (readWord u supply - 1) := by
    unfold poolAt; rw [es, er, em, ep]; decide
  exact ⟨σ, Int.le_of_eq es.symm, by
    show FitsAt u (readWord u supply); unfold FitsAt; rw [es, em, ep]; unfold Fits; decide, hr,
    (sell_does σ).reverts fun h => Int.not_le.2 hr h.2.2⟩

end Runs

/-! ## The bounds of a clause -/

section Bounds
variable {C : Contract} {Γf : Ctx} {m p s v : Int} {r : TRes Word}

/-- For `0 ≤ a`, `a * b` is below the word bound exactly if `a = 0 ∨ b <= max / a`, which cannot
overflow. That `a * b` is not negative is up to the caller. -/
theorem mul_fits {a b : Int} (ha : 0 ≤ a) : a * b < Semantics.uintBound ↔
    a = 0 ∨ b ≤ (Semantics.uintBound - 1) / a := by
  by_cases h : a = 0
  · subst h; simp [Semantics.uintBound]
  · rw [Int.le_ediv_iff_mul_le (by omega), Int.mul_comm b a]; omega

/-- **`Fits` as a clause can say it**: three bounds, none of which overflows, for
arguments that are not negative. -/
theorem fits_iff (hm : 0 ≤ m) (hp : 0 ≤ p) (hs : 0 ≤ s) : Fits m p s ↔
    s ≤ 340282366920938463463374607431768211455 ∧
    (s = 0 ∨ p ≤ (Semantics.uintBound - 1) / s) ∧
    (s * s / wad = 0 ∨ m ≤ (Semantics.uintBound - 1) / (s * s / wad)) := by
  have hsq := Int.mul_nonneg hs hs
  have hq := Int.ediv_nonneg hsq (by decide : (0 : Int) ≤ wad)
  have hs' : s * s < Semantics.uintBound ↔ s ≤ 340282366920938463463374607431768211455 := by
    unfold Semantics.uintBound; constructor <;> intro h
    · refine Int.not_lt.1 fun h' => ?_
      have := Int.mul_le_mul (Int.add_one_le_of_lt h') (Int.add_one_le_of_lt h') (by decide) hs
      omega
    · have := Int.mul_le_mul h h hs (by decide); omega
  rw [← mul_fits hs, ← mul_fits hq, ← hs', Int.mul_comm _ m]
  have h₁ := Int.mul_nonneg hm hq
  have h₂ := Int.mul_nonneg hs hp
  unfold Fits IsWord pool Semantics.uintBound; omega

theorem Evals.isWord (h : Evals r True v) : IsWord v := by
  obtain ⟨-, x, rfl, -⟩ | ⟨h, -⟩ := h.cases
  · exact word_bounds x
  · exact (h trivial).elim

variable {ok : Storage C → Int → Prop} {G : Storage C → Int → Storage C → Int → Prop}

/-- **The total specification of a function**, from what its body does in every state. -/
theorem Does.total {Γ' : Ctx} {y : Var} {res : Option (Idx Γ' (.val .uint))}
    {body : Prog C [.val .uint, .val .uint] Γf} (hd : Does body.ext body.runC ok G)
    {req : Fml C [.val .uint]} {ens frame : Fml C [.val .uint, .oldNet, .old, .val .uint]}
    (hreq : ∀ σ, holds σ req ↔ ok σ.storage (TEnv.get .here σ.env : Word).val)
    (hens : ∀ (σ : State C [.val .uint]) t (r : Word), let n := (TEnv.get .here σ.env : Word).val
      ok σ.storage n → G σ.storage n t r.val → holds (State.withOlds [.val .uint] σ.net σ.storage
        ((σ.withStorage t).push (t := .val .uint) r)) (.and ens frame)) :
    TotalSpec (.val .uint y res) body req ens frame := by
  constructor <;> intro σ hq
  · obtain ⟨o, ho⟩ := (hd σ).of_steps.iff.2 ((hreq σ).1 hq)
    obtain ⟨t, r, hG, e⟩ := ((hd σ).of_steps.ok ho).2
    rw [show Prog.run ((CallRet.val .uint y res).enterT σ).st body = .ok o from ho]
    refine ⟨?_, nofun⟩
    exact (congrArg (fun τ => holds (State.withOlds [.val .uint] (ps := [.val .uint]) σ.net
      σ.storage τ) (.and ens frame)) e).mpr (hens σ t r ((hreq σ).1 hq) hG)
  · exact ⟨_, (hd σ).of_steps.reverts (hq ∘ (hreq σ).2), .inl rfl⟩

end Bounds

/-! ## The clauses -/
section Clauses
variable {C : Contract} {Γ : Ctx} {σ : State C Γ} {a b m p : Tm C Γ (.val .uint)} {v w x y : Int}

abbrev bin (op : BinOp) (a b : Tm C Γ (.val .uint)) (h : op.accepts .uint = true := by rfl) :=
  Tm.app2 (Op2.binop op h) a b
abbrev num (n : Int) (h : PrimTy.uint.inRange n = true := by rfl) : Tm C Γ (.val .uint) :=
  .app0 (.lit (PrimTy.uint.ofLit n h))
/-- The state variable `n` now, and in the storage before the call. -/
abbrev now (n : Name) (h : C.rootType n = some (.prim .uint) := by rfl) : Tm C Γ (.val .uint) :=
  .app2 .find (.app0 .storage) (.app0 (.root n h))
abbrev old (n : Name) (h : C.rootType n = some (.prim .uint) := by rfl) :
    Tm C [.val .uint, .oldNet, .old, .val .uint] (.val .uint) :=
  .app2 .find (.pvS (.there (.there .here))) (.app0 (.root n h))
local infixl:65 " +ₜ " => bin BinOp.add
local infixl:65 " -ₜ " => bin BinOp.sub
local infixl:70 " *ₜ " => bin BinOp.mul
local infixl:70 " /ₜ " => bin BinOp.div
local notation:50 a:51 " ≤ₜ " b:51 => Fml.eq (bin BinOp.le a b) (Tm.app0 (Op0.lit true))
local notation:30 φ:31 " ∨ₜ " ψ:30 => Fml.not (Fml.and (Fml.not φ) (Fml.not ψ))
local infixr:35 " ∧ₜ " => Fml.and
local infix:50 " =ₜ " => Fml.eq
local notation "maxₜ" => num (Semantics.uintBound - 1)

/-- `pool` as a clause term. -/
abbrev poolTm (m p s : Tm C Γ (.val .uint)) : Tm C Γ (.val .uint) :=
  m *ₜ (s *ₜ s /ₜ num wad) /ₜ num wad *ₜ num wad /ₜ num 2000000000000000000 +ₜ s *ₜ p /ₜ num wad
/-- `Fits` as a clause, by the bounds of `fits_iff`. -/
abbrev fitsF (m p s : Tm C Γ (.val .uint)) : Fml C Γ :=
  s ≤ₜ num 340282366920938463463374607431768211455 ∧ₜ (s =ₜ num 0 ∨ₜ p ≤ₜ maxₜ /ₜ s) ∧ₜ
    (s *ₜ s /ₜ num wad =ₜ num 0 ∨ₜ m ≤ₜ maxₜ /ₜ (s *ₜ s /ₜ num wad))

/-- The clause term `t` is defined at `σ`, with value `v`. -/
abbrev Den (σ : State C Γ) (t : Tm C Γ (.val .uint)) (v : Int) : Prop :=
  Evals (TRes.ofOpt (t.denote σ)) True v

theorem Den.num {n h} : Den σ (num n h) n := ⟨trivial, rfl⟩
theorem Den.local {i : Idx Γ (.val .uint)} : Den σ (.pvV i) (TEnv.get i σ.env : Word).val :=
  ⟨trivial, rfl⟩
theorem Den.root {n : Name} {h : C.rootType n = some (.prim .uint)} {s : Tm C Γ .st}
    {st : Storage C} (hs : s.eval σ = some st) :
    Den σ (.app2 .find s (.app0 (.root n h))) (readWord st (.ofRoot n h)) := by
  have h : (Tm.app2 .find s (.app0 (.root n h))).denote σ = some (word st (.ofRoot n h)) :=
    (Tm.denote_eval σ (.app2 .find s (.app0 (.root n h))) _ (by
      show Op2.eval σ.glob .find (s.eval σ) (some (SRef.ofRoot n h)) = _
      rw [hs]; show (st.find (SRef.ofRoot n h) >>= fun v => some v.view) = _
      rw [find_word _ rfl]; rfl) :)
  unfold Den; rw [h]; exact ⟨trivial, rfl⟩
theorem Den.now {n h} : Den σ (now n h) (readWord σ.storage (.ofRoot n h)) := .root rfl
theorem Den.old {n h} {ρ : State C [.val .uint, .oldNet, .old, .val .uint]} : Den ρ (old n h)
    (readWord (TEnv.get (.there (.there .here)) ρ.env : Storage C) (.ofRoot n h)) := .root rfl
theorem Den.op {op : BinOp} {t : Tm C Γ (.val .uint)} {P : Prop}
    (hv : Evals (opR op (TRes.ofOpt (a.denote σ)) (TRes.ofOpt (b.denote σ))) (True ∧ True ∧ P) v)
    (hp : P) (ht : t.denote σ = (a.denote σ).bind fun x => (b.denote σ).bind fun y =>
      compoundT op .uint x.val y.val) : Den σ t v := by
  unfold Den; rw [ht]; revert hv
  cases a.denote σ <;> cases b.denote σ <;> exact fun hv => hv.congr (by simpa) rfl
theorem Den.add {h} (ha : Den σ a v) (hb : Den σ b w) (hz : IsWord (v + w)) :
    Den σ (bin .add a b h) (v + w) := .op (Evals.add ha hb) hz rfl
theorem Den.sub {h} (ha : Den σ a v) (hb : Den σ b w) (hz : IsWord (v - w)) :
    Den σ (bin .sub a b h) (v - w) := .op (Evals.sub ha hb) hz rfl
theorem Den.mul {h} (ha : Den σ a v) (hb : Den σ b w) (hz : IsWord (v * w)) :
    Den σ (bin .mul a b h) (v * w) := .op (Evals.mul ha hb) hz rfl
theorem Den.div {h} (ha : Den σ a v) (hb : Den σ b w) (hz : 0 < w) :
    Den σ (bin .div a b h) (v / w) := .op (Evals.div ha hb hz) trivial rfl

theorem Den.pool (hm : Den σ m x) (hp : Den σ p y) (ha : Den σ a v) (hf : Fits x y v) :
    Den σ (poolTm m p a) (pool x y v) :=
  have d : (0 : Int) < wad := by decide
  .add (.div (.mul (.div (.mul hm (.div (.mul ha ha hf.1) .num d) hf.2.1) .num d) .num hf.2.2.1)
    .num (by decide)) (.div (.mul ha hp hf.2.2.2.1) .num d) hf.2.2.2.2

theorem Den.word (h : Den σ a v) : ∃ x : Word, a.denote σ = some x ∧ x.val = v := by
  unfold Den Evals at h; cases e : a.denote σ <;> rw [e] at h
  · exact (h.1 trivial).elim
  · exact ⟨_, rfl, h.2⟩
theorem holds_same (ha : Den σ a v) (hb : Den σ b w) : holds σ (a =ₜ b) ↔ v = w := by
  obtain ⟨x, hx, rfl⟩ := ha.word; obtain ⟨y, hy, rfl⟩ := hb.word
  rw [holds_eq, hx, hy, Option.some.injEq]; exact Subtype.ext_iff
theorem holds_le (ha : Den σ a v) (hb : Den σ b w) : holds σ (a ≤ₜ b) ↔ v ≤ w := by
  obtain ⟨x, hx, rfl⟩ := ha.word; obtain ⟨y, hy, rfl⟩ := hb.word
  rw [holds_eq]; show (a.denote σ).bind (fun x => (b.denote σ).bind _) = _ ↔ _
  rw [hx, hy]; show some (decide _) = some true ↔ _; simp

theorem holds_fits (hm : Den σ m x) (hp : Den σ p y) (ha : Den σ a v) :
    holds σ (fitsF m p a) ↔ Fits x y v := by
  have hv := ha.isWord.1
  have bound {b c : Tm C Γ (.val .uint)} {w z} (hb : Den σ b w) (hc : Den σ c z) :
      holds σ (b =ₜ num 0 ∨ₜ c ≤ₜ maxₜ /ₜ b) ↔ w = 0 ∨ z ≤ (Semantics.uintBound - 1) / w := by
    refine Iff.trans (b := holds σ (b =ₜ num 0) ∨ holds σ (c ≤ₜ maxₜ /ₜ b))
      (by show ¬ (¬ _ ∧ ¬ _) ↔ _; exact Classical.not_and_iff_not_or_not.trans (by simp)) ?_
    refine (or_congr_left (holds_same hb .num)).trans ?_
    by_cases h : w = 0
    · simp only [h, true_or]
    · exact or_congr_right (holds_le hc (.div .num hb (by have := hb.isWord.1; omega)))
  rw [fits_iff hm.isWord.1 hp.isWord.1 hv]
  refine (and_congr_left' (holds_le ha .num)).trans (and_congr_right fun h => ?_)
  have hsq := Int.mul_le_mul h h hv (by decide)
  exact and_congr (bound ha hp) (bound (.div (.mul ha ha ⟨Int.mul_nonneg hv hv,
    Int.lt_of_le_of_lt hsq (by decide)⟩) .num (by decide)) hm)

/-! ## The total specifications -/

/-- The locals `ensures` reads: the result, the net and storage before the call, and the parameter. -/
abbrev Frame : Ctx := [.val .uint, .oldNet, .old, .val .uint]
abbrev res : Tm BondingCurve Frame (.val .uint) := .pvV .here
abbrev arg : Tm BondingCurve Frame (.val .uint) := .pvV (.there (.there (.there .here)))
abbrev poolNow (s : Tm BondingCurve [.val .uint] (.val .uint)) := poolTm (now "slope") (now "initialPrice") s
abbrev poolOld (s : Tm BondingCurve Frame (.val .uint)) := poolTm (old "slope") (old "initialPrice") s

/-- `slope` and `initialPrice` keep their values. -/
def pricesKept : Fml BondingCurve Frame :=
  now "slope" =ₜ old "slope" ∧ₜ now "initialPrice" =ₜ old "initialPrice"
/-- `getPoolBalance(s)`: `Fits`, the pool balance, and every state variable keeps its value. -/
def poolReq : Fml BondingCurve [.val .uint] := fitsF (now "slope") (now "initialPrice") (.pvV .here)
def poolEns : Fml BondingCurve Frame := res =ₜ poolOld arg
def allKept : Fml BondingCurve Frame := pricesKept ∧ₜ
  now "totalPurchased" =ₜ old "totalPurchased" ∧ₜ now "reserve" =ₜ old "reserve"
/-- `requires` of `buy(n)`: `BuyOk`. -/
def buyReq : Fml BondingCurve [.val .uint] :=
  let n := .pvV .here; let s := now "totalPurchased"
  n ≤ₜ maxₜ -ₜ s ∧ₜ fitsF (now "slope") (now "initialPrice") (s +ₜ n) ∧ₜ
    now "reserve" ≤ₜ maxₜ -ₜ (poolNow (s +ₜ n) -ₜ poolNow s)
/-- `requires` of `sell(n)`: `SellOk`. -/
def sellReq : Fml BondingCurve [.val .uint] :=
  let n := .pvV .here; let s := now "totalPurchased"
  n ≤ₜ s ∧ₜ fitsF (now "slope") (now "initialPrice") s ∧ₜ
    poolNow s -ₜ poolNow (s -ₜ n) ≤ₜ now "reserve"
/-- `ensures`: the result is the pool balance at `hi` less that at `lo`, the new supply `s` and the
new reserve `r`. -/
def tradeEns (hi lo s r : Tm BondingCurve Frame (.val .uint)) : Fml BondingCurve Frame :=
  res =ₜ poolOld hi -ₜ poolOld lo ∧ₜ now "totalPurchased" =ₜ s ∧ₜ now "reserve" =ₜ r
def buyEns := let s := old "totalPurchased"; tradeEns (s +ₜ arg) s (s +ₜ arg) (old "reserve" +ₜ res)
def sellEns := let s := old "totalPurchased"; tradeEns s (s -ₜ arg) (s -ₜ arg) (old "reserve" -ₜ res)

theorem tradeEns_iff {hi lo s r} {ρ : State BondingCurve Frame} {x y a c : Int}
    (hx : Den ρ hi x) (hy : Den ρ lo y) (hle : y ≤ x) (hs : Den ρ s a) :
    let so : Storage BondingCurve := TEnv.get (.there (.there .here)) ρ.env
    let v := (TEnv.get .here ρ.env : Word).val
    FitsAt so x → (v = poolAt so x - poolAt so y → Den ρ r c) →
    (holds ρ (tradeEns hi lo s r ∧ₜ pricesKept) ↔
      v = poolAt so x - poolAt so y ∧ Moves so ρ.storage a c) := by
  intro so v hf hc
  have m₀ := (bounds so slope).1
  have p₀ := (bounds so price).1
  have h₁ := holds_same (.local (σ := ρ) (i := .here)) (.sub (h := rfl) (.pool .old .old hx hf)
    (.pool .old .old hy (hf.mono m₀ p₀ hy.isWord.1 hle)) (hf.cost m₀ p₀ hy.isWord.1 hle))
  constructor
  · intro ⟨⟨hr, hS, hR⟩, hm, hp⟩
    exact ⟨h₁.1 hr, (holds_same .now hs).1 hS, (holds_same .now (hc (h₁.1 hr))).1 hR,
      (holds_same .now .old).1 hm, (holds_same .now .old).1 hp⟩
  · intro ⟨hr, h⟩
    exact ⟨⟨h₁.2 hr, (holds_same .now hs).2 h.supply, (holds_same .now (hc hr)).2 h.reserve⟩,
      (holds_same .now .old).2 h.slope, (holds_same .now .old).2 h.price⟩

/-- `ensures` and frame of `buy`, at the end `ρ` of a call that could run. -/
theorem buyEns_iff (ρ : State BondingCurve Frame) :
    let s : Storage BondingCurve := TEnv.get (.there (.there .here)) ρ.env
    let n := (TEnv.get (.there (.there (.there .here))) ρ.env : Word).val
    let c := poolAt s (readWord s supply + n) - poolAt s (readWord s supply)
    BuyOk s n → (holds ρ (buyEns ∧ₜ pricesKept) ↔ (TEnv.get .here ρ.env : Word).val = c ∧
      Moves s ρ.storage (readWord s supply + n) (readWord s reserve + c)) := by
  intro s n c ok
  have hn := (word_bounds (TEnv.get (.there (.there (.there .here))) ρ.env : Word)).1
  have hs := (bounds s supply).1
  have hle := Int.le_add_of_nonneg_right (a := readWord s supply) hn
  have hc := ok.2.1.cost (bounds s slope).1 (bounds s price).1 hs hle
  have hS : Den ρ (old "totalPurchased" +ₜ arg) (readWord s supply + n) :=
    .add .old .local ⟨Int.add_nonneg hs hn, ok.1⟩
  exact tradeEns_iff hS .old hle hS ok.2.1 fun h =>
    (show readWord s reserve + _ = _ from congrArg _ h) ▸ .add .old .local
      ((congrArg (fun v => IsWord (readWord s reserve + v)) h).mpr
        ⟨Int.add_nonneg (bounds s reserve).1 hc.1, ok.2.2⟩)

/-- `ensures` and frame of `sell`, at the end `ρ` of a call that could run. -/
theorem sellEns_iff (ρ : State BondingCurve Frame) :
    let s : Storage BondingCurve := TEnv.get (.there (.there .here)) ρ.env
    let n := (TEnv.get (.there (.there (.there .here))) ρ.env : Word).val
    let c := poolAt s (readWord s supply) - poolAt s (readWord s supply - n)
    SellOk s n → (holds ρ (sellEns ∧ₜ pricesKept) ↔ (TEnv.get .here ρ.env : Word).val = c ∧
      Moves s ρ.storage (readWord s supply - n) (readWord s reserve - c)) := by
  intro s n c ok
  have hn := (word_bounds (TEnv.get (.there (.there (.there .here))) ρ.env : Word)).1
  have hle := Int.sub_le_self (readWord s supply) hn
  have h₀ := Int.sub_nonneg_of_le ok.1
  have hc := ok.2.1.cost (bounds s slope).1 (bounds s price).1 h₀ hle
  have hS : Den ρ (old "totalPurchased" -ₜ arg) (readWord s supply - n) :=
    .sub .old .local ⟨h₀, Int.lt_of_le_of_lt hle (bounds s supply).2⟩
  exact tradeEns_iff .old hS hle hS ok.2.1 fun h =>
    (show readWord s reserve - _ = _ from congrArg _ h) ▸ .sub .old .local
      ((congrArg (fun v => IsWord (readWord s reserve - v)) h).mpr
        ⟨Int.sub_nonneg_of_le ok.2.2, Int.lt_of_le_of_lt (Int.sub_le_self _ hc.1)
          (bounds s reserve).2⟩)

/-- **The total specification of `getPoolBalance`.** -/
theorem pool_total {Γ : Ctx} {y : Var} {res : Option (Idx Γ (.val .uint))} :
    TotalSpec (.val .uint y res) poolBody poolReq poolEns allKept :=
  pool_does.total (fun _ => holds_fits .now .now .local) fun _ _ _ hf ⟨ht, hr⟩ => by
    subst ht
    refine ⟨(holds_same .local (.pool .old .old .local ?_)).2 hr,
      ⟨(holds_same .now .old).2 rfl, (holds_same .now .old).2 rfl⟩,
      (holds_same .now .old).2 rfl, (holds_same .now .old).2 rfl⟩
    exact hf

theorem buyReq_iff (σ : State BondingCurve [.val .uint]) :
    holds σ buyReq ↔ BuyOk σ.storage (TEnv.get .here σ.env : Word).val := by
  have hn := (word_bounds (TEnv.get .here σ.env : Word)).1
  have hs := bounds σ.storage supply
  have hR := bounds σ.storage reserve
  have hle := Int.le_add_of_nonneg_right (a := readWord σ.storage supply) hn
  have hm := (bounds σ.storage slope).1
  have hp := (bounds σ.storage price).1
  have S : Den σ (now "totalPurchased") (readWord σ.storage supply) := .now
  have R : Den σ (now "reserve") (readWord σ.storage reserve) := .now
  refine (and_congr_left' (holds_le .local (.sub .num S
    (by unfold IsWord at *; omega)))).trans ?_
  refine Iff.trans (b := _ ∧ _) (and_congr (by omega) Iff.rfl) (and_congr_right fun h => ?_)
  have ha : IsWord _ := ⟨Int.add_nonneg hs.1 hn, h⟩
  refine (and_congr_left' (holds_fits .now .now (S.add .local ha))).trans
    (and_congr_right fun hf => ?_)
  have hc : IsWord (poolAt σ.storage _ - poolAt σ.storage _) := hf.cost hm hp hs.1 hle
  have D : Den σ (poolNow (now "totalPurchased" +ₜ .pvV .here) -ₜ poolNow (now "totalPurchased"))
      (poolAt σ.storage _ - poolAt σ.storage _) := .sub (.pool .now .now (S.add .local ha) hf)
    (.pool .now .now S (hf.mono hm hp hs.1 hle)) hc
  refine (holds_le R (.sub .num D ?_)).trans ?_
  · unfold IsWord at *; omega
  · omega

theorem sellReq_iff (σ : State BondingCurve [.val .uint]) :
    holds σ sellReq ↔ SellOk σ.storage (TEnv.get .here σ.env : Word).val := by
  have hle := Int.sub_le_self (readWord σ.storage supply)
    (word_bounds (TEnv.get .here σ.env : Word)).1
  have hm := (bounds σ.storage slope).1
  have hp := (bounds σ.storage price).1
  refine (and_congr_left' (holds_le .local .now)).trans (and_congr_right fun h =>
    (and_congr_left' (holds_fits .now .now .now)).trans (and_congr_right fun hf => ?_))
  have h₀ := Int.sub_nonneg_of_le h
  exact holds_le (.sub (.pool .now .now .now hf) (.pool .now .now (.sub .now .local
    ⟨h₀, Int.lt_of_le_of_lt hle (bounds σ.storage supply).2⟩) (hf.mono hm hp h₀ hle))
    (hf.cost hm hp h₀ hle)) .now

/-- **The total specification of `buy`.** -/
theorem buy_total {Γ : Ctx} {y : Var} {res : Option (Idx Γ (.val .uint))} :
    TotalSpec (.val .uint y res) buyBody buyReq buyEns pricesKept :=
  buy_does.total buyReq_iff fun _ _ _ ok h => (buyEns_iff _ (by exact ok)).2 h

/-- **The total specification of `sell`.** -/
theorem sell_total {Γ : Ctx} {y : Var} {res : Option (Idx Γ (.val .uint))} :
    TotalSpec (.val .uint y res) sellBody sellReq sellEns pricesKept :=
  sell_does.total sellReq_iff fun _ _ _ ok h => (sellEns_iff _ (by exact ok)).2 h

end Clauses

/-! ## The round trip, by the total specifications -/
section Compose
variable {C : Contract} {Γ Γ' Γf Γ₂ Γ₀ : Ctx} {m : Modality} {σ : State C Γ}
  {κ : Frames C Γ₂ Γ₀} {φ : Fml C Γ₀}

/-- A statement that ends, then the rest. -/
theorem holds_step {s : Stmt C Γ Γ'} {τ : State C Γ'} {ω : Prog C Γ' Γ₂}
    (hs : Stmt.runSt σ s = .ok τ) (h : holds τ (.modal m ω κ φ)) :
    holds σ (.modal m (.cons s ω) κ φ) := by
  rw [holds_modal_iff] at *; rw [Prog.runSt_cons, hs]; exact h
/-- `uint x = n;` for a state variable `n`. -/
theorem holds_read {x : Var} {n : Name} {hn : C.rootType n = some (.prim .uint)}
    {ω : Prog C _ Γ₂}
    (h : holds (σ.push (t := .val .uint) (word σ.storage (.ofRoot n hn))) (.modal m ω κ φ)) :
    holds σ (.modal m (.cons (.declLocal .uint x (some (.read (.root n hn)))) ω) κ φ) :=
  holds_step ((Stmt.runSt_declLocal ..).trans (congrArg _ (eval_read rfl rfl))) h
theorem holds_end {φ : Fml C Γ} (h : holds σ φ) : holds σ (.modal m .nil .nil φ) :=
  (holds_modal_iff ..).2 (by cases m <;> exact ⟨h, nofun⟩)

/-- `i = f(e);` by a total specification of `f`, for an `e` that returns (`ha`): where `requires`
holds, the rest from every storage, ledger, own balance and result that `ensures` and the frame
allow. Where it fails `f` reverts, which only the box accepts. The frame premise `hμ` is that `body`
passes `Prog.within .nonpayable`: it may change storage, the ledger, the own balance and locals, but
neither writes nor allocates memory (the check refuses other statements too, such as a push). By it
the run keeps the heap and the transaction, which the rest starts with. By `hw` the parameter is not
assigned. By `hr` and `he` the inlined `body'` has the run and the locals of `body`; it may name
them otherwise. -/
theorem _root_.Solidity.TotalSpec.call {f : Name} {x y : Var} {e : Val C Γ .uint}
    {i : Idx Γ (.val .uint)} {body body' : Prog C [.val .uint, .val .uint] Γf}
    {req : Fml C [.val .uint]} {ens frame : Fml C [.val .uint, .oldNet, .old, .val .uint]}
    {ω : Prog C Γ Γ₂} {a : Word}
    (hs : TotalSpec (.val .uint y (some i)) body req ens frame) (ha : e.evalT σ = .ok a)
    (hq : m = .diamond → holds (σ.withEnv (Δ := [.val .uint]) (a, ())) req)
    (k : holds (σ.withEnv (Δ := [.val .uint]) (a, ())) req → ∀ st nt sb, ∀ r : Word,
      holds (((σ.withEnv (Δ := [.val .uint]) (a, ())).snap.havoc st nt sb).push (t := .val .uint) r)
        (.and ens frame) → holds ((σ.havoc st nt sb).setLocal i r) (.modal m ω κ φ))
    (hr : body'.runR = body.runR := by rfl) (he : body'.ext = body.ext := by rfl)
    (hμ : Prog.within .nonpayable body = true := by rfl)
    (hw : writesRets 1 body = true := by rfl) :
    holds σ (.modal m (.cons (.call f (.snoc .nil .uint x e) (.val .uint y (some i)) body') ω)
      κ φ) := by
  rw [holds_modal_iff, Prog.runSt_cons]
  show m.afterRunTR _ ((((TRun.call (ps := [.val .uint]) (rs := [.val .uint]) _ _
    body'.ext body'.runR σ).map (·.st)).bind _).bind _)
  have hargs : (Args.snoc .nil .uint x e).evalT σ = .ok (a, ()) := by
    show (e.evalT σ >>= _) = _; rw [ha]; rfl
  rw [hr, he, TRun.call_eq, hargs, ok_bind, TRun.callFrom_eq]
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

/-- `i = buy(e);` by `buy_total`. -/
theorem buy_call {σ : State BondingCurve Γ} {κ : Frames BondingCurve Γ₂ Γ₀}
    {φ : Fml BondingCurve Γ₀} {x y : Var} {e : Val BondingCurve Γ .uint} {i : Idx Γ (.val .uint)}
    {ω : Prog BondingCurve Γ Γ₂} {n : Word} {s : Storage BondingCurve} (hs : σ.storage = s)
    (hn : e.evalT σ = .ok n) (hq : m = .diamond → BuyOk s n.val)
    (k : let c := poolAt s (readWord s supply + n.val) - poolAt s (readWord s supply)
      BuyOk s n.val → ∀ t nt sb (r : Word), r.val = c →
        Moves s t (readWord s supply + n.val) (readWord s reserve + c) →
        holds ((σ.havoc t nt sb).setLocal i r) (.modal m ω κ φ)) :
    holds σ (.modal m (.cons (.call "buy" (.snoc .nil .uint x e) (.val .uint y (some i)) buyBody)
      ω) κ φ) := by
  subst hs
  exact buy_total.call hn (fun h => (buyReq_iff _).2 (hq h)) fun hr t nt sb r h =>
    have ok := (buyReq_iff _).1 hr
    have h := (buyEns_iff _ (by exact ok)).1 h
    k ok t nt sb r h.1 h.2

/-- `i = sell(e);` by `sell_total`. `body` has the run and the locals of `sellBody` (`hr`, `he`);
it may name them otherwise. -/
theorem sell_call {σ : State BondingCurve Γ} {κ : Frames BondingCurve Γ₂ Γ₀}
    {φ : Fml BondingCurve Γ₀} {x y : Var} {e : Val BondingCurve Γ .uint} {i : Idx Γ (.val .uint)}
    {ω : Prog BondingCurve Γ Γ₂} {n : Word} {s : Storage BondingCurve} {body}
    (hr : Prog.runR body = Prog.runR sellBody) (he : Prog.ext body = Prog.ext sellBody)
    (hs : σ.storage = s) (hn : e.evalT σ = .ok n) (hq : m = .diamond → SellOk s n.val)
    (k : let c := poolAt s (readWord s supply) - poolAt s (readWord s supply - n.val)
      SellOk s n.val → ∀ t nt sb (r : Word), r.val = c →
        Moves s t (readWord s supply - n.val) (readWord s reserve - c) →
        holds ((σ.havoc t nt sb).setLocal i r) (.modal m ω κ φ)) :
    holds σ (.modal m (.cons (.call "sell" (.snoc .nil .uint x e) (.val .uint y (some i)) body)
      ω) κ φ) := by
  subst hs
  exact sell_total.call hn (fun h => (sellReq_iff _).2 (hq h)) (hr := hr) (he := he)
    fun hr t nt sb r h =>
      have ok := (sellReq_iff _).1 hr
      have h := (sellEns_iff _ (by exact ok)).1 h
      k ok t nt sb r h.1 h.2

/-- **The round trip**: the port's `roundTrip_obligation`, from `buy_total` and `sell_total`. -/
theorem roundTrip : Fml.Valid roundTrip_obligation := by
  intro σ n
  refine holds_read (holds_read (holds_step rfl ?_))
  refine buy_call (s := σ.storage) (n := n) rfl rfl nofun fun _ t _ _ a ha hm => ?_
  refine holds_step rfl ?_
  refine sell_call (m := .box) (s := t) (n := n) rfl rfl rfl rfl nofun fun _ u _ _ b hb hm' => ?_
  refine holds_read (holds_read (holds_end ?_))
  exact ⟨congrArg some (Subtype.ext (hm'.supply.trans ((congrArg (· - n.val) hm.supply).trans
      (Int.add_sub_cancel ..)))),
    congrArg some (Subtype.ext (hm'.reserve.trans ((congr (congrArg HSub.hSub hm.reserve)
      (refund_eq hm).symm).trans (Int.add_sub_cancel ..)))),
    congrArg some (Subtype.ext (ha.trans ((refund_eq hm).trans hb.symm)))⟩

/-- **After a successful `buy(n)`, `sell(n)` returns**, and refunds the cost: from `buy_total`,
whose `requires`, `ensures` and frame together give the `requires` of `sell_total`. -/
theorem sell_after_buy : Fml.Valid (C := BondingCurve)
    dl!{ [ uint a = buy(n); ] ⟨ uint b = sell(n); ⟩ a == b } := by
  intro σ n
  refine holds_step rfl (buy_call (s := σ.storage) (n := n) rfl rfl nofun
    fun ok t _ _ a ha hm => holds_end (holds_step rfl ?_))
  refine sell_call (m := .diamond) (s := t) (n := n) rfl rfl rfl rfl (fun _ => .of_buy ok hm)
    fun _ u _ _ b hb _ => holds_end ?_
  exact congrArg some (Subtype.ext (ha.trans ((refund_eq hm).trans hb.symm)))

end Compose

-- The results rest on the standard axioms only.
open Lean Elab Command in run_elab do
  for decl in [``pool_mono, ``buy_does, ``sell_does, ``roundTrip, ``sell_after_buy,
      ``sell_reserve_needed, ``pool_total, ``buy_total, ``sell_total] do
    let deps ← collectAxioms decl
    unless deps.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "unexpected logical dependencies of {decl}: {deps}"

end Solidity.Examples.TotalSpecs.BondingCurve
