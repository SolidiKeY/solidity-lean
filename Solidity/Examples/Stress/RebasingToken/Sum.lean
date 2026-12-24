import Solidity.Examples.SumInvariants.Tokens
import Solidity.Examples.Stress.RebasingToken.Contract

/-!
# RebasingToken: the shares add up, and balances round by less than one unit per holder

`sum(sharesOf) == totalShares` holds in the zero storage (`initial_backed`), and the constructor
and every committed call of every external function keep it (`*_backed`), the unchecked blocks
included. `balances_round` is the rounding bound: the balances `sharesOf[a] * index / ONE` never
add up to more than `totalSupply()`; they reach it, or miss it by less than the number of holders.
It assumes `0 < ONE`: the constructor sets `ONE` to `10 ** 18` (`constructor_spec`), and the
clauses and `*_keeps` theorems of the other modules say that each function keeps it.
-/
namespace Solidity.Examples.Stress.RebasingToken
open MappingSum SumInvariants.Operations SumInvariants.Accounting
attribute [local irreducible] bsum
/-- The shares of all holders. -/ abbrev shares : MapSlot Token := ⟨"sharesOf", rfl⟩
/-- `totalShares`. -/ abbrev total : SRef Token (.prim .uint) := .ofRoot "totalShares" rfl
/-- `sum(sharesOf) == totalShares`. -/ abbrev Backed : Storage Token → Prop := equals shares total
/-- The sum is `d` below the counter: between two writes. -/
def Short (d : Int) (s : Storage Token) : Prop := shares.sum s + d = readWord s total
variable {s t : Storage Token} {k v : Word} {d : Int}
theorem readTotal (hs : s.save (shares.cell k) (.prim v) = some t) : readWord t total = readWord s total :=
  read_frame (by rw [SRef.labels_eq, SRef.labels_eq]; rfl) hs
theorem shorten (h : Backed s) (hv : v.val = readWord s (shares.cell k) - d)
    (hs : s.save (shares.cell k) (.prim v) = some t) : Short d t := by
  unfold Short; rw [shares.sum_save _ _ _ _ hs, readTotal hs, hv, ← show shares.sum s = _ from h]; omega
theorem credited (h : Short d s) (hd : 0 ≤ d)
    (hc : compoundT .addW .uint (readWord s (shares.cell k)) d = some v)
    (hs : s.save (shares.cell k) (.prim v) = some t) : Backed t := by
  unfold Short at h
  have e := checked (x := (readWord s (shares.cell k) + d) % Semantics.uintBound) hc
  have := bounds s total; have := bounds s (shares.cell k); have := shares.le_sum s k
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at e
  show shares.sum t = readWord t total
  rw [shares.sum_save _ _ _ _ hs, readTotal hs, e]; omega
theorem offShares {T : Ty} {r : SRef Token T} {x : SVal T} (h : Backed s) (a : r.root ≠ "sharesOf")
    (b : r.root ≠ "totalShares") (hs : s.save r x = some t) : Backed t := by
  show shares.sum t = readWord t total
  rw [shares.frame a hs, read_frame _ hs]
  · exact h
  · rw [SRef.labels_eq, SRef.labels_eq, Theory.diverges, if_neg]
    simp only [Semantics.Selector.root.injEq]; exact b

/-! Steps -/
variable {Γ Δ : Ctx} {σ : State Token Γ} {R : State Token Γ → Prop}
/-- `if (c) { …; revert(); }`: only the other branch goes on. -/
theorem guard {c : Val Token Γ .bool} {a : Ext Γ Δ} {b : Ext Γ Γ} {P : TStep Token Γ Δ}
    (no : After σ P fun _ => False) (h : c.evalT σ = .ok false → R (σ.drop b)) :
    After σ (TRun.ite c a P b TRun.nil) R := by
  intro o hr; obtain ⟨v, hv, hr⟩ := tbind_ok_inv hr
  split at hr <;> obtain ⟨x, hx, rfl⟩ := tmap_ok_inv hr
  · exact (no x hx).elim
  · cases hx; cases v <;> first | exact h hv | contradiction
theorem declV {p : PrimTy} {e : Val Token Γ p} {Q : State Token (.val p :: Γ) → Prop}
    (h : ∀ v : p.Denote, e.evalT σ = .ok v → Q (σ.push (t := .val p) v)) :
    After σ (TRun.declLocal p (some e)) Q := by
  intro o hr; obtain ⟨v, hv, he⟩ := tbind_ok_inv hr; cases he; exact h v hv
theorem assignV {l : Loc Token Γ (.prim .uint)} {p : SRef Token (.prim .uint)} {e : Val Token Γ .uint}
    (hl : l.resolveT σ = .ok p) (h : ∀ v t, e.evalT σ = .ok v → σ.storage.save p (.prim v) = some t → R (σ.withStorage t)) :
    After σ (TRun.assign l (.val e)) R := by
  intro o hr; obtain ⟨x, hx, hr⟩ := tbind_ok_inv hr
  obtain ⟨r, hr', hr⟩ := tbind_ok_inv hr; rw [hl] at hr'; cases hr'
  obtain ⟨t, ht, he⟩ := tbind_ok_inv hr; cases he
  obtain ⟨v, hv, he⟩ := tbind_ok_inv hx; cases he; exact h v t hv (TRes.ofOpt_ok ht)
theorem noRun {Q : State Token Δ → Prop} {e : THalt} : After σ (fun _ => .error e : TStep Token Γ Δ) Q := by
  intro o h; cases h
theorem readCell {l : Loc Token Γ (.prim .uint)} {p : SRef Token (.prim .uint)} {v : Word}
    (hl : l.resolveT σ = .ok p) (h : (Val.read l).evalT σ = .ok v) : v.val = readWord σ.storage p := by
  obtain ⟨r, hr, h⟩ := tbind_ok_inv h; rw [hl] at hr; cases hr
  obtain ⟨old, ho, h⟩ := tbind_ok_inv h; cases h
  unfold readWord; rw [TRes.ofOpt_ok ho]; cases old; rfl
theorem notLess {a b : Simple Token Γ .uint} {ha : BinOp.lt.accepts .uint = true} {hq : BinOp.lt.ret .uint = .bool}
    (h : (Val.binop (p := .uint) .lt ha hq (.simple a) (.simple b)).evalT σ = .ok false) :
    (b.evalT σ).val ≤ (a.evalT σ).val := by
  have h := Option.some.inj (TRes.ofOpt_ok h)
  exact Int.not_lt.mp (of_decide_eq_false h)
theorem lessened {a b : Simple Token Γ .uint} {ha : BinOp.subW.accepts .uint = true} {hq : BinOp.subW.ret .uint = .uint} {v : Word}
    (hv : (Val.binop (p := .uint) .subW ha hq (.simple a) (.simple b)).evalT σ = .ok v)
    (hb : (b.evalT σ).val ≤ (a.evalT σ).val) : v.val = (a.evalT σ).val - (b.evalT σ).val := by
  have h := checked (x := ((a.evalT σ).val - (b.evalT σ).val) % Semantics.uintBound) (TRes.ofOpt_ok hv)
  have := word_bounds (a.evalT σ); have := word_bounds (b.evalT σ)
  rw [h, Int.emod_eq_of_lt (by omega) (by omega)]
local macro "revertBranch" : tactic => `(tactic|
  repeat (first | (apply seq; exact noRun) | (apply seq; apply decl; intro _)))

theorem minted {a : Word} (h : Backed s) (hc : compoundT .add .uint (readWord s total) a.val = some v)
    (hs : s.save total (.prim v) = some t) : Short a.val t := by
  unfold Short
  rw [shares.frame (by exact (by decide : "totalShares" ≠ "sharesOf")) hs, read_save hs,
    checked (x := readWord s total + a.val) hc, show shares.sum s = _ from h]
theorem burned {a : Word} (h : Short a.val s)
    (hc : compoundT .subW .uint (readWord s total) a.val = some v)
    (hs : s.save total (.prim v) = some t) : Backed t := by
  unfold Short at h
  have e := checked (x := (readWord s total - a.val) % Semantics.uintBound) hc
  have := shares.le_sum s a; have := bounds s (shares.cell a); have := bounds s total
  have := word_bounds a
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at e
  show shares.sum t = readWord t total
  rw [shares.frame (by exact (by decide : "totalShares" ≠ "sharesOf")) hs, read_save hs, e]; omega
/-- A write that saves at any other state variable. -/
theorem offWrite {T : Ty} {r : SRef Token T} {x : SVal T} (h : Backed s)
    (n : r.root ≠ "sharesOf" ∧ r.root ≠ "totalShares") (hs : s.write r x = some t) : Backed t := by
  rw [Storage.write_eq_bind] at hs
  obtain ⟨y, _, hs⟩ := Option.bind_eq_some_iff.mp hs
  exact offShares h n.1 n.2 hs
theorem offAssign {T : Ty} {l : Loc Token Γ T} {e : Src Token Γ T} (h : Backed σ.storage)
    (hl : ∀ p, l.resolveT σ = .ok p → p.root ≠ "sharesOf" ∧ p.root ≠ "totalShares")
    (rest : ∀ t, Backed t → R (σ.withStorage t)) : After σ (TRun.assign l e) R := by
  intro o hr; obtain ⟨x, _, hr⟩ := tbind_ok_inv hr; obtain ⟨p, hp, hr⟩ := tbind_ok_inv hr
  obtain ⟨t, ht, he⟩ := tbind_ok_inv hr; cases he
  exact rest t (offWrite h (hl p hp) (TRes.ofOpt_ok ht))
theorem offDelete {T : Ty} {l : Loc Token Γ T} (h : Backed σ.storage)
    (hl : ∀ p, l.resolveT σ = .ok p → p.root ≠ "sharesOf" ∧ p.root ≠ "totalShares")
    (rest : ∀ t, Backed t → R (σ.withStorage t)) : After σ (TRun.delete l) R := by
  intro o hr; obtain ⟨p, hp, hr⟩ := tbind_ok_inv hr
  obtain ⟨t, ht, he⟩ := tbind_ok_inv hr; cases he
  obtain ⟨v, _, hs⟩ := Option.bind_eq_some_iff.mp (TRes.ofOpt_ok ht)
  exact rest t (offShares h (hl p hp).1 (hl p hp).2 hs)
theorem newMem {E : Ty} {n : Simple Token Γ .uint} {hm hn} {Q : State Token (.mem (.array E) :: Γ) → Prop}
    (h : ∀ u : State Token _, u.storage = σ.storage → Q u) :
    After σ (TRun.declMem (.array E) (some (.newArr n hm)) hn) Q := by
  intro o hr; obtain ⟨g, hg, he⟩ := tbind_ok_inv hr; cases he
  apply h; cases hg; rfl
theorem writeMem {T : Ty} {l : MLoc Token Γ T} {r : MSrc Token Γ T}
    (h : ∀ u : State Token Γ, u.storage = σ.storage → R u) : After σ (TRun.assignMem l r) R := by
  intro o hr; obtain ⟨_, _, hr⟩ := tbind_ok_inv hr; obtain ⟨_, _, hr⟩ := tbind_ok_inv hr
  obtain ⟨_, _, he⟩ := tbind_ok_inv hr; cases he; exact h _ rfl
theorem offCopy {K : RefTy} {l : Loc Token Γ (.ref K)} {p : MPath Token Γ (.ref K)} (h : Backed σ.storage)
    (hl : ∀ p, l.resolveT σ = .ok p → p.root ≠ "sharesOf" ∧ p.root ≠ "totalShares")
    (rest : ∀ t, Backed t → R (σ.withStorage t)) : After σ (TRun.assignFromMem l p) R := by
  intro o hr; obtain ⟨x, _, hr⟩ := tbind_ok_inv hr; obtain ⟨p, hp, hr⟩ := tbind_ok_inv hr
  obtain ⟨t, ht, he⟩ := tbind_ok_inv hr; cases he
  exact rest t (offWrite h (hl p hp) (TRes.ofOpt_ok ht))
/-- Debit of the `held` shares after the check `held < shares`. -/
local macro "debit " h:ident hd:ident : tactic => `(tactic|
  (apply seq; apply declV; intro held hh
   apply seq; refine guard ?_ fun hg => ?_; · revertBranch
   apply seq; refine assignV resolve fun v t hv hs => ?_
   have $hd := shorten $h ((lessened hv (notLess hg)).trans (congrArg (· - _) (readCell resolve hh))) hs))
local macro "credit " hd:ident : tactic => `(tactic|
  (apply seq; refine wrapping resolve (Or.inl rfl) fun w u hw hu => ?_
   have $hd := credited $hd (word_bounds _).1 hw hu))
/-- The statements between the share writes, and the share writes themselves. -/
local syntax "walk " ident : tactic
local macro_rules | `(tactic| walk $h) => `(tactic| first
  | (apply MappingSum.done; first | exact $h | walk $h)
  | (debit $h hd; credit hd; walk hd)
  | (debit $h hd; apply seq; refine wrapping (op := .subW) (p := total) rfl (Or.inr rfl) fun w u hw hu => ?_
     have hb := burned hd hw hu; walk hb)
  | (apply seq; refine guard ?_ fun _ => ?_; (· revertBranch); walk $h)
  | (apply seq; apply decl; intro _; walk $h)
  | (apply seq; apply localWrite; intro _; walk $h)
  | (apply seq; refine rootOp (hp := rfl) fun v t hc hs => ?_
     have hd := minted $h hc hs; credit hd; walk hd)
  | (apply seq; refine offAssign $h (fun p hp => ?_) fun t ht => ?_
     · first | (cases hp; exact ⟨by decide, by decide⟩) | (rw [nested hp]; exact ⟨by decide, by decide⟩)
     walk ht)
  | (apply seq; refine offDelete $h (fun p hp => ?_) fun t ht => ?_
     · cases hp; exact ⟨by decide, by decide⟩
     walk ht)
  | (apply seq; apply branch <;> walk $h)
  | (apply seq; refine invoke (I := Backed) $h (fun s h => ?_) fun s h => ?_ <;> walk h))
/-- The initializers of the string constants. -/
local syntax "literal " ident : tactic
local macro_rules | `(tactic| literal $h) => `(tactic| first
  | (apply seq; refine writeMem fun u hu => ?_; have hb : Backed u.storage := hu ▸ $h; literal hb)
  | (apply seq; refine offCopy $h (fun p hp => by cases hp; exact ⟨by decide, by decide⟩) fun t ht => ?_
     first | (apply seq; refine newMem fun u hu => ?_; have hb : Backed u.storage := hu ▸ ht; literal hb) | walk ht))
local macro "conserve" : tactic => `(tactic|
  (apply keeps; intro σ hi; simp only [Prog.runC, Stmt.runC]; walk hi))
/-! ## Every external function, and the constructor -/
/-- Before deployment every word is zero. -/
theorem initial_backed : Backed (Storage.init Token) := by
  show shares.sum _ = readWord _ total
  rw [MapSlot.initial]; unfold readWord Storage.find Storage.init
  dsimp only [total, SRef.ofRoot]; rw [SFields.dflt_get (T := .prim .uint) rfl]; rfl
theorem transferShares_backed : Keeps Backed sumCall[Token]{ transferShares } := by conserve
theorem transfer_backed : Keeps Backed sumCall[Token]{ transfer } := by conserve
theorem transferFrom_backed : Keeps Backed sumCall[Token]{ transferFrom } := by conserve
theorem mint_backed : Keeps Backed sumCall[Token]{ mint } := by conserve
theorem burnShares_backed : Keeps Backed sumCall[Token]{ burnShares } := by conserve
theorem approve_backed : Keeps Backed sumCall[Token]{ approve } := by conserve
theorem rebase_backed : Keeps Backed sumCall[Token]{ rebase } := by conserve
theorem setPaused_backed : Keeps Backed sumCall[Token]{ setPaused } := by conserve
theorem transferOwnership_backed : Keeps Backed sumCall[Token]{ transferOwnership } := by conserve
theorem acceptOwnership_backed : Keeps Backed sumCall[Token]{ acceptOwnership } := by conserve
theorem toShares_backed : Keeps Backed sumCall[Token]{ toShares } := by conserve
theorem balanceOf_backed : Keeps Backed sumCall[Token]{ balanceOf } := by conserve
theorem totalSupply_backed : Keeps Backed sumCall[Token]{ totalSupply } := by conserve
theorem constructor_backed : Keeps Backed sumCall[Token]{ constructor } := by
  apply keeps; intro σ hi; simp only [Prog.runC, Stmt.runC]
  apply seq; refine invoke (I := Backed) hi (fun s h => ?_) fun s h => ?_
  · apply seq; refine newMem fun u hu => ?_
    have hb : Backed u.storage := hu ▸ h
    literal hb
  · exact MappingSum.done h

/-! ## Rounding -/
theorem bsum_floor {f : Nat → Int} {x w : Int} (hw : 0 < w) (n : Nat) :
    bsum (fun i => f i * x / w) n * w ≤ bsum f n * x ∧
      bsum f n * x ≤ bsum (fun i => f i * x / w) n * w + (w - 1) * bsum (fun i => if f i = 0 then 0 else 1) n := by
  induction n with
  | zero => simp [bsum]
  | succ n ih =>
    simp only [bsum, Int.add_mul, Int.mul_add]
    have h := Int.mul_ediv_add_emod (f n * x) w
    have h1 := Int.emod_nonneg (f n * x) (Int.ne_of_gt hw)
    have h2 := Int.emod_lt_of_pos (f n * x) hw
    rw [Int.mul_comm] at h
    by_cases z : f n = 0
    · simp only [z, Int.zero_mul, Int.zero_ediv, if_true, Int.mul_zero]; omega
    · simp only [if_neg z, Int.mul_one]; omega
theorem floor_bound {f : Nat → Int} {x w : Int} (hw : 0 < w) (n : Nat) :
    let sum := bsum (fun i => f i * x / w) n
    let holders := bsum (fun i => if f i = 0 then 0 else 1) n
    sum ≤ bsum f n * x / w ∧ (bsum f n * x / w = sum ∨ bsum f n * x / w < sum + holders) := by
  intro sum holders
  obtain ⟨lo, hi⟩ := bsum_floor (f := f) (x := x) hw n
  have low : sum ≤ bsum f n * x / w := Int.le_ediv_of_mul_le hw lo
  refine ⟨low, ?_⟩
  by_cases hN : holders ≤ 0
  · left
    have : (w - 1) * holders ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) hN
    have : bsum f n * x / w ≤ sum := Int.le_of_lt_add_one (Int.ediv_lt_of_lt_mul hw (by
      rw [Int.add_mul, Int.one_mul]; exact Int.lt_of_le_of_lt hi (by show sum * w + (w-1) * holders < _; omega)))
    omega
  · right
    apply Int.ediv_lt_of_lt_mul hw
    rw [Int.add_mul]
    have : (w - 1) * holders = holders * w - holders := by rw [Int.sub_mul, Int.one_mul, Int.mul_comm]
    exact Int.lt_of_le_of_lt hi (by show sum * w + (w-1) * holders < _; omega)

/-- `index`. -/ abbrev indexRef : SRef Token (.prim .uint) := .ofRoot "index" rfl
/-- `ONE`. -/ abbrev oneRef : SRef Token (.prim .uint) := .ofRoot "ONE" rfl
/-- What `balanceOf(a)` returns (`balanceOf_spec`). -/
def balance (s : Storage Token) (a : Word) : Int :=
  readWord s (shares.cell a) * readWord s indexRef / readWord s oneRef
/-- What `totalSupply()` returns (`totalSupply_spec`). -/
def supply (s : Storage Token) : Int := readWord s total * readWord s indexRef / readWord s oneRef
/-- The sum of `f` over all addresses. -/
def overAll (f : Word → Int) : Int := bsum (extend f) (2^256)
/-- How many addresses hold shares. -/
def holders (s : Storage Token) : Int := overAll fun a => if readWord s (shares.cell a) = 0 then 0 else 1
/-- **The rounding bound.** The balances add up to at most the total supply, and to it exactly
or to less than `holders` below it. -/
theorem balances_round (h : Backed s) (one : 0 < readWord s oneRef) :
    overAll (balance s) ≤ supply s ∧
      (supply s = overAll (balance s) ∨ supply s < overAll (balance s) + holders s) := by
  have b := floor_bound (f := extend fun a => readWord s (shares.cell a)) (x := readWord s indexRef) one (2^256)
  have e₁ : (fun i => extend (fun a => readWord s (shares.cell a)) i * readWord s indexRef /
      readWord s oneRef) = extend (balance s) := by
    funext i; unfold extend balance; split <;> simp only [Int.zero_mul, Int.zero_ediv]
  have e₂ : (fun i => if extend (fun a => readWord s (shares.cell a)) i = 0 then (0 : Int) else 1) =
      extend fun a => if readWord s (shares.cell a) = 0 then 0 else 1 := by
    funext i; unfold extend; split <;> simp only [if_true]
  rw [e₁, e₂] at b
  have t : bsum (extend fun a => readWord s (shares.cell a)) (2^256) = readWord s total := h
  rw [t] at b; exact b
/-- The bound is reached: two holders of one share at index `3/2` own `1 + 1` of a supply of `3`. -/
example : bsum (fun _ => 1 * 3 / 2) 2 = 2 ∧ bsum (fun _ => 1) 2 * 3 / 2 = 3 := by constructor <;> simp [bsum]
/-- Two holders' shares fit in `totalShares`: in every backed storage a transfer between them does
not overflow the receiver, the premise of `transferShares_credits`, `transfer_credits` and
`transferFrom_credits_*`. -/
theorem pair_fits (h : Backed s) {a b : Word} (ne : a ≠ b) :
    readWord s (shares.cell a) + readWord s (shares.cell b) ≤ readWord s total := by
  have le {f : Nat → Int} (hf : ∀ i, 0 ≤ f i) (n : Nat) : 0 ≤ bsum f n ∧ ∀ i, i < n → f i ≤ bsum f n := by
    induction n with
    | zero => exact ⟨by simp [bsum], nofun⟩
    | succ n ih =>
      have := hf n; rw [bsum_step]
      refine ⟨by omega, fun i hi => ?_⟩
      by_cases e : i = n
      · subst e; omega
      · have := ih.2 i (by omega); omega
  let f := extend fun a => readWord s (shares.cell a)
  have nonneg (i) : 0 ≤ f i := by unfold f extend; split; exact (bounds _ _).1; omega
  have ha := word_bounds a; have hb := word_bounds b; unfold Semantics.uintBound at ha hb
  have ne' : a.val.toNat ≠ b.val.toNat := fun e => ne (Subtype.ext (by omega))
  let g := fun i => if i = b.val.toNat then 0 else f i
  have e := bsum_replace (f := f) (g := g) (k := b.val.toNat) (fun i hi => if_neg hi) (2^256)
  have l := (le (f := g) (fun i => by unfold g; split; omega; exact nonneg i) (2^256)).2 a.val.toNat (by omega)
  rw [e, if_pos (by omega), show g a.val.toNat = f _ from if_neg ne', show g b.val.toNat = 0 from if_pos rfl] at l
  unfold f at l; rw [extend_word, extend_word] at l
  have t : bsum f (2^256) = readWord s total := h
  unfold f at t; rw [t] at l; omega
/-- info: 'Solidity.Examples.Stress.RebasingToken.transferFrom_backed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms transferFrom_backed
/-- info: 'Solidity.Examples.Stress.RebasingToken.constructor_backed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms constructor_backed
/-- info: 'Solidity.Examples.Stress.RebasingToken.balances_round' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms balances_round
end Solidity.Examples.Stress.RebasingToken
