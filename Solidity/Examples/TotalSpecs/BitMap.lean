import Solidity.Calculus.TotalRecursion.Transfer
import Solidity.Examples.Benchmark.DataStructures.BitMap
import Solidity.Examples.TotalSpecs.Support
import Solidity.Tools.Counterexample

/-!
# Total specifications of the bitmap set

`get`, `set` and `unset` of OpenZeppelin's `BitMaps`, as ported in
`Examples/Benchmark/DataStructures/BitMap.lean`:

- `set_total`, `unset_total`, `get_total`: total specifications with
  `requires true`.  `ensures` gives the word written (the bit returned), the
  frame every other bucket (every bucket).
- `set_get`, `unset_get`, `set_get_other`, `unset_get_other`: membership, read
  through `get` in the state `Prog.run` returns (`Returns`).  A diamond alone
  would also accept an exhausted run (decision 15).
- `port_targets`: the port's targets marked
  unknown are derivable.
- `set_changes_word`: `set(i)` does not keep the word of its own bucket.

No closer has bitwise laws or `>> 8` as `/ 256`, so each leaf is closed here:
`bm_steps` runs its updates and `bm_eval` reads its terms, one lemma each, down
to an equation on words (`setWord`, `clearWord`, `member`) and storage reads
(`readAt`, `writeAt`).
-/

namespace Solidity.Examples.TotalSpecs.BitMap

open Solidity.Examples.Benchmark.DataStructures.BitMap
open scoped Scoped
open Solidity.Decide (uint_val_lt uint_val_nonneg uint_ofInt?_eq)
local instance : InContract := ⟨BitMap⟩

/-! ## Bits of a natural number -/
theorem shiftRight_eight (i : Nat) : i >>> 8 = i / 256 := Nat.shiftRight_eq_div_pow i 8
theorem and_255_lt (i : Nat) : i &&& 255 < 256 := Nat.and_lt_two_pow i (n := 8) (by decide)
theorem one_shl {k : Nat} (h : k < 256) : 1 <<< k % 2 ^ 256 = 2 ^ k := by
  rw [Nat.one_shiftLeft, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) h)]
/-- `2 ^ k` is a single bit: and-ing with it keeps bit `k` alone. -/
theorem and_two_pow (x k : Nat) : x &&& 2 ^ k = if x.testBit k then 2 ^ k else 0 := by
  apply Nat.eq_of_testBit_eq; intro j
  by_cases h : k = j
  · subst h; cases hx : x.testBit k <;> simp [hx, Nat.testBit_two_pow_self]
  · cases hx : x.testBit k <;> simp [Nat.testBit_two_pow_of_ne h]
theorem and_two_pow_ne_zero (x k : Nat) : x &&& 2 ^ k ≠ 0 ↔ x.testBit k = true := by
  have := Nat.two_pow_pos k
  rw [and_two_pow]; split <;> simp_all <;> omega
/-- Or-ing the mask sets bit `k` and keeps the others. -/
theorem set_testBit (x k j : Nat) : (x ||| 2 ^ k).testBit j = (x.testBit j || decide (k = j)) := by
  rw [Nat.testBit_or, Nat.testBit_two_pow]
/-- And-ing the complement clears bit `k` and keeps the others. -/
theorem clear_testBit (x : Nat) {k j : Nat} (hk : k < 256) (hj : j < 256) :
    (x &&& (2 ^ 256 - 1 - 2 ^ k)).testBit j = (x.testBit j && !decide (k = j)) := by
  have := Nat.pow_lt_pow_right (a := 2) (by decide) hk
  rw [Nat.testBit_and, show 2 ^ 256 - 1 - 2 ^ k = 2 ^ 256 - (2 ^ k + 1) by omega,
    Nat.testBit_two_pow_sub_succ this, Nat.testBit_two_pow]
  simp [hj]

/-! ## Words -/
abbrev Word := PrimTy.uint.Denote
def Word.nat (w : Word) : Nat := w.val.toNat
@[irreducible] def word (n : Nat) (h : n < 2 ^ 256) : Word :=
  ⟨n, PrimTy.inRange_uint_of_lt h⟩
theorem Word.lt (w : Word) : w.nat < 2 ^ 256 := by
  have := uint_val_lt w; have := uint_val_nonneg w; unfold Word.nat; omega
theorem Word.val_eq (w : Word) : w.val = (w.nat : Int) := (Int.toNat_of_nonneg (uint_val_nonneg w)).symm
theorem word_nat {n : Nat} (h : n < 2 ^ 256) : (word n h).nat = n := by
  unfold word; exact Int.toNat_natCast n
theorem Word.ext {a b : Word} (h : a.nat = b.nat) : a = b :=
  Subtype.ext (by rw [Word.val_eq a, Word.val_eq b, h])
theorem ofInt_word {n : Nat} (h : n < 2 ^ 256) : PrimTy.uint.ofInt? (n : Int) = some (word n h) := by
  unfold word; exact uint_ofInt?_eq (Int.natCast_nonneg n) (Int.ofNat_lt.2 h)
theorem ofInt_eq {z : Int} {n : Nat} {h : n < 2 ^ 256} (e : z = n) :
    (some z).bind PrimTy.uint.ofInt? = some (word n h) := by
  rw [Option.bind_some, ← ofInt_word h, ← e]

/-- The key of `i`'s word, `i >> 8`. -/
def bucket (i : Word) : Word := word (i.nat / 256)
  (Nat.lt_of_le_of_lt (Nat.div_le_self ..) i.lt)
/-- The place of `i` in its word, `i & 255`. -/
def bit (i : Word) : Nat := i.nat % 256
theorem bit_lt (i : Word) : bit i < 256 := Nat.mod_lt _ (by decide)
theorem pow_bit_lt (i : Word) : 2 ^ bit i < 2 ^ 256 := Nat.pow_lt_pow_right (by decide) (bit_lt i)
def bitWord (i : Word) : Word := word (bit i) (by have := bit_lt i; omega)
def maskWord (i : Word) : Word := word (2 ^ bit i) (pow_bit_lt i)
def notMask (i : Word) : Word := word (2 ^ 256 - 1 - 2 ^ bit i)
  (Nat.lt_of_le_of_lt (Nat.sub_le ..) (by decide))
def setWord (w i : Word) : Word := word (w.nat ||| 2 ^ bit i) (Nat.or_lt_two_pow w.lt (pow_bit_lt i))
def clearWord (w i : Word) : Word :=
  word (w.nat &&& (2 ^ 256 - 1 - 2 ^ bit i))
    (Nat.and_lt_two_pow _ (Nat.lt_of_le_of_lt (Nat.sub_le ..) (by decide)))
def testWord (w i : Word) : Word := word (w.nat &&& 2 ^ bit i) (Nat.and_lt_two_pow _ (pow_bit_lt i))
/-- Index `i` is in the word `w`. -/
def member (w i : Word) : Bool := w.nat.testBit (bit i)

theorem member_set (w i j : Word) :
    member (setWord w i) j = (member w j || decide (bit i = bit j)) := by
  unfold member setWord; rw [word_nat, set_testBit]
theorem member_clear (w i j : Word) :
    member (clearWord w i) j = (member w j && !decide (bit i = bit j)) := by
  unfold member clearWord; rw [word_nat, clear_testBit _ (bit_lt i) (bit_lt j)]
theorem eq_of_bucket_bit {i j : Word} (h : bucket i = bucket j) (h' : bit i = bit j) : i = j := by
  have h := congrArg Word.nat h
  simp only [bucket, word_nat, bit] at h h'
  exact Word.ext (by omega)

/-! ## Reading terms -/
section Eval
variable {Γ : Ctx} {τ : State BitMap Γ} {a b : Tm BitMap Γ (.val .uint)} {i w : Word}

abbrev lit (n : Nat) (h : PrimTy.uint.inRange n = true := by rfl) : Tm BitMap Γ (.val .uint) :=
  .app0 (.lit (PrimTy.uint.ofLit n h))
abbrev bin (op : BinOp) (h : op.accepts .uint = true) (a b : Tm BitMap Γ (.val .uint)) :
    Tm BitMap Γ (.val (op.ret .uint)) := .app2 (.binop op h) a b

theorem eval_var {p : PrimTy} (k : Idx Γ (.val p)) :
    (Tm.pvV k : Tm BitMap Γ (.val p)).eval τ = some (TEnv.get k τ.env) := rfl
theorem eval_bin {p : PrimTy} {op : BinOp} {h : op.accepts p = true} {a b : Tm BitMap Γ (.val p)}
    {x y : p.Denote} (hs : op.shortT x = none) (ha : a.eval τ = some x) (hb : b.eval τ = some y) :
    (Tm.app2 (.binop op h) a b).eval τ = op.evalT h x y := by
  rw [Tm.eval_app2, ha, hb]
  show binopT op h x (some y) = _
  unfold binopT; rw [hs]; rfl
theorem eval_shr (ha : a.eval τ = some i) : (bin .shr rfl a (lit 8)).eval τ = some (bucket i) := by
  rw [bin, eval_bin rfl ha rfl]
  show (some (i.val / 2 ^ 8)).bind PrimTy.uint.ofInt? = _
  exact ofInt_eq (by rw [Word.val_eq i]; rfl)
theorem eval_div (ha : a.eval τ = some i) : (bin .div rfl a (lit 256)).eval τ = some (bucket i) := by
  rw [bin, eval_bin rfl ha rfl]
  show (some (Int.tdiv i.val 256)).bind PrimTy.uint.ofInt? = _
  exact ofInt_eq (by rw [Word.val_eq i]; rfl)
theorem eval_band255 (ha : a.eval τ = some i) :
    (bin .band rfl a (lit 255)).eval τ = some (bitWord i) := by
  rw [bin, eval_bin rfl ha rfl]
  exact ofInt_eq (by
    show Semantics.uintBitwise (· &&& ·) i.val ((255 : Nat) : Int) = _
    rw [Word.val_eq i, Semantics.uintBitwise_natCast]
    exact congrArg Nat.cast (Nat.and_two_pow_sub_one_eq_mod i.nat 8))
theorem eval_shl (ha : a.eval τ = some (bitWord i)) :
    (bin .shl rfl (lit 1) a).eval τ = some (maskWord i) := by
  rw [bin, eval_bin rfl rfl ha]
  show (some (if (bitWord i).val < 256 then 1 * 2 ^ (bitWord i).nat % Semantics.uintBound else 0)).bind
    PrimTy.uint.ofInt? = _
  have h := bit_lt i
  have e : (1 : Int) * 2 ^ bit i % Semantics.uintBound = ((2 ^ bit i : Nat) : Int) := by
    rw [Int.one_mul, Semantics.uintBound,
      show (2 : Int) ^ bit i = ((2 ^ bit i : Nat) : Int) from (Int.natCast_pow 2 _).symm,
      ← Int.natCast_emod, Nat.mod_eq_of_lt (pow_bit_lt i)]
  rw [Word.val_eq (bitWord i), bitWord, word_nat, if_pos (by omega), Option.bind_some, e]
  exact ofInt_word _
theorem bits_eq (f : Nat → Nat → Nat) (w : Word) {n : Nat} (h : n < 2 ^ 256) :
    Semantics.uintBitwise f w.val (word n h).val = ((f w.nat n : Nat) : Int) := by
  rw [Word.val_eq w, Word.val_eq (word n h), word_nat]; rfl
theorem eval_bor (ha : a.eval τ = some w) (hb : b.eval τ = some (maskWord i)) :
    (bin .bor rfl a b).eval τ = some (setWord w i) := by
  rw [bin, eval_bin rfl ha hb]
  exact ofInt_eq (bits_eq (· ||| ·) w (pow_bit_lt i))
theorem eval_bnot (ha : a.eval τ = some (maskWord i)) :
    (Tm.app1 (.unop .bnot rfl) a).eval τ = some (notMask i) := by
  rw [Tm.eval_app1, ha]
  show PrimTy.uint.ofInt? (Semantics.uintBound - 1 - (maskWord i).val) = _
  have := pow_bit_lt i
  rw [Word.val_eq (maskWord i), maskWord, word_nat,
    show Semantics.uintBound - 1 - ((2 ^ bit i : Nat) : Int) = ((2 ^ 256 - 1 - 2 ^ bit i : Nat) : Int) by
      unfold Semantics.uintBound; omega]
  exact ofInt_word _
theorem eval_clear (ha : a.eval τ = some w) (hb : b.eval τ = some (notMask i)) :
    (bin .band rfl a b).eval τ = some (clearWord w i) := by
  rw [bin, eval_bin rfl ha hb]
  exact ofInt_eq (bits_eq (· &&& ·) w _)
theorem eval_test (ha : a.eval τ = some w) (hb : b.eval τ = some (maskWord i)) :
    (bin .band rfl a b).eval τ = some (testWord w i) := by
  rw [bin, eval_bin rfl ha hb]
  exact ofInt_eq (bits_eq (· &&& ·) w (pow_bit_lt i))
theorem eval_ne_zero (ha : a.eval τ = some (testWord w i)) :
    (bin .neB rfl a (lit 0)).eval τ = some (member w i) := by
  rw [bin, eval_bin rfl ha rfl]
  show some (!decide ((testWord w i).val = 0)) = _
  have h := and_two_pow_ne_zero w.nat (bit i)
  rw [Word.val_eq (testWord w i), testWord, word_nat, member]
  cases hm : w.nat.testBit (bit i) <;> simp_all

/-! ## Storage: `_data[k]` -/
/-- `_data[k]`. -/
def slot (k : Word) : SRef BitMap (.prim .uint) := (SRef.ofRoot "_data" rfl).index .map k
theorem slot_eq (k : Word) : slot k = ⟨"_data", rfl, .key k .nil⟩ := by
  simp [slot, SRef.index, SRef.append, SRef.ofRoot, Path.append, Path.index]
theorem find_total (st : Storage BitMap) (k : Word) : ∃ v, st.find (slot k) = some (.prim v) := by
  obtain ⟨v, h⟩ := Option.ne_none_iff_exists'.1
    (Solidity.Storage.find_ne_none_total st (slot k) (by rw [slot_eq]; rfl))
  cases v with | prim v => exact ⟨v, h⟩
def readAt (st : Storage BitMap) (k : Word) : Word :=
  match st.find (slot k) with
  | some v => v.view
  | none => PrimTy.dflt .uint
def writeAt (st : Storage BitMap) (k v : Word) : Storage BitMap :=
  (st.save (slot k) (.prim v)).getD st
theorem save_eq (st : Storage BitMap) (k v : Word) :
    st.save (slot k) (.prim v) = some (writeAt st k v) := by
  obtain ⟨st', h⟩ := Option.ne_none_iff_exists'.1
    (Solidity.Storage.save_ne_none_total st (slot k) (by rw [slot_eq]; rfl) (.prim v))
  rw [writeAt, h]; rfl
theorem read_write (st : Storage BitMap) (k v : Word) : readAt (writeAt st k v) k = v := by
  rw [readAt, Storage.find_save_same (save_eq st k v)]; rfl
theorem read_write_ne (st : Storage BitMap) {k j : Word} (v : Word) (h : j ≠ k) :
    readAt (writeAt st k v) j = readAt st j := by
  have hd : Theory.diverges (slot k).labels (slot j).labels = true := by
    have h' : (Semantics.Selector.key ⟨.uint, k⟩ : Semantics.Selector) ≠ .key ⟨.uint, j⟩ :=
      fun e => h (by injection e with e; injection e with _ e; exact e.symm)
    rw [slot_eq, slot_eq, SRef.labels_eq, SRef.labels_eq]
    simp only [Path.labels, Theory.diverges, if_neg h', if_true]
  rw [readAt, Solidity.Storage.find_save_frame hd (save_eq st k v), readAt]

variable {s : Tm BitMap Γ .st} {st : Storage BitMap}
abbrev cell (k : Tm BitMap Γ (.val .uint)) : Tm BitMap Γ (.path (.prim .uint)) :=
  .app2 (.at .map) (.app0 (.root "_data" rfl)) k
theorem eval_cell (ha : a.eval τ = some i) : (cell a).eval τ = some (slot i) := by
  rw [CloseS.eval_at, CloseS.eval_root, ha]
  exact CloseS.atT_map_root τ.storage ..
theorem eval_read (hs : s.eval τ = some st) (ha : a.eval τ = some i) :
    (Tm.app2 .find s (cell a)).eval τ = some (readAt st i) := by
  rw [Tm.eval_app2, hs, eval_cell ha]
  obtain ⟨v, h⟩ := find_total st i
  show (st.find (slot i)).bind (fun v => some v.view) = _
  rw [readAt, h]; rfl
theorem eval_write (hs : s.eval τ = some st) (ha : a.eval τ = some i) (hb : b.eval τ = some w) :
    (Tm.app3 .save s (cell a) (.app1 .sval b)).eval τ = some (writeAt st i w) := by
  rw [Tm.eval_app3, hs, eval_cell ha, Tm.eval_app1, hb]
  exact save_eq st i w
theorem holds_eq_iff {p : PrimTy} {a b : Tm BitMap Γ (.val p)} {x y : p.Denote}
    (ha : a.eval τ = some x) (hb : b.eval τ = some y) : holds τ (.eq a b) ↔ x = y := by
  rw [holds_eq, Tm.denote_eval τ a x ha, Tm.denote_eval τ b y hb]
  exact ⟨fun h => Option.some.inj h, fun h => h ▸ rfl⟩
theorem holds_eq_of {p : PrimTy} {a b : Tm BitMap Γ (.val p)} {x y : p.Denote}
    (ha : a.eval τ = some x) (hb : b.eval τ = some y) (h : x = y) : holds τ (.eq a b) :=
  (holds_eq_iff ha hb).2 h

/-! ## One step per update -/
variable {m : Modality}
/-- After an update, what holds of the one state it lands on. -/
theorem holds_of_lands {Δ : Ctx} {U : Upd BitMap Γ Δ} {g : GlobT BitMap τ.H} {υ : State BitMap Δ}
    {φ : Fml BitMap Δ} (hl : U.Lands τ g υ) (h : holds υ φ) : holds τ (.upd m U φ) :=
  Upd.afterT_intro (fun he => nomatch he.symm.trans hl.1) fun _ _ hl' => hl.eq hl' ▸ h
theorem step_decl {p : PrimTy} {x : Var} {t : Tm BitMap Γ (.val p)} {v : p.Denote}
    {φ : Fml BitMap (.val p :: Γ)} (ht : t.eval τ = some v) :
    holds (τ.push (t := .val p) v) φ → holds τ (.upd m (.decl .nil x (.val t)) φ) :=
  holds_of_lands (Upd.lands_decl (Upd.lands_nil τ) x (r := .val t) (v := v) ht)
theorem step_local {p : PrimTy} {k : Idx Γ (.val p)} {t : Tm BitMap Γ (.val p)} {v : p.Denote}
    {φ : Fml BitMap Γ} (ht : t.eval τ = some v) :
    holds (τ.setLocal k v) φ → holds τ (.upd m (.snoc .nil (.local k (.val t))) φ) :=
  holds_of_lands (Upd.lands_snoc_local (Upd.lands_nil τ) k (r := .val t) (v := v) ht)
theorem step_storage {φ : Fml BitMap Γ} (hs : s.eval τ = some st) :
    holds (τ.withStorage st) φ → holds τ (.upd m (.snoc .nil (.storage s)) φ) :=
  holds_of_lands (Upd.lands_snoc_storage (Upd.lands_nil τ) hs)
theorem step_thin {Δ : Ctx} {h : Thin Γ Δ} {τ : State BitMap Δ} {φ : Fml BitMap Γ} :
    holds (τ.thin h) φ → holds τ (.upd m (.drop .nil h) φ) :=
  holds_of_lands (Upd.lands_drop_nil h τ)
theorem step_old {x : Var} {φ : Fml BitMap (.old :: Γ)} :
    holds (τ.push (t := .old) τ.storage) φ →
      holds τ (.upd m (.decl .nil x (.store (.app0 .storage))) φ) :=
  holds_of_lands (Upd.lands_decl (Upd.lands_nil τ) x (r := .store (.app0 .storage))
    (v := τ.storage) rfl)
theorem step_snap {x y : Var} {φ : Fml BitMap (.oldNet :: .old :: Γ)} :
    holds τ.snap φ →
      holds τ (.upd m ((Upd.nil.decl x (.store (.app0 .storage))).decl y .saveNet) φ) :=
  holds_of_lands (g := τ.globG) (υ := τ.snap) ⟨rfl, rfl, fun k => by
    cases k with
    | here => rfl
    | there k => cases k <;> rfl⟩
theorem eval_lit {p : PrimTy} (v : p.Denote) :
    (Tm.app0 (.lit v) : Tm BitMap Γ (.val p)).eval τ = some v := rfl
theorem eval_storage : (Tm.app0 .storage : Tm BitMap Γ .st).eval τ = some τ.storage := rfl
theorem eval_old (k : Idx Γ .old) :
    (Tm.pvS k : Tm BitMap Γ .st).eval τ = some (TEnv.get k τ.env) := rfl
end Eval
attribute [local irreducible] bucket bitWord maskWord notMask setWord clearWord testWord member
  readAt writeAt Tm.eval

/-! ## Tactics -/
/-- `apply`, with no goals for the values unification finds later. -/
local elab "bm_apply " n:ident : tactic => Lean.Elab.Tactic.withMainContext do
  let e ← Lean.Meta.mkConstWithFreshMVarLevels (← Lean.resolveGlobalConstNoOverload n)
  Lean.Elab.Tactic.liftMetaTactic fun g =>
    g.apply e { newGoals := .nonDependentOnly }
open Lean Meta in
/-- Close `t.eval τ = some ?v` by the lemma `n` (`rfl`), `?v` the value read, in head form. -/
local elab "bm_read " n:ident : tactic => Lean.Elab.Tactic.withMainContext do
  let e ← mkConstWithFreshMVarLevels (← resolveGlobalConstNoOverload n)
  Lean.Elab.Tactic.liftMetaTactic fun g => do
    let (xs, _, ty) ← forallMetaTelescope (← inferType e)
    let some (_, l, r) := (← whnfR ty).eq? | throwError "bm_read"
    let some (_, l', r') := (← whnfR (← g.getType)).eq? | throwError "bm_read"
    unless ← isDefEq l l' do throwError "bm_read"
    let v ← whnf (← instantiateMVars r.appArg!)
    unless ← isDefEq r' (mkApp r.appFn! v) do throwError "bm_read"
    g.assign (← mkExpectedTypeHint (mkAppN e xs) (← mkEq l' (← instantiateMVars r')))
    return []
/-- Evaluate a term: `t.eval τ = some ?v`. -/
local syntax "bm_eval" : tactic
local macro_rules | `(tactic| bm_eval) => `(tactic| first
  | bm_read eval_var | bm_read eval_lit | bm_read eval_storage | bm_read eval_old
  | (bm_apply eval_shr; bm_eval) | (bm_apply eval_div; bm_eval)
  | (bm_apply eval_band255; bm_eval) | (bm_apply eval_shl; bm_eval)
  | (bm_apply eval_bor <;> bm_eval) | (bm_apply eval_bnot; bm_eval)
  | (bm_apply eval_clear <;> bm_eval) | (bm_apply eval_test <;> bm_eval)
  | (bm_apply eval_ne_zero; bm_eval) | (bm_apply eval_write <;> bm_eval)
  | (bm_apply eval_read <;> bm_eval))
/-- Run the updates in front of the goal. -/
local macro "bm_steps" : tactic => `(tactic| repeat first
  | (bm_apply step_decl; · bm_eval) | (bm_apply step_storage; · bm_eval)
  | (bm_apply step_local; · bm_eval) | bm_apply step_snap | bm_apply step_old | bm_apply step_thin
  | with_reducible refine (CloseS.holds_bind_val ..).2 fun _ => ?_
  | with_reducible refine (holds_upd_popNil ..).2 ?_)
/-- An equation of terms as one of the words they read. -/
local macro "bm_eq" : tactic => `(tactic| (bm_apply holds_eq_of; (· bm_eval); (· bm_eval)))

/-- The frame at a bucket other than the written one, by `hb`. -/
local macro "bm_frame " hb:ident : tactic => `(tactic|
  (bm_eq; exact read_write_ne _ _ fun h => $hb (by bm_eq; exact h)))

/-- The specification of a function that writes one bucket. -/
local macro "bm_written" : tactic => `(tactic| (
  sol_symex; intro σ i _; bm_steps; refine ⟨?_, fun b hb => ?_⟩
  · bm_eq; exact read_write ..
  · bm_frame hb))

/-! ## Total specifications -/
def setCall : Fml BitMap [] := dl!{ [ set(i); ] true }
def unsetCall : Fml BitMap [] := dl!{ [ unset(i); ] true }
def getCall : Fml BitMap [] := dl!{ [ bool r = get(i); ] true }

/-! The contract notation has no `&`, `|`, `~`: `1 << (i & 255)`, `i / 256`, and
`_data[k]` now and in the old storage, as terms. -/

section Spec
variable {Γ : Ctx}
abbrev maskOf (i : Tm BitMap Γ (.val .uint)) : Tm BitMap Γ (.val .uint) :=
  bin .shl rfl (lit 1) (bin .band rfl i (lit 255))
abbrev bucketOf (i : Tm BitMap Γ (.val .uint)) : Tm BitMap Γ (.val .uint) :=
  bin .div rfl i (lit 256)
abbrev now (k : Tm BitMap Γ (.val .uint)) : Tm BitMap Γ (.val .uint) :=
  .app2 .find (.app0 .storage) (cell k)
abbrev before (o : Idx Γ .old) (k : Tm BitMap Γ (.val .uint)) : Tm BitMap Γ (.val .uint) :=
  .app2 .find (.pvS o) (cell k)
end Spec

/-- `requires true; ensures _data[i / 256] == \old(_data[i / 256]) | 1 << (i & 255);
assignable _data[i / 256];` for `set(i)`. -/
theorem set_total :
    TotalSpec (call_part% 1 setCall) (call_part% 2 setCall) cdlIn![uint i]{ true }
      (.eq (now (bucketOf (.pvV (.there (.there .here)))))
        (bin .bor rfl (before (.there .here) (bucketOf (.pvV (.there (.there .here)))))
          (maskOf (.pvV (.there (.there .here))))))
      cdlIn![uint i, old, oldNet]{
        ∀ uint b; (¬ b = i / 256 → find(storage, _data[b]) = find(old, _data[b])) } := by
  refine ⟨FunContract.ofValid' (args := call_part% 0 setCall) ?_, fun _ h => absurd trivial h⟩
  bm_written
/-- `requires true; ensures _data[i / 256] == \old(_data[i / 256]) & ~(1 << (i & 255));
assignable _data[i / 256];` for `unset(i)`. -/
theorem unset_total :
    TotalSpec (call_part% 1 unsetCall) (call_part% 2 unsetCall) cdlIn![uint i]{ true }
      (.eq (now (bucketOf (.pvV (.there (.there .here)))))
        (bin .band rfl (before (.there .here) (bucketOf (.pvV (.there (.there .here)))))
          (.app1 (.unop .bnot rfl) (maskOf (.pvV (.there (.there .here)))))))
      cdlIn![uint i, old, oldNet]{
        ∀ uint b; (¬ b = i / 256 → find(storage, _data[b]) = find(old, _data[b])) } := by
  refine ⟨FunContract.ofValid' (args := call_part% 0 unsetCall) ?_, fun _ h => absurd trivial h⟩
  bm_written
/-- `requires true; ensures \result == (\old(_data[i / 256]) & 1 << (i & 255) != 0);
assignable \nothing;` (of `_data`) for `get(i)`. -/
theorem get_total :
    TotalSpec (call_part% 1 getCall) (call_part% 2 getCall) cdlIn![uint i]{ true }
      (.eq (.pvV .here)
        (bin .neB rfl (bin .band rfl
          (before (.there (.there .here)) (bucketOf (.pvV (.there (.there (.there .here))))))
          (maskOf (.pvV (.there (.there (.there .here)))))) (lit 0)))
      cdlIn![uint i, old, oldNet, bool r]{
        ∀ uint b; find(storage, _data[b]) = find(old, _data[b]) } := by
  refine ⟨FunContract.ofValid' (args := call_part% 0 getCall) ?_, fun _ h => absurd trivial h⟩
  sol_symex
  intro σ i _
  bm_steps
  refine ⟨?_, fun b => ?_⟩ <;> (bm_eq; rfl)

/-! ## Membership, of runs that return -/
/-- A modality below quantifiers and premises, read as a run that returns: no
halt is accepted, `exhausted` neither. -/
def Returns : {Γ : Ctx} → State BitMap Γ → Fml BitMap Γ → Prop
  | _, σ, .all _ p φ => ∀ v : p.Denote, Returns (σ.push (t := .val p) v) φ
  | _, σ, .imp φ ψ => holds σ φ → Returns σ ψ
  | _, σ, .modal _ P κ φ =>
      ∃ o, Prog.run σ P = .ok o ∧ ∃ o', Frames.run o.st κ = .ok o' ∧ holds o'.st φ
  | _, _, _ => False
/-- A diamond whose program has no statement that can exhaust
(`TotalRecursion.Unbounded`) is a run that returns. -/
theorem returns {Γ Γ' : Ctx} {P : Prog BitMap Γ Γ'} {φ : Fml BitMap Γ'} {σ : State BitMap Γ}
    (h : TotalRecursion.Unbounded P P) (hd : holds σ (.modal .diamond P .nil φ)) :
    Returns σ (.modal .diamond P .nil φ) := by
  obtain ⟨o, ho, hp⟩ := h.returns (k := Out.st) (p := (holds · φ)) (σ := σ) (by
    rw [holds_modal_iff, Prog.runSt] at hd
    cases hr : Prog.run σ P with
    | ok o => rw [hr] at hd; exact hd
    | error e => rw [hr] at hd; exact hd)
  exact ⟨o, ho, _, rfl, hp⟩
local macro "bm_unbounded" : tactic => `(tactic| repeat first
  | exact .nil | refine .own rfl ?_ | refine .call ?_ ?_)
/-- A write to `i`'s word that keeps the other bits keeps every other index. -/
theorem member_write (st : Storage BitMap) {i j w : Word}
    (h : ¬ bit i = bit j → member w j = member (readAt st (bucket i)) j) (hne : ¬ i = j) :
    member (readAt (writeAt st (bucket i) w) (bucket j)) j = member (readAt st (bucket j)) j := by
  by_cases hb : bucket j = bucket i
  · rw [hb, read_write, h fun hc => hne (eq_of_bucket_bit hb.symm hc)]
  · rw [read_write_ne _ _ hb]
theorem returns_all {p : PrimTy} {x : Var} {Γ' : Ctx} {P : Prog BitMap [.val p] Γ'}
    {φ : Fml BitMap Γ'} (hP : TotalRecursion.Unbounded P P)
    (h : Fml.Valid (C := BitMap) (.all x p (.modal .diamond P .nil φ))) (σ : State BitMap []) :
    Returns σ (.all x p (.modal .diamond P .nil φ)) := fun v => returns hP (h σ v)
theorem returns_imp {p q : PrimTy} {x y : Var} {Γ' : Ctx} {P : Prog BitMap [.val q, .val p] Γ'}
    {φ : Fml BitMap Γ'} {ψ : Fml BitMap [.val q, .val p]} (hP : TotalRecursion.Unbounded P P)
    (h : Fml.Valid (C := BitMap) (.all x p (.all y q (.imp ψ (.modal .diamond P .nil φ))))) (σ : State BitMap []) :
    Returns σ (.all x p (.all y q (.imp ψ (.modal .diamond P .nil φ)))) :=
  fun v w hψ => returns hP (h σ v w hψ)
/-- After `set(i)`, `get(i)` is true. -/
theorem set_get (σ : State BitMap []) :
    Returns σ dl!{ ⟨ set(i); bool r = get(i); ⟩ r == true } := by
  refine returns_all (by bm_unbounded) ?_ σ
  sol_symex; intro σ i; bm_steps; bm_eq
  rw [read_write, member_set]; simp
/-- After `unset(i)`, `get(i)` is false. -/
theorem unset_get (σ : State BitMap []) :
    Returns σ dl!{ ⟨ unset(i); bool r = get(i); ⟩ r == false } := by
  refine returns_all (by bm_unbounded) ?_ σ
  sol_symex; intro σ i; bm_steps; bm_eq
  rw [read_write, member_clear]; simp
/-- `set(i)` keeps `get(j)` for every other `j`, in the same bucket or not. -/
theorem set_get_other (σ : State BitMap []) :
    Returns σ dl!{ i != j → ⟨ bool a = get(j); set(i); bool r = get(j); ⟩ r == a } := by
  refine returns_imp (by bm_unbounded) ?_ σ
  sol_symex; intro σ j i h; bm_steps; bm_eq
  exact member_write _ (fun h => by simp [member_set, h]) fun e => h (by bm_eq; exact e)
/-- `unset(i)` keeps `get(j)` for every other `j`, in the same bucket or not. -/
theorem unset_get_other (σ : State BitMap []) :
    Returns σ dl!{ i != j → ⟨ bool a = get(j); unset(i); bool r = get(j); ⟩ r == a } := by
  refine returns_imp (by bm_unbounded) ?_ σ
  sol_symex; intro σ j i h; bm_steps; bm_eq
  exact member_write _ (fun h => by simp [member_clear, h]) fun e => h (by bm_eq; exact e)

/-! ## The targets of the port -/
/-- A target down to an equation of words, by the strategy and `bm_steps`. -/
local macro "bm_leaf" : tactic => `(tactic| (sol_derive; sol_leaf; intro σ i; try intro _) <;> bm_steps)
theorem setGetTarget_proves : ⊢ setGetTarget := by
  bm_leaf; bm_eq; rw [read_write, member_set]; simp
theorem unsetGetTarget_proves : ⊢ unsetGetTarget := by
  bm_leaf; bm_eq; rw [read_write, member_clear]; simp
theorem setTarget_proves : ⊢ setTarget := by
  bm_leaf; intro b hb; bm_frame hb
theorem unsetTarget_proves : ⊢ unsetTarget := by
  bm_leaf; intro b hb; bm_frame hb

/-- The port's four targets marked unknown are derivable. -/
theorem port_targets : (⊢ setGetTarget) ∧ (⊢ unsetGetTarget) ∧ (⊢ setTarget) ∧ (⊢ unsetTarget) :=
  ⟨setGetTarget_proves, unsetGetTarget_proves, setTarget_proves, unsetTarget_proves⟩

/-! ## Control -/
/-- `set(i)` does not keep the word of its own bucket: a run returns with
another word there. -/
theorem set_changes_word :
    ¬ (⊨ᶠ dl!{ b = i / 256 → v == _data[b] → [ set(i); ] _data[b] == v }) := by
  sol_refute

/-- info: 'Solidity.Examples.TotalSpecs.BitMap.set_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms set_total
/-- info: 'Solidity.Examples.TotalSpecs.BitMap.unset_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unset_total
/-- info: 'Solidity.Examples.TotalSpecs.BitMap.get_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms get_total
/-- info: 'Solidity.Examples.TotalSpecs.BitMap.set_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms set_get
/-- info: 'Solidity.Examples.TotalSpecs.BitMap.unset_get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unset_get
/-- info: 'Solidity.Examples.TotalSpecs.BitMap.set_get_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms set_get_other
/-- info: 'Solidity.Examples.TotalSpecs.BitMap.unset_get_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unset_get_other
/-- info: 'Solidity.Examples.TotalSpecs.BitMap.port_targets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms port_targets
/-- info: 'Solidity.Examples.TotalSpecs.BitMap.set_changes_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms set_changes_word

end Solidity.Examples.TotalSpecs.BitMap
