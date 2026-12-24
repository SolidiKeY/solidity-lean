import Solidity.Examples.Benchmark.MemoryAlgorithms.IsSorted
import Solidity.Examples.TotalSpecs.Support
import Solidity.Taclets.Loops.LoopRun

/-!
# Total specification of `isSorted`

Proved on the typed run by induction on the remaining length (`exists_stop`), not by the closer.

* `isSorted_returns`: on a set `xs` of any length the call returns, `true` exactly when every
  adjacent pair is ordered; `short_true`: lengths `0` and `1`; `lastDescent_false`: the control.
* `next_noOverflow`: `i + 1` is in range at every loop head, whatever the length.
* `isSorted_total` requires `isSet`, the guard `spec!{ isSorted }` assumes (`Fml.refInputs`); with
  `requires true` it is false (`true_not_total`): a memory local may be unset (decision 17').
  The diamond accepts `exhausted` (decision 15), but no run ends so (`isSorted_notExhausted`).
* `isSorted_keeps`: storage and heap are kept, at run level: a frame formula reads no old heap
  (`Olds` is storage and ledger), and there is no state variable to compare.
* `correctnessTarget_valid`: the target the port records as unknown is valid (`⊨ᶠ`, no derivation).
* `adjacent_iff_pairs`: the adjacent form is the all-pairs `requires` of `BinarySearch`, `PairSum`.
-/

namespace Solidity.Examples.TotalSpecs.IsSorted

open scoped Scoped
open Solidity.Examples.Benchmark.MemoryAlgorithms.IsSorted
local instance : InContract := ⟨IsSorted⟩
variable {C : Contract} {Γ : Ctx}

/-- `uint[]`. -/
abbrev Arr : RefTy := .array (.prim .uint)

/-! ## The array and its order -/

/-- The elements of `xs`. -/
def elems {H : HTy} (hp : Heap H) (r : HRef H Arr) : List PrimTy.uint.Denote :=
  (hp.get r : {l : List PrimTy.uint.Denote // l.length < 2 ^ 256}).1

/-- `xs[j]`, `0` out of bounds. -/
def elem {H : HTy} (hp : Heap H) (r : HRef H Arr) (j : Nat) : Int :=
  ((elems hp r)[j]?.map (·.1)).getD 0

/-- Every adjacent pair is ordered. -/
def Adjacent {H : HTy} (hp : Heap H) (r : HRef H Arr) : Prop :=
  ∀ j, j + 1 < hp.len r .dyn → elem hp r j ≤ elem hp r (j + 1)

/-- …exactly when every pair of indices is ordered. -/
theorem adjacent_pairs {H : HTy} (hp : Heap H) (r : HRef H Arr) :
    Adjacent hp r ↔ ∀ i j, i < j ∧ j < hp.len r .dyn → elem hp r i ≤ elem hp r j := by
  refine ⟨fun h i j hj => ?_, fun h j hj => h j (j + 1) ⟨Nat.lt_succ_self j, hj⟩⟩
  induction j with
  | zero => omega
  | succ j ih =>
    exact if e : i = j then e ▸ h j hj.2 else Int.le_trans (ih (by omega)) (h j hj.2)

/-- What the loop's guard says of `i = k`. -/
abbrev Go {H : HTy} (hp : Heap H) (r : HRef H Arr) (k : Nat) : Prop :=
  k + 1 < hp.len r .dyn ∧ elem hp r k ≤ elem hp r (k + 1)

/-- **The scan stops**, by induction on the remaining length `n - i`: at a `K` below which every
pair is ordered, and which is the last index or a descent. -/
theorem exists_stop (a : Nat → Int) (n : Nat) : ∀ m i, n - i = m → (i = 0 ∨ i < n) →
    (∀ j, j < i → a j ≤ a (j + 1)) →
    ∃ K, (K = 0 ∨ K < n) ∧ (∀ j, j < K → a j ≤ a (j + 1)) ∧ (K + 1 < n → ¬ a K ≤ a (K + 1))
  | 0, i, _, hi, h => ⟨i, hi, h, fun _ => by omega⟩
  | m + 1, i, _, hi, h => by
    by_cases hg : i + 1 < n ∧ a i ≤ a (i + 1)
    · exact exists_stop a n m (i + 1) (by omega) (.inr hg.1) fun j hj =>
        (Nat.lt_succ_iff_lt_or_eq.1 hj).elim (h j) fun e => e ▸ hg.2
    · exact ⟨i, hi, h, fun h1 h2 => hg ⟨h1, h2⟩⟩

/-- `k` is a `uint`; sealed, so no check unfolds the bound. -/
@[irreducible] def Fits (k : Nat) : Prop := k < 2 ^ 256
theorem fits_iff {k : Nat} : Fits k ↔ PrimTy.uint.inRange k = true := by
  unfold Fits; simp only [PrimTy.inRange, decide_eq_true_eq]; omega
theorem Fits.le {j k : Nat} (h : Fits k) (hj : j ≤ k) : Fits j := by
  unfold Fits at *; exact Nat.lt_of_le_of_lt hj h
theorem fits_len {H : HTy} (hp : Heap H) (r : HRef H Arr) : Fits (hp.len r .dyn) := by
  unfold Fits; exact hp.len_dyn_lt r
theorem fits_one : Fits 1 := fits_iff.2 rfl

theorem Fits.next {n k : Nat} (hn : Fits n) (hk : k = 0 ∨ k < n) : Fits (k + 1) :=
  hk.elim (fun h => h ▸ fits_one) hn.le
theorem exists_word (k : Nat) :
    ∃ w : PrimTy.uint.Denote, Fits k → PrimTy.uint.ofInt? k = some w ∧ w.1 = k :=
  if h : PrimTy.uint.inRange k = true then
    ⟨⟨k, h⟩, fun _ => ⟨by simp only [PrimTy.ofInt?, h, dite_true], rfl⟩⟩
  else ⟨PrimTy.dflt .uint, fun h' => absurd (fits_iff.1 h') h⟩

/-- `k` as a `uint`, where it fits; opaque to the kernel. -/
noncomputable def word (k : Nat) : PrimTy.uint.Denote := (exists_word k).choose
theorem ofInt_word {k : Nat} (h : Fits k) : PrimTy.uint.ofInt? k = some (word k) :=
  ((exists_word k).choose_spec h).1
theorem word_val {k : Nat} (h : Fits k) : (word k).1 = k := ((exists_word k).choose_spec h).2
theorem ofInt_none {k : Nat} (h : ¬ Fits (k + 1)) : PrimTy.uint.ofInt? ((k : Int) + 1) = none := by
  show PrimTy.uint.ofInt? ((k + 1 : Nat) : Int) = none
  simp only [PrimTy.ofInt?, dif_neg fun h' => h (fits_iff.2 h')]
theorem uint_nat (v : PrimTy.uint.Denote) : v.1 = v.1.toNat :=
  (Int.toNat_of_nonneg (PrimTy.uint_nonneg v)).symm

/-- A quantifier over `uint` ranges over the indices, where the others satisfy `P` anyway. -/
theorem forall_uint {P : Nat → Prop} (h : ∀ j, ¬ Fits j → P j) :
    (∀ v : PrimTy.uint.Denote, P v.1.toNat) ↔ ∀ j, P j := by
  refine ⟨fun h' j => (Classical.em (Fits j)).elim (fun hj => ?_) (h j), fun h' v => h' _⟩
  have := h' (word j); rwa [word_val hj] at this

/-! ## The expressions of the scan -/

/-- `i`, `i + 1`, `xs.length`, `xs[v]`. -/
abbrev loc (i : Idx Γ (.val .uint)) : Val C Γ .uint := .simple (.local i)
abbrev next (i : Idx Γ (.val .uint)) : Val C Γ .uint :=
  .binop .add rfl rfl (loc i) (.simple (.lit 1 rfl))
abbrev len (x : Idx Γ (.mem Arr)) : Val C Γ .uint := .mlen (.var x rfl) rfl
abbrev elt (x : Idx Γ (.mem Arr)) (v : Val C Γ .uint) : Val C Γ .uint :=
  .readMem (.index .dyn (.var x rfl) v)

/-- `i + 1 < xs.length`, `xs[i] <= xs[i + 1]`, and the loop's guard, their conjunction. -/
abbrev inside (i : Idx Γ (.val .uint)) (x : Idx Γ (.mem Arr)) : Val C Γ .bool :=
  .binop .lt rfl rfl (next i) (len x)
abbrev ordered (i : Idx Γ (.val .uint)) (x : Idx Γ (.mem Arr)) : Val C Γ .bool :=
  .binop .le rfl rfl (elt x (loc i)) (elt x (next i))
abbrev guard (i : Idx Γ (.val .uint)) (x : Idx Γ (.mem Arr)) : Val C Γ .bool :=
  .binop .and rfl rfl (inside i x) (ordered i x)
section Eval
variable {τ : State C Γ} {i : Idx Γ (.val .uint)} {x : Idx Γ (.mem Arr)} {r : HRef τ.H Arr}
  {k : Nat}
section Cmp
variable {a b : Val C Γ .uint} {u v : PrimTy.uint.Denote} {m n : Nat} (ha : a.evalT τ = .ok u)
  (hb : b.evalT τ = .ok v)
include ha hb
theorem le_run :
    (Val.binop .le rfl rfl a b : Val C Γ .bool).evalT τ = .ok (decide (u.1 ≤ v.1)) := by
  simp only [Val.evalT, ha, hb]; rfl
theorem lt_run (hu : u.1 = m) (hv : v.1 = n) :
    (Val.binop .lt rfl rfl a b : Val C Γ .bool).evalT τ = .ok (decide (m < n)) := by
  simp only [Val.evalT, ha, hb, ← Int.ofNat_lt, ← hu, ← hv]; rfl
theorem ge_run (hu : u.1 = m) (hv : v.1 = n) :
    (Val.binop .ge rfl rfl a b : Val C Γ .bool).evalT τ = .ok (decide (n ≤ m)) := by
  simp only [Val.evalT, ha, hb, ← Int.ofNat_le, ← hu, ← hv]; rfl
end Cmp

/-- `&&` skips its second operand where the first is false. -/
theorem and_run {a b : Val C Γ .bool} {p q : Prop} [Decidable p] [Decidable q]
    (ha : a.evalT τ = .ok (decide p)) (hb : p → b.evalT τ = .ok (decide q)) :
    (Val.binop .and rfl rfl a b : Val C Γ .bool).evalT τ = .ok (decide (p ∧ q)) := by
  by_cases h : p
  · simp only [Val.evalT, ha, hb h, h, true_and]; rfl
  · simp only [Val.evalT, ha, h, false_and, decide_false]; rfl
theorem next_run (hi : (TEnv.get i τ.env : PrimTy.uint.Denote).1 = k) (hk : Fits (k + 1)) :
    (next i).evalT τ = .ok (word (k + 1)) := by
  show TRes.ofOpt (PrimTy.uint.ofInt? ((TEnv.get i τ.env : PrimTy.uint.Denote).1 + 1)) = _
  rw [hi]; exact congrArg TRes.ofOpt (ofInt_word hk)

/-- The guard, `xs` unset: reading its length reverts. -/
theorem guard_unset (hx : TEnv.get x τ.env = none)
    (hi : (TEnv.get i τ.env : PrimTy.uint.Denote).1 = k) (hk : Fits (k + 1)) :
    (guard i x).evalT τ = .error .revert := by
  have h : (inside i x).evalT τ = .error .revert := by
    show ((next i).evalT τ >>= fun u => ((MPath.var x rfl).mvalT τ >>= fun r =>
      pure (τ.heap.lenU r)) >>= fun v => TRes.ofOpt (some (decide (u.1 < v.1)))) = _
    unfold MPath.mvalT; rw [next_run hi hk, hx]; rfl
  simp only [Val.evalT] at h ⊢; rw [h]; rfl

/-- A formula reads a program condition as the run does (`Val.lower_evalT`). -/
theorem holds_lower {v : Val C Γ .bool} {p : Prop} [Decidable p] (h : v.evalT τ = .ok (decide p)) :
    holds τ (.eq v.lower (.app0 (.lit (p := .bool) true))) ↔ p := by
  have e := Val.lower_evalT τ v; rw [h] at e
  have e : v.lower.denote τ = some (decide p) := Tm.denote_eval (s := .val .bool) τ v.lower _ e
  rw [holds_eq, e]
  exact ⟨fun h => of_decide_eq_true (Option.some.inj h), fun h => congrArg some (decide_eq_true h)⟩
variable (hx : TEnv.get x τ.env = some r)
include hx
theorem len_run : (len x).evalT τ = .ok (τ.heap.lenU r) := by
  show ((MPath.var x rfl).mvalT τ >>= fun r => pure (τ.heap.lenU r)) = _
  unfold MPath.mvalT; rw [hx]; rfl
theorem elt_run {v : Val C Γ .uint} {w : PrimTy.uint.Denote}
    (hv : v.evalT τ = .ok w) (hw : w.1 = k) (hk : k < τ.heap.len r .dyn) :
    ∃ e : PrimTy.uint.Denote, (elt x v).evalT τ = .ok e ∧ e.1 = elem τ.heap r k := by
  have e : τ.heap.len r .dyn = (elems τ.heap r).length := by
    unfold Heap.len; rw [MObj.elems_dyn]; rfl
  rw [e] at hk; refine ⟨(elems τ.heap r)[k], ?_, ?_⟩
  · show (((MPath.var x rfl).mvalT τ >>= fun r => v.evalT τ >>= fun k =>
      pure (MAddr.index r .dyn k)) >>= fun a => TRes.ofOpt (τ.heap.readAddr a)) = _
    unfold MPath.mvalT; rw [hx, hv]
    show TRes.ofOpt (τ.heap.index r .dyn w) = _
    unfold Heap.index; rw [MObj.elems_dyn, hw]
    exact congrArg TRes.ofOpt (List.getElem?_eq_getElem hk)
  · simp only [elem, List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some]

/-- `xs[a] <= xs[b]`, both in bounds. -/
theorem le_elt_run {a b : Val C Γ .uint} {u v : PrimTy.uint.Denote} {m n : Nat}
    (ha : a.evalT τ = .ok u) (hb : b.evalT τ = .ok v) (hu : u.1 = m) (hv : v.1 = n)
    (hm : m < τ.heap.len r .dyn) (hn : n < τ.heap.len r .dyn) :
    (Val.binop .le rfl rfl (elt x a) (elt x b) : Val C Γ .bool).evalT τ =
      .ok (decide (elem τ.heap r m ≤ elem τ.heap r n)) := by
  obtain ⟨_, h1, e1⟩ := elt_run hx ha hu hm
  obtain ⟨_, h2, e2⟩ := elt_run hx hb hv hn
  rw [le_run h1 h2, e1, e2]
variable (hi : (TEnv.get i τ.env : PrimTy.uint.Denote).1 = k)
include hi
theorem ordered_run (hk : k + 1 < τ.heap.len r .dyn) :
    (ordered i x).evalT τ = .ok (decide (elem τ.heap r k ≤ elem τ.heap r (k + 1))) :=
  have hf : Fits (k + 1) := (fits_len τ.heap r).le (Nat.le_of_lt hk)
  le_elt_run hx (a := loc i) rfl (next_run hi hf) hi (word_val hf) (Nat.lt_of_succ_lt hk) hk

/-- The guard, `xs` set. -/
theorem guard_run (hk : Fits (k + 1)) : (guard i x).evalT τ = .ok (decide (Go τ.heap r k)) :=
  and_run (lt_run (next_run hi hk) (len_run hx) (word_val hk) rfl) (ordered_run hx hi)

/-- `i + 1 < xs.length` in a formula, also where `i + 1` overflows: it is false there. -/
theorem inside_holds : holds τ (.eq (inside i x).lower (.app0 (.lit (p := .bool) true))) ↔
    k + 1 < τ.heap.len r .dyn := by
  by_cases hk : Fits (k + 1)
  · exact holds_lower (lt_run (next_run hi hk) (len_run hx) (word_val hk) rfl)
  · refine ⟨fun h => ?_, fun h => absurd ((fits_len τ.heap r).le (Nat.le_of_lt h)) hk⟩
    have h : ((PrimTy.uint.ofInt? ((TEnv.get i τ.env : PrimTy.uint.Denote).1 + 1)).bind fun u =>
      binopT .lt rfl u ((len x).lower.denote τ)) = some true := h
    rw [hi, ofInt_none hk] at h; cases h
omit hi

/-- `∀ uint j; (j + 1 < xs.length → xs[j] <= xs[j + 1])`. -/
abbrev adjF (x : Idx Γ (.mem Arr)) : Fml C Γ :=
  .all (.ofName "j") .uint (.imp (.eq (inside .here x.there).lower (.app0 (.lit (p := .bool) true)))
    (.eq (ordered .here x.there).lower (.app0 (.lit (p := .bool) true))))
theorem adjF_holds : holds τ (adjF x) ↔ Adjacent τ.heap r := by
  refine Iff.trans (forall_congr' fun v => ?_)
    (forall_uint fun j hf hj => absurd ((fits_len τ.heap r).le (by omega)) hf)
  exact imp_congr_ctx
    (inside_holds (τ := τ.push (t := .val .uint) v) (i := .here) (x := .there x) hx (uint_nat v))
    fun hj => holds_lower (ordered_run (τ := τ.push (t := .val .uint) v) (i := .here)
      (x := .there x) hx (uint_nat v) hj)
end Eval

/-- **On a set array the adjacent form, which the port's two clauses state, is the all-pairs form**,
which `BinarySearch` and `PairSum` require. -/
theorem adjacent_iff_pairs (σ : State IsSorted [.mem Arr]) (r : HRef σ.H Arr)
    (hr : σ.env.1 = some r) :
    holds σ cdlIn![uint[] memory xs]{ ∀ uint j; (j + 1 < xs.length → xs[j] <= xs[j + 1]) } ↔
      holds σ cdlIn![uint[] memory xs]{
        ∀ uint i; ∀ uint j; (i < j ∧ j < xs.length → xs[i] <= xs[j]) } := by
  have hn := fits_len σ.heap r
  refine (adjF_holds (x := .here) hr).trans ((adjacent_pairs σ.heap r).trans (Iff.symm ?_))
  refine Iff.trans (forall_congr' fun u => Iff.trans (forall_congr' fun v => ?_)
    (forall_uint fun j hf hj => absurd (hn.le (by omega)) hf))
    (forall_uint (P := fun i => ∀ j, i < j ∧ j < σ.heap.len r .dyn →
      elem σ.heap r i ≤ elem σ.heap r j) fun i hf j hj => absurd (hn.le (by omega)) hf)
  let τ := (σ.push (t := .val .uint) u).push (t := .val .uint) v
  have hx : TEnv.get (.there (.there .here)) τ.env = some r := hr
  exact imp_congr_ctx (and_congr
      (holds_lower (τ := τ) (lt_run (a := loc (.there .here)) (b := loc .here) rfl rfl
        (uint_nat u) (uint_nat v)))
      (holds_lower (τ := τ) (lt_run (a := loc .here) rfl (len_run hx) (uint_nat v) rfl)))
    fun h => holds_lower (le_elt_run hx (a := loc (.there .here)) (b := loc .here) rfl rfl
      (uint_nat u) (uint_nat v) (Nat.lt_trans h.1 h.2) h.2)

/-! ## The run -/

def call : Fml IsSorted [.mem Arr] := cdlIn![uint[] memory xs]{ [ bool r = isSorted(xs); ] true }

/-- The body of `isSorted`, and the state it is entered in. -/
abbrev body := call_part% 2 call
abbrev entry (σ : State IsSorted [.mem Arr]) := (CallRet.enterT (call_part% 1 call) σ).st
theorem cons_ok {Γ₁ Γ₂ : Ctx} {σ : State C Γ} {s : Stmt C Γ Γ₁} {P : Prog C Γ₁ Γ₂}
    (o : Out C σ.H Γ₁) {o' : Out C o.st.H Γ₂} {o'' : Out C σ.H Γ₂} (h : s.run σ = .ok o)
    (h' : Prog.run o.st P = .ok o') (e : o''.st = o'.st) : Prog.run σ (.cons s P) = .ok o'' := by
  rw [Prog.run_cons_ok h, h']
  exact congrArg Except.ok (Out.eq_of_st e.symm)
/-- The state at the loop's head with `i` at `k`. -/
noncomputable def head (υ : State C Γ) (k : Nat) : Out C υ.H (.val .uint :: Γ) :=
  ⟨υ.push (t := .val .uint) (word k), List.prefix_refl _⟩
theorem head_zero (υ : State C Γ) (y : Var) :
    (Stmt.declLocal .uint y (some (.simple (.lit 0 rfl)))).run υ = .ok (head υ 0) := by
  unfold head; rw [show word 0 = _ from Subtype.ext (a2 := PrimTy.dflt .uint)
    (word_val (fits_one.le (Nat.zero_le 1)))]; rfl

abbrev bump : Prog C (.val .uint :: Γ) (.val .uint :: Γ) :=
  .cons (.incDec .postInc rfl (.local .here)) .nil

/-- The loop's body and guard, as `Stmt.run_loop` iterates them. -/
abbrev turn (υ : State C Γ) (o : Out C υ.H (.val .uint :: Γ)) :
    TRes (Out C υ.H (.val .uint :: Γ)) :=
  (Prog.run o.st bump).map fun o' => ⟨o'.st.drop (bump (C := C) (Γ := Γ)).ext, o.ext.trans o'.ext⟩
abbrev test (υ : State C Γ) (x : Idx Γ (.mem Arr)) (o : Out C υ.H (.val .uint :: Γ)) : TRes Bool :=
  (guard .here (.there x)).evalT o.st

theorem bump_run {υ : State C Γ} {k : Nat} (hk : Fits (k + 1)) :
    Prog.run (head υ k).st bump = .ok (head υ (k + 1)) := by
  refine cons_ok (σ := (head υ k).st) (head υ (k + 1)) ?_ (Prog.run_nil (head υ (k + 1)).st) rfl
  have e : bumpT .postInc .uint (PrimTy.key (word k)) = some (word (k + 1)) := by
    show PrimTy.uint.ofInt? ((word k).1 + 1) = _
    rw [word_val (hk.le (Nat.le_succ k))]; exact ofInt_word hk
  have g : TEnv.get (.here : Idx (.val .uint :: Γ) _) (head υ k).st.env = word k := rfl
  show (do pure (← (OpLoc.local .here : OpLoc C (.val .uint :: Γ) .uint).bumpT
    (head υ k).st .postInc).1 : TRes _) = _
  simp only [OpLoc.bumpT, g, e]; rfl
section Heads
variable {υ : State C Γ} {x : Idx Γ (.mem Arr)} {r : HRef υ.H Arr} (hx : TEnv.get x υ.env = some r)
include hx

/-- One turn of the loop. -/
theorem head_step {k : Nat} (hk : Fits (k + 1)) : TLoop.step (turn υ) (test υ x) (head υ k) =
    if Go υ.heap r k then .inl (head υ (k + 1)) else .inr (.ok (head υ k)) := by
  have ht : test υ x (head υ k) = .ok (decide (Go υ.heap r k)) :=
    guard_run (τ := (head υ k).st) (r := r) hx (word_val (hk.le (Nat.le_succ k))) hk
  have hb : turn υ (head υ k) = .ok (head υ (k + 1)) := congrArg (Except.map _) (bump_run hk)
  by_cases h : Go υ.heap r k
  · simp only [TLoop.step, ht, hb, if_pos h, decide_eq_true h]
  · simp only [TLoop.step, ht, if_neg h, decide_eq_false h]

/-- **`i + 1` never overflows**: at every head the loop reaches from `i = 0` (or an `i` below the
length), `i` is `0` or below the length, and `i + 1`, which the guard, the second read, `i++` and
the `return` compute, is in range. -/
theorem next_noOverflow {o} : ∀ m k, (k = 0 ∨ k < υ.heap.len r .dyn) →
    TLoop.iterN (turn υ) (test υ x) m (head υ k) = .inl o →
    ∃ k, o = head υ k ∧ (k = 0 ∨ k < υ.heap.len r .dyn) ∧
      ∃ w : PrimTy.uint.Denote, (next .here).evalT o.st = .ok w ∧ w.1 = (k + 1 : Nat)
  | 0, k, hk, h => by
    have hf := (fits_len υ.heap r).next hk
    cases h
    exact ⟨k, rfl, hk, _, next_run (word_val (hf.le (Nat.le_succ k))) hf, word_val hf⟩
  | m + 1, k, hk, h => by
    unfold TLoop.iterN at h
    rw [head_step hx ((fits_len υ.heap r).next hk)] at h
    by_cases hg : Go υ.heap r k
    · rw [if_pos hg] at h; exact next_noOverflow m (k + 1) (.inr hg.1) h
    · rw [if_neg hg] at h; cases h
end Heads

/-- `isSorted` returns `b` from the frame `σ`, and leaves `σ` as it was but for `b`. -/
def Returns (σ : State IsSorted [.mem Arr]) (b : Bool) : Prop :=
  (Prog.run (entry σ) body).map (fun o => o.st.drop body.ext) = .ok (σ.push (t := .val .bool) b)

section Set
variable (σ : State IsSorted [.mem Arr]) (r : HRef σ.H Arr) (hr : σ.env.1 = some r)
include hr
open Classical in
theorem body_run (b : Bool) : ∃ K, Prog.run (σ.push (t := .val .bool) b) body =
      .ok (head (σ.push (t := .val .bool) (decide (Adjacent σ.heap r))) K) := by
  obtain ⟨K, hK, hbelow, hstop⟩ :=
    exists_stop (elem σ.heap r) (σ.heap.len r .dyn) _ 0 rfl (.inl rfl) nofun
  have hf := (fits_len σ.heap r).next hK
  have hd : decide (Adjacent σ.heap r) = decide (σ.heap.len r .dyn ≤ K + 1) :=
    decide_eq_decide.2 ⟨fun h => Nat.le_of_not_lt fun h' => hstop h' (h K h'),
      fun h j hj => hbelow j (by omega)⟩
  let υ := σ.push (t := .val .bool) b
  let υ' := σ.push (t := .val .bool) (decide (Adjacent σ.heap r))
  refine ⟨K, cons_ok (σ := υ) (head υ 0) (o' := head υ' K) (head_zero υ _)
    (cons_ok (σ := (head υ 0).st) (head υ K) (o' := head υ' K) ?_
      (cons_ok (σ := (head υ K).st) (head υ' K) ?_ (Prog.run_nil (head υ' K).st) rfl) rfl) rfl⟩
  · have hs {k} := head_step (υ := υ) (x := .there .here) (r := r) (k := k) hr
    exact TLoop.run_of_steps (body := turn υ) (c := test υ (.there .here)) (head υ) K
      (fun k hk => (hs (hf.le (by omega))).trans
        (if_pos ⟨show k + 1 < σ.heap.len r .dyn by omega, hbelow k hk⟩))
      ((hs hf).trans (if_neg fun h => hstop h.1 h.2))
  · show _ = Except.ok (head (σ.push (t := .val .bool) (decide (Adjacent σ.heap r))) K)
    rw [hd]
    have hv := ge_run (next_run (τ := (head υ K).st) (i := .here) (k := K)
      (word_val (hf.le (Nat.le_succ K))) hf)
      (len_run (τ := (head υ K).st) (x := .there (.there .here)) (r := r) hr) (word_val hf) rfl
    show (do pure ⟨(head υ K).st.setLocal (.there .here) (← (Val.binop .ge rfl rfl (next .here)
      (len (.there (.there .here)))).evalT (head υ K).st), List.prefix_refl _⟩ :
        TRes (Out IsSorted σ.H _)) = _
    rw [hv]; rfl

/-- **`isSorted` always returns, `true` exactly on an ordered array**, whatever the length. -/
theorem isSorted_returns : ∃ b, Returns σ b ∧ (b = true ↔ Adjacent σ.heap r) := by
  classical exact (body_run σ r hr (PrimTy.dflt .bool)).elim fun _ h =>
    ⟨_, (congrArg (Except.map _) h).trans rfl, decide_eq_true_iff⟩

/-- The lengths `0` and `1`: `true`. -/
theorem short_true (hl : σ.heap.len r .dyn = 0 ∨ σ.heap.len r .dyn = 1) : Returns σ true := by
  obtain ⟨b, h, hb⟩ := isSorted_returns σ r hr; exact hb.2 (fun j hj => by omega) ▸ h

/-- **Storage and heap are kept**, with the ledger, the funds and the transaction (`State.glob`). -/
theorem isSorted_keeps : ∃ τ,
    (Prog.run (entry σ) body).map (fun o => o.st.drop body.ext) = .ok τ ∧ τ.glob = σ.glob :=
  have ⟨_, h, _⟩ := isSorted_returns σ r hr
  ⟨_, h, rfl⟩
end Set

/-- On an unset `xs` the first guard reverts. -/
theorem unset_reverts (σ : State IsSorted [.mem Arr]) (hx : σ.env.1 = none) :
    Prog.run (entry σ) body = .error .revert := by
  let υ := σ.push (t := .val .bool) (PrimTy.dflt .bool)
  have ht : test υ (.there .here) (head υ 0) = .error .revert :=
    guard_unset (τ := (head υ 0).st) hx (word_val (fits_one.le (Nat.zero_le 1))) fits_one
  have hl {a} : Stmt.run (head υ 0).st (.loop a (guard .here (.there (.there .here))) bump) =
      .error .revert :=
    TLoop.run_of_iterN (body := turn υ) (c := test υ (.there .here)) (σ := head υ 0) (n := 1)
      (by simp only [TLoop.iterN, TLoop.step, ht])
  exact (Prog.run_cons_ok (σ := υ) (head_zero υ _)).trans
    (congrArg (Except.map _) (Taclets.LoopRun.run_cons_error hl))
theorem isSorted_notExhausted (σ : State IsSorted [.mem Arr]) :
    Prog.run (entry σ) body ≠ .error .exhausted := by
  cases hx : σ.env.1 with
  | none => rw [unset_reverts σ hx]; exact nofun
  | some r => exact (body_run σ r hx _).elim fun _ h h' => nomatch h.symm.trans h'

/-! ## The total specification -/

/-- `xs` is set, the input guard of `spec!{ isSorted }`. -/
def isSet : Fml IsSorted [.mem Arr] := Fml.refInputs IsSorted [.mem Arr]
theorem isSet_iff (σ : State IsSorted [.mem Arr]) : holds σ isSet ↔ ∃ r, σ.env.1 = some r := by
  obtain ⟨st, H, hp, ⟨x, u⟩, n, b, t⟩ := σ
  cases x with
  | none => exact ⟨fun h => (Upd.afterT.of_noExh h rfl rfl).elim, fun ⟨_, h⟩ => nomatch h⟩
  | some r =>
    exact ⟨fun _ => ⟨r, rfl⟩, fun _ => Upd.afterT_intro (fun h => nomatch h) fun _ _ _ => trivial⟩

/-- **`isSorted` in total**: on a set array it returns with the port's two clauses, on an unset one
it reverts.  The frame is `true`; what is kept is `isSorted_keeps`. -/
theorem isSorted_total :
    TotalSpec (call_part% 1 call) body isSet
      cdlIn![uint[] memory xs, old, oldNet, bool result]{
        (result == true → ∀ uint j; (j + 1 < xs.length → xs[j] <= xs[j + 1])) ∧
          ((∀ uint j; (j + 1 < xs.length → xs[j] <= xs[j + 1])) → result == true) }
      cdlIn![uint[] memory xs, old, oldNet, bool result]{ true } := by
  refine ⟨fun σ h => ?_, fun σ h => ?_⟩
  · obtain ⟨r, hr⟩ := (isSet_iff σ).1 h
    obtain ⟨b, hrun, hb⟩ := isSorted_returns σ r hr
    unfold Returns at hrun; rw [hrun]
    let τ := (σ.push (t := .val .bool) b).withOlds [.val .bool] σ.net σ.storage
    have ha := adjF_holds (τ := τ) (x := .there (.there (.there .here))) (r := r) hr
    have hv := holds_lower (τ := τ) (v := .simple (.local .here)) (p := b = true)
      (congrArg Except.ok (Bool.decide_eq_true (b := b)).symm)
    exact ⟨⟨⟨fun h => ha.2 (hb.1 (hv.1 h)), fun h => hv.2 (hb.2 (ha.1 h))⟩, trivial⟩, nofun⟩
  · exact ⟨_, unset_reverts σ (Option.eq_none_iff_forall_ne_some.2 fun r hx =>
      h ((isSet_iff σ).2 ⟨r, hx⟩)), .inl rfl⟩

/-- **Counterexample**: `requires true` fits no `ensures` and frame, as an unset `xs` reverts. -/
theorem true_not_total {ens frame} :
    ¬ TotalSpec (call_part% 1 call) body cdlIn![uint[] memory xs]{ true } ens frame :=
  TotalSpec.not_of_reverts ((State.init IsSorted).push (t := .mem Arr) none) trivial
    ⟨_, unset_reverts _ rfl, .inl rfl⟩
theorem holds_modal_ok {m : Modality} {Γ₁ : Ctx} {τ : State C Γ} {P : Prog C Γ Γ₁} {φ : Fml C Γ₁}
    {o : Out C τ.H Γ₁} (h : Prog.run τ P = .ok o) (hφ : holds o.st φ) :
    holds τ (.modal m P .nil φ) := by
  show m.afterRunTR _ (Prog.runFrames τ P .nil)
  unfold Prog.runFrames; rw [h]; exact ⟨hφ, nofun⟩

open Classical in
/-- The obligation the port records as unknown holds: validity (`⊨ᶠ`), not the derivation
`⊢ spec!{ isSorted }` a census row reads. -/
theorem correctnessTarget_valid : ⊨ᶠ correctnessTarget := by
  intro σ x h
  obtain ⟨r, rfl⟩ : ∃ r : HRef σ.H Arr, x = some r := (isSet_iff (σ.push (t := .mem Arr) x)).1 h.1
  obtain ⟨K, hK⟩ := body_run (σ.push (t := .mem Arr) (some r)) r rfl (PrimTy.dflt .bool)
  -- the obligation's locals: `result`, the captured argument, the returned value
  let σ₁ (b : Bool) := (σ.push (t := .mem Arr) (some r)).push (t := .val .bool) b
  let υ (b : Bool) := (σ₁ b).push (t := .mem Arr) (some r)
  let c := decide (Adjacent σ.heap r)
  let last : Out IsSorted σ.H _ := ⟨(υ c).push (t := .val .bool) c, List.prefix_refl _⟩
  have hc : Stmt.run (υ false) (.call "isSorted" (.snocMemory .nil Arr (.fresh "mv" 2)
      (.var .here rfl)) (.rets (.snoc .nil .bool (.fresh "se" 3))) body) =
      .ok ⟨(υ false).push (t := .val .bool) c, List.prefix_refl _⟩ := by
    show TRun.callFrom (.rets (.snoc .nil .bool (.fresh "se" 3))) body.ext body.runR (υ false)
      ⟨σ₁ false, List.prefix_refl _⟩ = _
    unfold TRun.callFrom
    simp only [show body.runR (σ₁ false) = .ok (head (σ₁ c) K) from hK]; rfl
  refine holds_modal_ok (o := last)
    (cons_ok (σ := σ.push (t := .mem Arr) (some r)) ⟨σ₁ false, List.prefix_refl _⟩ (o' := last) rfl
    (cons_ok (σ := σ₁ false) ⟨υ false, List.prefix_refl _⟩ (o' := last) rfl
    (cons_ok (σ := υ false) ⟨(υ false).push (t := .val .bool) c, List.prefix_refl _⟩ (o' := last) hc
    (cons_ok (σ := (υ false).push (t := .val .bool) c) last rfl (Prog.run_nil _) rfl) rfl) rfl) rfl)
    ?_
  have ha := adjF_holds (τ := last.st) (x := .there (.there (.there .here))) (r := r) rfl
  have hv := holds_lower (τ := last.st) (v := .simple (.local (.there (.there .here))))
    (p := Adjacent σ.heap r) rfl
  exact ⟨fun h => ha.2 (hv.1 (h.2 trivial)), fun h => ⟨fun _ => trivial, fun _ => hv.2 (ha.1 h)⟩⟩

/-- The frame whose `xs` is `[1, 2, 3, 0]`, alone on the heap. -/
def lastDescent : State IsSorted [.mem Arr] where
  storage := Storage.init IsSorted
  H := [Arr]
  heap := ((⟨[⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨0, rfl⟩], by decide⟩ :
    {l : List PrimTy.uint.Denote // l.length < 2 ^ 256}), ())
  env := (some ⟨0, rfl⟩, ())

/-- **Control**: the only descent is at the last pair, and the result is `false`. -/
theorem lastDescent_false : Returns lastDescent false := by
  obtain ⟨b, h, hb⟩ := isSorted_returns lastDescent ⟨0, rfl⟩ rfl
  refine Bool.eq_false_iff.2 (fun e => ?_) ▸ h
  have := hb.1 e 2 (by unfold Heap.len; rw [MObj.elems_dyn]; decide)
  exact absurd (show (3 : Int) ≤ 0 from this) (by decide)

open Lean Elab Command in run_elab do
  for decl in [``isSorted_returns, ``short_true, ``isSorted_keeps, ``isSorted_notExhausted,
      ``next_noOverflow, ``isSorted_total, ``true_not_total, ``correctnessTarget_valid,
      ``adjacent_iff_pairs, ``lastDescent_false] do
    let deps ← collectAxioms decl
    unless deps.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "unexpected logical dependencies of {decl}: {deps}"

end Solidity.Examples.TotalSpecs.IsSorted
