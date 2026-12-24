import Solidity.Examples.Benchmark.MemoryAlgorithms.BubbleSort
import Solidity.Examples.TotalSpecs.Support
import Solidity.Semantics.Termination

/-!
# Bubble sort always returns a sorted permutation

`bubbleSort` of `Examples/Benchmark/MemoryAlgorithms/BubbleSort.lean`, without the port's bound
`_arr.length <= 8`.  From the conditional swap (`swap_spec`), the inner loop (`inner_run`) and the
outer one (`turn_run`, `outer_run`) follow:

* `bubbleSort_returns`: from a set reference the body returns, the port's `NaturalSpec` holds
  between entry and exit lists, and only the array's object differs in the state;
* `bubbleSort_total`: the total specification with the port's `ensures`; an unset reference
  reverts.  No formula names the entry memory, so the permutation is `bubbleSort_returns`' only;
* `correctnessTarget_valid`: the obligation the port records as unknown is valid;
* `sorted_one_turn`, `sorted3_run`: a sorted array leaves after one outer turn.

The loops are run by their measures (`Stmt.loop_terminates_of_wellFounded`), by no loop rule: the
runs end in `.ok`, so none is exhausted, and that `TotalSpec` accepts exhaustion is not used.
-/

namespace Solidity.Examples.TotalSpecs.BubbleSort

open Solidity.Examples.Benchmark.MemoryAlgorithms.BubbleSort
open Lean Elab Meta Term
local instance : InContract := ⟨BubbleSort⟩

/-- `arg_path% [i, …] t`: the argument of `t` at the path, each index counted from the last
argument of the constructor application `t` reduces to. -/
local elab "arg_path% " "[" is:num,* "]" t:term:max : term => do
  let mut e ← whnf (← elabTerm t none)
  for i in is.getElems do
    let as := e.getAppArgs
    e ← whnf as[as.size - 1 - i.getNat]!
  return e

/-- The program, taken from the port's obligation. -/
abbrev body := arg_path% [0, 0, 2, 0, 1, 0] correctnessTarget
abbrev outerLoop := arg_path% [0, 0, 0, 0, 1] body
abbrev turn := arg_path% [0] outerLoop
abbrev innerLoop := arg_path% [0, 0, 1] turn
abbrev innerTurn := arg_path% [0] innerLoop
abbrev swapStmt := arg_path% [1] innerTurn

abbrev Arr : RefTy := .array (.prim .uint)
abbrev Word := PrimTy.uint.Denote
/-- The frame at entry, and the outer loop's locals: `brk`, `i`, `noSwaps`, `n`, `_arr`. -/
abbrev Entry := State BubbleSort [.mem Arr]
abbrev Γo : Ctx := [.val .bool, .val .uint, .val .bool, .val .uint, .mem Arr]

/-- The state `σ` with heap `hp` in the outer loop, and in the inner one at `j`. -/
abbrev So (σ : Entry) (hp : Heap σ.H) (r : HRef σ.H Arr) (brk : Bool) (i : Word) (ns : Bool)
    (n : Word) : State BubbleSort Γo :=
  (σ.withHeap hp).withEnv (Δ := Γo) (brk, i, ns, n, some r, ())
abbrev Si (σ : Entry) (hp : Heap σ.H) (r : HRef σ.H Arr) (j : Word) (brk : Bool) (i : Word)
    (ns : Bool) (n : Word) : State BubbleSort (.val .uint :: Γo) :=
  (σ.withHeap hp).withEnv (Δ := .val .uint :: Γo) (j, brk, i, ns, n, some r, ())

theorem num_short (x : Word) : BinOp.add.shortT x = none ∧ BinOp.sub.shortT x = none ∧
    BinOp.gt.shortT x = none ∧ BinOp.lt.shortT x = none := ⟨rfl, rfl, rfl, rfl⟩
theorem num_op (x y : Word) (h) :
    BinOp.add.evalT (p := .uint) h x y = PrimTy.uint.ofInt? (x.1 + y.1) ∧
      BinOp.sub.evalT (p := .uint) h x y = PrimTy.uint.ofInt? (x.1 - y.1) ∧
      BinOp.gt.evalT (p := .uint) h x y = some (decide (x.1 > y.1)) ∧
      BinOp.lt.evalT (p := .uint) h x y = some (decide (x.1 < y.1)) := ⟨rfl, rfl, rfl, rfl⟩
theorem bool_not (x : Bool) (h) : UnOp.not.evalT (p := .bool) h x = some (!x) := rfl
theorem bool_and (x y : Bool) (h) : BinOp.and.evalT (p := .bool) h x y = some (x && y) := rfl
theorem and_short (x : Bool) :
    BinOp.and.shortT (p := .bool) x = if x then none else some false := rfl

/-- A straight run, its reads, writes and checks given. -/
local macro "eval_run" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp only [Prog.run, Prog.runR, Stmt.run, Stmt.runR, TRun.seq, TRun.nil, TRun.ite,
    TRun.assignLocal, TRun.declLocal, TRun.assignMem, TRun.incDec, TRun.opAssign, OpLoc.storeT,
    OpLoc.bumpT, Val.evalT, MLoc.addrT, MPath.mvalT, MSrc.mvalT, Simple.evalT, TEnv.get, TEnv.set,
    PrimTy.ofLit, PrimTy.key, num_short, num_op, bool_not, bool_and, and_short, bind,
    Except.bind, pure, Except.pure, Except.map, TRes.ofOpt, boolT, State.withEnv, State.withHeap,
    State.push, State.setLocal, Heap.readAddr, Heap.writeAddr, decide_true, decide_false,
    if_true, if_false, Bool.false_eq_true, $ts,*])

/-- A checked `uint` result in range. -/
theorem checked {z : Int} (h₀ : 0 ≤ z) (h₁ : z < 2 ^ 256) :
    ∃ k : Word, PrimTy.uint.ofInt? z = some k ∧ k.1 = z := by
  have hr : PrimTy.uint.inRange z = true := by
    simp only [PrimTy.inRange, decide_eq_true_eq]; omega
  exact ⟨⟨_, hr⟩, dif_pos hr, rfl⟩

variable {H : HTy}

/-- The elements the heap holds at `r`, and the numbers they are. -/
abbrev elems (hp : Heap H) (r : HRef H Arr) : List Word := MObj.elems .dyn (hp.get r)
def nats (hp : Heap H) (r : HRef H Arr) : List Nat := (elems hp r).map (·.1.toNat)

/-- Every object but `r`'s is kept. -/
def Kept (r : HRef H Arr) (hp hp' : Heap H) : Prop :=
  ∀ {R : RefTy} (q : HRef H R), q.id ≠ r.id → hp'.get q = hp.get q

theorem Kept.trans {r : HRef H Arr} {h₁ h₂ h₃ : Heap H} (a : Kept r h₁ h₂) (b : Kept r h₂ h₃) :
    Kept r h₁ h₃ := fun q hq => (b q hq).trans (a q hq)

theorem write_at (hp : Heap H) (r : HRef H Arr) (k v : Word)
    (h : k.1.toNat < (elems hp r).length) : ∃ hp', hp.setIndex r .dyn k v = some hp' ∧
      elems hp' r = (elems hp r).set k.1.toNat v ∧ Kept r hp hp' :=
  ⟨_, if_pos h, by simp only [elems, Heap.get_set_same, MObj.elems_setElem],
    fun q hq => Heap.get_set_ne _ r q (Ne.symm hq) _⟩

/-- The value at `k`. -/
def val (l : List Word) (k : Nat) : Int := (l[k]?.map (·.1)).getD 0

theorem val_eq {l : List Word} {k : Nat} (h : k < l.length) : val l k = l[k].1 := by
  simp only [val, List.getElem?_eq_getElem h, Option.map_some, Option.getD_some]

/-- `l'` is `l` with the neighbours at `j` exchanged, every other slot as it was. -/
def Swapped (l l' : List Word) (j : Nat) : Prop :=
  l'[j]? = l[j + 1]? ∧ l'[j + 1]? = l[j]? ∧ ∀ k, k ≠ j → k ≠ j + 1 → l'[k]? = l[k]?

/-- **The conditional swap** `if (_arr[j] > _arr[j + 1]) { … }`: a permutation of the array,
either untouched, or its neighbours at `j` exchanged and `noSwaps` false. -/
theorem swap_spec (σ : Entry) (hp : Heap σ.H) (r : HRef σ.H Arr) (j i n : Word) (brk ns : Bool)
    (hj : j.1.toNat + 1 < (elems hp r).length) :
    ∃ hp' ns', Stmt.run (Si σ hp r j brk i ns n) swapStmt =
        .ok ⟨Si σ hp' r j brk i ns' n, List.prefix_refl _⟩ ∧
      Kept r hp hp' ∧ (elems hp r).Perm (elems hp' r) ∧
      ((hp' = hp ∧ ns' = ns ∧ val (elems hp r) j.1.toNat ≤ val (elems hp r) (j.1.toNat + 1)) ∨
        (Swapped (elems hp r) (elems hp' r) j.1.toNat ∧ ns' = false ∧
          val (elems hp r) (j.1.toNat + 1) < val (elems hp r) j.1.toNat)) := by
  have h0 := PrimTy.uint_nonneg j
  have hlt : (elems hp r).length < 2 ^ 256 := hp.len_dyn_lt r
  obtain ⟨k, hk, hkv⟩ := checked (z := j.1 + 1) (by omega) (by omega)
  have hkn : k.1.toNat = j.1.toNat + 1 := by omega
  obtain ⟨x, hx, ex⟩ : ∃ x, hp.index r .dyn j = some x ∧ x = (elems hp r)[j.1.toNat] :=
    ⟨_, getElem?_pos .., rfl⟩
  obtain ⟨y, hy, ey⟩ : ∃ y, hp.index r .dyn k = some y ∧ y = (elems hp r)[j.1.toNat + 1]'hj :=
    ⟨_, by unfold Heap.index; rw [hkn]; exact getElem?_pos .., rfl⟩
  rw [val_eq hj, val_eq (Nat.lt_of_succ_lt hj), ← ex, ← ey]
  by_cases hc : x.1 > y.1
  · obtain ⟨h1, e1, l1, k1⟩ := write_at hp r k x (by omega)
    obtain ⟨h2, e2, l2, k2⟩ := write_at h1 r j y (by rw [l1, List.length_set]; omega)
    have hr : Stmt.run (Si σ hp r j brk i ns n) swapStmt =
        .ok ⟨Si σ h2 r j brk i false n, List.prefix_refl _⟩ := by
      eval_run [hk, hx, hy, hc, e1, e2]; rfl
    rw [l1, hkn, ex, ey] at l2
    refine ⟨h2, false, hr, k1.trans k2, l2 ▸ (List.set_set_perm hj (by omega)).symm,
      .inr ⟨?_, rfl, hc⟩⟩
    rw [l2]; refine ⟨?_, ?_, fun k h1 h2 => ?_⟩ <;> grind
  · refine ⟨hp, ns, ?_, fun _ _ => rfl, .refl _, .inl ⟨rfl, rfl, by omega⟩⟩
    eval_run [hk, hx, hy, hc]; rfl

/-- The suffix from `i` is sorted and holds the largest elements. -/
def Suf (l : List Word) (i : Nat) : Prop :=
  ∀ p q, p < q → q < l.length → i ≤ q → val l p ≤ val l q

/-- The inner loop at `j`, from the list `l₀`: the largest element of the prefix up to `j` is at
`j`; while no swap was made the list is `l₀`, sorted up to `j`; after one, `l₀` is not sorted. -/
structure Inner (l₀ l : List Word) (i j : Nat) (ns : Bool) : Prop where
  perm : l₀.Perm l
  lt : j < i
  suf : Suf l i
  max : ∀ p, p < j → val l p ≤ val l j
  same : ns = true → l = l₀ ∧ ∀ p q, p < q → q ≤ j → val l p ≤ val l q
  moved : ns = false → ¬ Suf l₀ 0

theorem Inner.keep {l₀ l : List Word} {i j : Nat} {ns : Bool} (h : Inner l₀ l i j ns)
    (hj : j + 1 < i) (hv : val l j ≤ val l (j + 1)) : Inner l₀ l i (j + 1) ns := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, hj, h3, ?_, fun hn => ⟨(h5 hn).1, ?_⟩, h6⟩ <;> grind

theorem Inner.swap {l₀ l l' : List Word} {i j : Nat} {ns : Bool} (h : Inner l₀ l i j ns)
    (hj : j + 1 < i) (hi : j + 1 < l.length) (hp : l.Perm l') (hs : Swapped l l' j)
    (hv : val l (j + 1) < val l j) : Inner l₀ l' i (j + 1) false := by
  have v : ∀ k, val l' k = if k = j then val l (j + 1) else
      if k = j + 1 then val l j else val l k := by grind [val, Swapped]
  refine ⟨h.perm.trans hp, hj, fun p q h1 h2 h3 => ?_, fun p h1 => ?_, nofun, fun _ h0 => ?_⟩
  · have := hp.length_eq
    have := h.suf (j + 1) q
    have := h.suf j q
    have := h.suf p q
    grind
  · have := h.max p
    grind
  · cases ns
    · exact h.moved rfl h0
    · cases (h.same rfl).1
      exact Int.not_lt.mpr (h0 j (j + 1) (by omega) hi (by omega)) hv

/-- **The inner loop returns** with `j = i - 1`, the end of the prefix (`Inner`). -/
theorem inner_run (σ : Entry) (hp₀ : Heap σ.H) (r : HRef σ.H Arr) (z i n : Word) (brk : Bool)
    (hz : z.1 = 0) (hi : 0 < i.1) (hl : i.1.toNat ≤ (elems hp₀ r).length)
    (hs : Suf (elems hp₀ r) i.1.toNat) :
    ∃ o, Stmt.run (Si σ hp₀ r z brk i true n) innerLoop = .ok o ∧
      ∃ hp j ns, o.st = Si σ hp r j brk i ns n ∧ Kept r hp₀ hp ∧
        Inner (elems hp₀ r) (elems hp r) i.1.toNat (i.1.toNat - 1) ns := by
  have hlt : (elems hp₀ r).length < 2 ^ 256 := hp₀.len_dyn_lt r
  obtain ⟨m, hm, hmv⟩ := checked (z := i.1 - 1) (by omega) (by omega)
  have guard : ∀ (hp : Heap σ.H) (j : Word) (ns : Bool), Val.evalT (Si σ hp r j brk i ns n)
      (arg_path% [1] innerLoop) = .ok (decide (j.1 < m.1)) := fun hp j ns => by eval_run [hm]
  refine Stmt.loop_terminates_of_wellFounded (Si σ hp₀ r z brk i true n) _ _ innerTurn
    Nat.lt_wfRel.wf (fun τ => i.1.toNat - (TEnv.get .here τ.env).1.toNat)
    (I := fun τ => ∃ hp j ns, τ = Si σ hp r j brk i ns n ∧ Kept r hp₀ hp ∧
      Inner (elems hp₀ r) (elems hp r) i.1.toNat j.1.toNat ns)
    (G := fun τ => ∃ hp j ns, τ = Si σ hp r j brk i ns n ∧ Kept r hp₀ hp ∧
      Inner (elems hp₀ r) (elems hp r) i.1.toNat (i.1.toNat - 1) ns) ?_ ?_ ?_ ?_
  · exact ⟨hp₀, z, true, rfl, fun _ _ => rfl, .refl _, by omega, hs, fun p h => by omega,
      fun _ => ⟨rfl, fun p q h1 h2 => by omega⟩, nofun⟩
  · rintro _ ⟨hp, j, ns, rfl, -⟩
    rw [guard]
    cases decide (j.1 < m.1) <;> simp
  · rintro _ ⟨hp, j, ns, rfl, hk, hI⟩ hc
    have hc : j.1 < m.1 := of_decide_eq_true (Except.ok.inj ((guard hp j ns).symm.trans hc))
    have h0 := PrimTy.uint_nonneg j
    have hlen := hI.perm.length_eq
    have hj : j.1.toNat + 1 < (elems hp r).length := by omega
    obtain ⟨hp', ns', hr, hk', hp1, hcase⟩ := swap_spec σ hp r j i n brk ns hj
    obtain ⟨k, hkk, hkv⟩ := checked (z := j.1 + 1) (by omega) (by omega)
    have hinc : Stmt.run (Si σ hp' r j brk i ns' n) (arg_path% [0, 1] innerTurn) =
        .ok ⟨Si σ hp' r k brk i ns' n, List.prefix_refl _⟩ := by
      eval_run [IncDec.isIncrement, bumpT, hkk]
    refine ⟨⟨Si σ hp' r k brk i ns' n, List.prefix_refl _⟩, ?_,
      ⟨hp', k, ns', rfl, hk.trans hk', ?_⟩, ?_⟩
    · rw [Prog.run_cons_ok hr, Prog.run_cons_ok hinc]; rfl
    · rw [show k.1.toNat = j.1.toNat + 1 by omega]
      rcases hcase with ⟨rfl, rfl, hv⟩ | ⟨hsw, rfl, hv⟩
      · exact hI.keep (by omega) hv
      · exact hI.swap (by omega) hj hp1 hsw hv
    · show i.1.toNat - k.1.toNat < i.1.toNat - j.1.toNat; omega
  · rintro _ ⟨hp, j, ns, rfl, hk, hI⟩ hc
    have hc : ¬ j.1 < m.1 := of_decide_eq_false (Except.ok.inj ((guard hp j ns).symm.trans hc))
    have := hI.lt
    exact ⟨hp, j, ns, rfl, hk, (by omega : j.1.toNat = i.1.toNat - 1) ▸ hI⟩

/-- **One turn of the outer loop** from `i > 0`: either no swap was made, the array was sorted
and holds what it held, and `brk` is set; or the array was not sorted, `i` is one less, and the
suffix from the new `i` is sorted and holds the largest elements. -/
theorem turn_run (σ : Entry) (hp₀ : Heap σ.H) (r : HRef σ.H Arr) (i n : Word) (ns₀ : Bool)
    (hi : 0 < i.1) (hl : i.1.toNat ≤ (elems hp₀ r).length) (hs : Suf (elems hp₀ r) i.1.toNat) :
    ∃ o hp, Prog.run (So σ hp₀ r false i ns₀ n) turn = .ok o ∧ Kept r hp₀ hp ∧
      (elems hp₀ r).Perm (elems hp r) ∧
      ((o.st.drop (Prog.ext turn) = So σ hp r true i true n ∧ elems hp r = elems hp₀ r ∧
          Suf (elems hp r) 0) ∨
        (¬ Suf (elems hp₀ r) 0 ∧ ∃ m : Word, m.1 = i.1 - 1 ∧
          o.st.drop (Prog.ext turn) = So σ hp r false m false n ∧
          Suf (elems hp r) m.1.toNat)) := by
  obtain ⟨⟨τ, e⟩, h3, hp, j, ns, rfl, hk, hI⟩ := inner_run σ hp₀ r ⟨0, rfl⟩ i n false rfl hi hl hs
  have hlt : (elems hp₀ r).length < 2 ^ 256 := hp₀.len_dyn_lt r
  obtain ⟨m, hm, hmv⟩ := checked (z := i.1 - 1) (by omega) (by omega)
  have h1 : Stmt.run (So σ hp₀ r false i ns₀ n) (arg_path% [1] turn) =
    .ok ⟨So σ hp₀ r false i true n, List.prefix_refl _⟩ := rfl
  have h2 : Stmt.run (So σ hp₀ r false i true n) (arg_path% [0, 1] turn) =
    .ok ⟨Si σ hp₀ r ⟨0, rfl⟩ false i true n, List.prefix_refl _⟩ := rfl
  rw [Prog.run_cons_ok h1, Prog.run_cons_ok h2, Prog.run_cons_ok h3]
  cases ns with
  | true =>
    refine ⟨_, hp, rfl, hk, hI.perm, .inl ⟨rfl, (hI.same rfl).1, fun p q a b _ => ?_⟩⟩
    exact if e : q ≤ i.1.toNat - 1 then (hI.same rfl).2 p q a e else hI.suf p q a b (by omega)
  | false =>
    have h4 : Stmt.run (Si σ hp r j false i false n) (arg_path% [0, 0, 0, 0, 1] turn) =
        .ok ⟨Si σ hp r j false m false n, List.prefix_refl _⟩ := by
      eval_run [compoundT, BinOp.arithInt, Option.bind, hm]; rfl
    rw [Prog.run_cons_ok (o := ⟨Si σ hp r j false i false n, List.prefix_refl _⟩) rfl,
      Prog.run_cons_ok h4]
    refine ⟨_, hp, rfl, hk, hI.perm, .inr ⟨hI.moved rfl, m, hmv, rfl, fun p q a b c => ?_⟩⟩
    exact if e : q = i.1.toNat - 1 then e ▸ hI.max p (by omega) else hI.suf p q a b (by omega)

theorem outer_guard (σ : Entry) (hp : Heap σ.H) (r : HRef σ.H Arr) (brk : Bool) (i : Word)
    (ns : Bool) (n : Word) : Val.evalT (So σ hp r brk i ns n) (arg_path% [1] outerLoop) =
      .ok (!brk && decide (i.1 > 0)) := by
  cases brk <;> eval_run [Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and]

/-- **The outer loop returns**, by `break` or at `i = 0`, with a sorted permutation. -/
theorem outer_run (σ : Entry) (hp₀ : Heap σ.H) (r : HRef σ.H Arr) (i n : Word) (ns₀ : Bool)
    (hl : i.1.toNat = (elems hp₀ r).length) :
    ∃ o, Stmt.run (So σ hp₀ r false i ns₀ n) outerLoop = .ok o ∧
      ∃ hp brk i ns, o.st = So σ hp r brk i ns n ∧ Kept r hp₀ hp ∧
        (elems hp₀ r).Perm (elems hp r) ∧ Suf (elems hp r) 0 := by
  refine Stmt.loop_terminates_of_wellFounded (So σ hp₀ r false i ns₀ n) _ _ turn Nat.lt_wfRel.wf
    (fun τ => (TEnv.get (.there .here) τ.env).1.toNat +
      if TEnv.get .here τ.env = true then 0 else 1)
    (I := fun τ => ∃ hp brk i ns, τ = So σ hp r brk i ns n ∧ Kept r hp₀ hp ∧
      (elems hp₀ r).Perm (elems hp r) ∧ i.1.toNat ≤ (elems hp r).length ∧
      Suf (elems hp r) (if brk = true then 0 else i.1.toNat))
    (G := fun τ => ∃ hp brk i ns, τ = So σ hp r brk i ns n ∧ Kept r hp₀ hp ∧
      (elems hp₀ r).Perm (elems hp r) ∧ Suf (elems hp r) 0) ?_ ?_ ?_ ?_
  · exact ⟨hp₀, false, i, ns₀, rfl, fun _ _ => rfl, .refl _, by omega, fun p q h1 h2 h3 => by
      simp only [Bool.false_eq_true, if_false] at h3; omega⟩
  · rintro _ ⟨hp, brk, i, ns, rfl, -⟩
    rw [outer_guard]
    cases !brk && decide (i.1 > 0) <;> simp
  · rintro _ ⟨hp, brk, i, ns, rfl, hk, hp1, hlen, hs⟩ hc
    rw [outer_guard] at hc
    obtain ⟨rfl, hi⟩ : brk = false ∧ 0 < i.1 := by
      simpa using show (!brk && decide (i.1 > 0)) = true from Except.ok.inj hc
    obtain ⟨o, hp', hr, hk', hp2, hcase⟩ := turn_run σ hp r i n ns hi hlen hs
    have hlen' := hp2.length_eq
    refine ⟨o, hr, ?_⟩
    rcases hcase with ⟨he, -, hs'⟩ | ⟨-, m, hm, he, hs'⟩ <;> rw [he]
    · exact ⟨⟨hp', true, i, true, rfl, hk.trans hk', hp1.trans hp2, by omega, hs'⟩,
        Nat.lt_succ_self _⟩
    · refine ⟨⟨hp', false, m, false, rfl, hk.trans hk', hp1.trans hp2, by omega, hs'⟩, ?_⟩
      show m.1.toNat + 1 < i.1.toNat + 1; omega
  · rintro _ ⟨hp, brk, i, ns, rfl, hk, hp1, hlen, hs⟩ hc
    rw [outer_guard] at hc
    have hc : (!brk && decide (i.1 > 0)) = false := Except.ok.inj hc
    refine ⟨hp, brk, i, ns, rfl, hk, hp1, ?_⟩
    cases brk
    · exact (by simp at hc; omega : i.1.toNat = 0) ▸ hs
    · exact hs

/-- The body runs as its outer loop does, from the state its four declarations leave. -/
theorem body_of_outer (σ : Entry) (r : HRef σ.H Arr) (h : σ.env.1 = some r) {o}
    (ho : Stmt.run (So σ σ.heap r false (σ.heap.lenU r) false (σ.heap.lenU r)) outerLoop = .ok o) :
    Prog.run σ body = .ok ⟨o.st, o.ext⟩ := by
  obtain ⟨st, H, hp₀, ⟨m, ⟨⟩⟩, nt, sb, tx⟩ := σ
  change HRef H Arr at r
  obtain rfl : m = some r := h
  let σ : Entry := ⟨st, H, hp₀, (some r, ()), nt, sb, tx⟩
  let σ₁ := σ.push (t := .val .uint) (hp₀.lenU r)
  let σ₂ := σ₁.push (t := .val .bool) false
  let σ₃ := σ₂.push (t := .val .uint) (hp₀.lenU r)
  have h₁ : Stmt.run σ (arg_path% [1] body) = .ok ⟨σ₁, List.prefix_refl _⟩ := rfl
  have h₂ : Stmt.run σ₁ (arg_path% [0, 1] body) = .ok ⟨σ₂, List.prefix_refl _⟩ := rfl
  have h₃ : Stmt.run σ₂ (arg_path% [0, 0, 1] body) = .ok ⟨σ₃, List.prefix_refl _⟩ := rfl
  have h₄ : Stmt.run σ₃ (arg_path% [0, 0, 0, 1] body) =
    .ok ⟨So σ hp₀ r false (hp₀.lenU r) false (hp₀.lenU r), List.prefix_refl _⟩ := rfl
  show Prog.run σ body = _
  rw [Prog.run_cons_ok h₁, Prog.run_cons_ok h₂, Prog.run_cons_ok h₃, Prog.run_cons_ok h₄,
    Prog.run_cons_ok ho]
  rfl

theorem body_run (σ : Entry) (r : HRef σ.H Arr) (h : σ.env.1 = some r) :
    ∃ hp brk i ns,
      Prog.run σ body = .ok ⟨So σ hp r brk i ns (σ.heap.lenU r), List.prefix_refl _⟩ ∧
      Kept r σ.heap hp ∧ (elems σ.heap r).Perm (elems hp r) ∧ Suf (elems hp r) 0 := by
  obtain ⟨⟨τ, e⟩, hr, hp, brk, i, ns, rfl, hk⟩ := outer_run σ σ.heap r (σ.heap.lenU r)
    (σ.heap.lenU r) false (Int.toNat_natCast _)
  exact ⟨hp, brk, i, ns, body_of_outer σ r h hr, hk⟩

theorem suf_zero_iff (l : List Word) :
    Suf l 0 ↔ (l.map (·.1.toNat)).Pairwise (fun a b => a ≤ b) := by
  rw [List.pairwise_map, List.pairwise_iff_getElem]
  refine ⟨fun h p q h1 h2 h3 => ?_, fun h p q h1 h2 _ => ?_⟩
  · have := h p q h3 h2 (Nat.zero_le _)
    rw [val_eq h1, val_eq h2] at this; omega
  · have := h p q (by omega) h2 h1
    have := PrimTy.uint_nonneg l[q]
    rw [val_eq h2, val_eq (Nat.lt_trans h1 h2)]; omega

/-- **`bubbleSort` always returns**, at any length: the exit list is a sorted permutation of the
entry list (`NaturalSpec`); every other heap object and the rest of the state are kept. -/
theorem bubbleSort_returns (σ : Entry) (r : HRef σ.H Arr) (h : σ.env.1 = some r) :
    ∃ o hp, Prog.run σ body = .ok o ∧ o.st.drop (Prog.ext body) = σ.withHeap hp ∧
      NaturalSpec (nats σ.heap r) (nats hp r) ∧ Kept r σ.heap hp := by
  obtain ⟨hp, brk, i, ns, hr, hk, hp1, hs⟩ := body_run σ r h
  refine ⟨_, hp, hr, ?_, ⟨hp1.map _, (suf_zero_iff _).mp hs⟩, hk⟩
  obtain ⟨st, H, hp₀, ⟨m, ⟨⟩⟩, nt, sb, tx⟩ := σ
  change HRef H Arr at r
  obtain rfl : m = some r := h
  rfl

open scoped Scoped

/-- `requires`: `_arr` is a set reference (the port's bound on its length is not needed). -/
abbrev req : Fml BubbleSort [.mem Arr] := cdlIn![uint[] memory m]{ {m := m} true }

/-- `ensures`, the port's. -/
abbrev ens : Fml BubbleSort [.oldNet, .old, .mem Arr] :=
  cdlIn![uint[] memory m, old, oldNet]{
    ∀ uint p; ∀ uint q; (p < q ∧ q < m.length → m[p] <= m[q]) }

theorem req_iff (σ : Entry) : holds σ req ↔ ∃ r, σ.env.1 = some r := by
  obtain ⟨st, H, hp, ⟨m, ⟨⟩⟩, nt, sb, tx⟩ := σ
  cases m
  · exact ⟨fun h => h.elim nofun nofun, fun ⟨_, h⟩ => nomatch h⟩
  · exact ⟨fun _ => ⟨_, rfl⟩, fun _ => fun _ _ => trivial⟩

/-- A clause holds where its expression evaluates to `true` (`Val.lower_evalT`). -/
theorem holds_val {Γ : Ctx} {τ : State BubbleSort Γ} (v : Val BubbleSort Γ .bool) {b : Bool}
    (h : v.evalT τ = .ok b) : holds τ (.eq v.lower (.app0 (.lit (true : Bool)))) ↔ b = true :=
  holds_eq_of_eval (by have := Val.lower_evalT τ v; rw [h] at this; exact this) rfl

/-- `p < q && q < m.length -> m[p] <= m[q]` of a sorted array. -/
theorem reads_le {Γ : Ctx} {τ : State BubbleSort Γ} {m : Idx Γ (.mem Arr)}
    {p q : Idx Γ (.val .uint)} {r : HRef τ.H Arr} (hm : TEnv.get m τ.env = some r)
    (hs : Suf (elems τ.heap r) 0) :
    let x (k : Idx Γ (.val .uint)) : Val BubbleSort Γ .uint := .simple (.local k)
    let at' k : Val BubbleSort Γ .uint := .readMem (.index .dyn (.var m rfl) (x k))
    let holds' (v : Val BubbleSort Γ .bool) := holds τ (.eq v.lower (.app0 (.lit (true : Bool))))
    holds' (.binop .lt rfl rfl (x p) (x q)) →
      holds' (.binop .lt rfl rfl (x q) (.mlen (.var m rfl) rfl)) →
      holds' (.binop .le rfl rfl (at' p) (at' q)) := by
  intro x at' holds' h1 h2
  have h1 := of_decide_eq_true ((holds_val (b := decide ((TEnv.get p τ.env).1 <
    (TEnv.get q τ.env).1)) _ rfl).mp h1)
  have h2 := of_decide_eq_true ((holds_val (b := decide ((TEnv.get q τ.env).1 <
    (τ.heap.lenU r).1)) _ (by
      simp only [x, Val.evalT, Simple.evalT, MPath.mvalT, bind, Except.bind, hm]; rfl)).mp h2)
  have h0 := PrimTy.uint_nonneg (TEnv.get p τ.env)
  have : (τ.heap.lenU r).1 = ((elems τ.heap r).length : Int) := rfl
  have hq : (TEnv.get q τ.env).1.toNat < (elems τ.heap r).length := by omega
  have hp : (TEnv.get p τ.env).1.toNat < (elems τ.heap r).length := by omega
  have hv := hs _ _ ((Int.toNat_lt_toNat (by omega)).mpr h1) hq (Nat.zero_le _)
  rw [val_eq hq, val_eq hp] at hv
  have ep : τ.heap.index r .dyn (TEnv.get p τ.env) = some _ := List.getElem?_eq_getElem hp
  have eq : τ.heap.index r .dyn (TEnv.get q τ.env) = some _ := List.getElem?_eq_getElem hq
  exact (holds_val _ (by
    simp only [at', x, Val.evalT, Simple.evalT, MPath.mvalT, MLoc.addrT, Heap.readAddr, bind,
      Except.bind, pure, Except.pure, hm, ep, eq]; rfl)).mpr (decide_eq_true hv)

/-- **The total specification of `bubbleSort`**: from a set reference it returns with the port's
`ensures`; an unset one reverts.  What it keeps is `bubbleSort_returns`', not the frame formula. -/
theorem bubbleSort_total {Γ : Ctx} : TotalSpec (CallRet.none (Γ := Γ)) body req ens .tt := by
  refine ⟨fun σ h => ?_, fun σ h => ⟨.revert, ?_, .inl rfl⟩⟩ <;> rw [req_iff] at h
  · obtain ⟨r, h⟩ := h
    obtain ⟨hp, brk, i, ns, hr, -, -, hs⟩ := body_run σ r h
    show Modality.diamond.afterRunTR _ ((Prog.run σ body).map _)
    rw [hr]
    exact ⟨⟨fun p q ⟨h1, h2⟩ => reads_le (r := r) (m := .there (.there (.there (.there .here))))
      (p := .there .here) (q := .here) rfl hs h1 h2, trivial⟩, nofun⟩
  · obtain ⟨st, H, hp, ⟨m, ⟨⟩⟩, nt, sb, tx⟩ := σ
    cases m
    · rfl
    · exact absurd ⟨_, rfl⟩ h

/-- **The port's obligation is valid** (its `requires` is not used). -/
theorem correctnessTarget_valid : ⊨ᶠ correctnessTarget := by
  intro σ
  show Modality.box.forallB _
  intro m _
  rw [holds_modal_iff]
  cases m with
  | none => exact ⟨trivial, nofun⟩
  | some r =>
    let τ : Entry := σ.withEnv (Δ := [.mem Arr]) (some r, ())
    let υ (hp : Heap σ.H) : State BubbleSort [.mem Arr, .mem Arr] :=
      (σ.withHeap hp).withEnv (Δ := [.mem Arr, .mem Arr]) (some r, some r, σ.env)
    obtain ⟨hp, brk, i, ns, hr, -, -, hs⟩ := body_run τ r rfl
    have h₁ : Stmt.run (σ.push (t := .mem Arr) (some r))
      (arg_path% [0, 0, 2, 1] correctnessTarget) = .ok ⟨υ σ.heap, List.prefix_refl _⟩ := rfl
    have h₂ : Stmt.run (υ σ.heap) (arg_path% [0, 0, 2, 0, 1] correctnessTarget) =
        .ok ⟨υ hp, List.prefix_refl _⟩ := by
      show (Prog.run τ body >>= fun o => _) = _
      rw [hr]; rfl
    unfold Prog.runSt
    rw [Prog.run_cons_ok h₁, Prog.run_cons_ok h₂]
    exact ⟨fun p q ⟨h1, h2⟩ => reads_le (r := r) (m := .there (.there .here))
      (p := .there .here) (q := .here) rfl hs h1 h2, nofun⟩

/-- **Control.** On a sorted array that is not empty the first turn sets `brk`, with `i` still
`n` and the elements as they were, and the loop ends in the state this turn leaves. -/
theorem sorted_one_turn (σ : Entry) (hp₀ : Heap σ.H) (r : HRef σ.H Arr) (i n : Word) (ns₀ : Bool)
    (hl : i.1.toNat = (elems hp₀ r).length) (hi : 0 < i.1) (hs : Suf (elems hp₀ r) 0) :
    ∃ o hp, Prog.run (So σ hp₀ r false i ns₀ n) turn = .ok o ∧
      o.st.drop (Prog.ext turn) = So σ hp r true i true n ∧
      Stmt.run (So σ hp₀ r false i ns₀ n) outerLoop = .ok ⟨o.st.drop (Prog.ext turn), o.ext⟩ ∧
      Kept r hp₀ hp ∧ elems hp r = elems hp₀ r := by
  obtain ⟨o, hp, hr, hk, -, ⟨he, hv, -⟩ | ⟨hn, -⟩⟩ := turn_run σ hp₀ r i n ns₀ hi (by omega)
    fun p q h1 h2 _ => hs p q h1 h2 (Nat.zero_le _)
  · refine ⟨o, hp, hr, he, ?_, hk, hv⟩
    have g₀ := outer_guard σ hp₀ r false i ns₀ n
    have g₁ := outer_guard σ hp r true i true n
    rw [← he] at g₁
    rw [Stmt.run_loop]
    refine TLoop.run_of_iterN (n := 2) ?_
    simp only [TLoop.iterN, TLoop.step, g₀, hr, Except.map, g₁, hi, Bool.not_false, Bool.not_true,
      Bool.true_and, Bool.false_and, decide_true]
  · exact absurd hs hn

/-- A state whose one array is `[1, 2, 3]`. -/
def sorted3 : Entry :=
  { (State.init BubbleSort) with
    H := [Arr]
    heap := ((⟨[⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩], by decide⟩ : MObj [Arr] Arr), ())
    env := (some ⟨0, rfl⟩, ()) }

/-- `[1, 2, 3]` leaves after one turn: `brk` is set and `i` is still `n`. -/
theorem sorted3_run : ∃ o hp, Prog.run sorted3 body = .ok o ∧
    o.st = So sorted3 hp ⟨0, rfl⟩ true ⟨3, rfl⟩ true ⟨3, rfl⟩ ∧ nats hp ⟨0, rfl⟩ = [1, 2, 3] := by
  have e : elems sorted3.heap ⟨0, rfl⟩ = [⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩] := MObj.elems_dyn _
  have e3 : sorted3.heap.lenU ⟨0, rfl⟩ = ⟨3, rfl⟩ :=
    Subtype.ext (by show ((elems sorted3.heap ⟨0, rfl⟩).length : Int) = 3; rw [e]; rfl)
  have hs : Suf (elems sorted3.heap ⟨0, rfl⟩) 0 := by rw [suf_zero_iff, e]; decide
  obtain ⟨o, hp, -, he, hr, -, hv⟩ :=
    sorted_one_turn sorted3 sorted3.heap ⟨0, rfl⟩ ⟨3, rfl⟩ ⟨3, rfl⟩ false (by rw [e]; rfl)
      (by decide) hs
  exact ⟨_, hp, body_of_outer sorted3 ⟨0, rfl⟩ rfl (by rw [e3]; exact hr), he,
    by unfold nats; rw [hv, e]; rfl⟩

-- The results rest on the standard axioms only.
open Lean Elab Command in run_elab do
  for decl in
    [``bubbleSort_returns, ``bubbleSort_total, ``correctnessTarget_valid, ``sorted3_run] do
    let deps ← collectAxioms decl
    unless deps.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "unexpected logical dependencies of {decl}: {deps}"

end Solidity.Examples.TotalSpecs.BubbleSort
