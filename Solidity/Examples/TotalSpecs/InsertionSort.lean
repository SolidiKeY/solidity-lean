import Solidity.Examples.Benchmark.Algorithms.InsertionSort
import Solidity.Examples.TotalSpecs.Support
import Solidity.Semantics.Termination

/-!
# Insertion sort returns a sorted permutation

`sort` of `Examples/Benchmark/Algorithms/InsertionSort.lean`, at run level: called on a set
reference it returns with the port's `NaturalSpec` between the entry and the exit list
(`sort_returns`), and changes only that array object (`sort_frame`). No bound on the length is
assumed. The outcome is `.ok`: neither exhaustion nor divergence counts as returning. The loops
are run by a decreasing measure (`inner_loop`, `outer_loop`); no loop rule is used.

`sort_total` states sortedness as a `TotalSpec`; on an unset reference the call reverts. The
permutation and the memory frame stay at run level: the snapshots an `ensures` reads (`Olds`) hold
no entry memory. `sortednessTarget_valid` proves the target the port leaves unknown.
-/

namespace Solidity.Examples.TotalSpecs.InsertionSort

open Solidity.Examples.Benchmark.Algorithms.InsertionSort
open scoped Scoped
local instance : InContract := ⟨InsertionSort⟩

/-! ## Lists -/

section Lists
variable {D : Type} {v : D → Int} {L M : List D} {key : D} {n j : Nat}

/-- `M` is `L` with the elements of the slots `j … n - 1` moved up by one, all of them larger than
`key`; every other slot is as in `L`, and `key` put in the hole `j` gives a permutation. -/
structure Shifted (v : D → Int) (L M : List D) (key : D) (n j : Nat) : Prop where
  le : j ≤ n
  slot : ∀ k, M[k]? = if j < k ∧ k ≤ n then L[k - 1]? else L[k]?
  larger : ∀ (k : Nat) (h : k < L.length), j ≤ k → k < n → v key < v L[k]
  perm : (M.set j key).Perm L

/-- A shift keeps the length. -/
theorem Shifted.length (h : Shifted v L M key n j) : M.length = L.length := by
  simpa only [List.length_set] using h.perm.length_eq

/-- Before the scan nothing has moved: the hole is slot `n`. -/
theorem Shifted.start (hn : n < L.length) : Shifted v L L L[n] n n :=
  ⟨Nat.le_refl n, by grind, by omega, by simp⟩

/-- One turn of the inner loop. -/
theorem Shifted.step (h : Shifted v L M key n j) (hn : n < L.length) (hj : 0 < j)
    (hm : j - 1 < M.length) (hlt : v key < v M[j - 1]) :
    Shifted v L (M.set j M[j - 1]) key n (j - 1) := by
  have hl := h.length; have hle := h.le; have h1 := h.slot (j - 1)
  refine ⟨by omega, fun k => ?_, fun k hk _ h2 => ?_, List.Perm.trans ?_ h.perm⟩
  · have := h.slot k; grind
  · by_cases e : j ≤ k
    · exact h.larger k hk e h2
    · grind
  · have hp := List.set_set_perm (as := M.set j key) (i := j) (j := j - 1)
      (by rw [List.length_set]; omega) (by rw [List.length_set]; omega)
    rw [List.getElem_set_ne (by omega), List.getElem_set_self, List.set_set] at hp
    exact hp

/-- The first `n` elements are in order. -/
def SortedTo (v : D → Int) (L : List D) (n : Nat) : Prop :=
  ∀ (p q : Nat) (hq : q < L.length) (_ : p ≤ q), q < n → v L[p] ≤ v L[q]

/-- `key` put in the hole where the scan stops: the sorted prefix is one longer. -/
theorem Shifted.sorted (h : Shifted v L M key n j) (hn : n < L.length)
    (hs : SortedTo v L n) (stop : j = 0 ∨ ∃ h : j - 1 < M.length, v M[j - 1] ≤ v key) :
    SortedTo v (M.set j key) (n + 1) := by
  intro p q hq hpq hqn
  have hl := h.length; have hle := h.le
  rw [List.length_set] at hq
  have get : ∀ k (hk : k < M.length), (M.set j key)[k]'(by rwa [List.length_set]) =
      if k = j then key else if j < k ∧ k ≤ n then L[k - 1] else L[k] := by
    intro k hk; have := h.slot k; grind
  have low : ∀ k (hk : k < L.length), k < j → v L[k] ≤ v key := by
    intro k hk hkj
    obtain h0 | ⟨hb, h0⟩ := stop
    · omega
    have e := h.slot (j - 1)
    rw [if_neg (by omega), List.getElem?_eq_getElem hb, List.getElem?_eq_getElem (by omega)] at e
    rw [Option.some.inj e] at h0
    exact Int.le_trans (hs k (j - 1) (by omega) (by omega) (by omega)) h0
  rw [get p (by omega), get q hq]
  repeat' split
  all_goals first
    | omega
    | exact Int.le_refl _
    | exact hs _ _ _ (by omega) (by omega)
    | exact low _ _ (by omega)
    | exact Int.le_of_lt (h.larger _ _ (by omega) (by omega))

end Lists

/-! ## The program -/

abbrev Word := PrimTy.uint.Denote
abbrev Arr : RefTy := .array (.prim .uint)

def sortCall : Fml InsertionSort [] := dl!{ [ uint[] memory ys; sort(ys); ] true }
/-- The body of `sort`, as elaborated. -/
abbrev sortBody := call_part% 2 sortCall

/-- The inner loop's locals: `j`, `key`, `i`, `xs`. -/
abbrev InCtx : Ctx := [.val .uint, .val .uint, .val .uint, .mem Arr]
/-- The outer loop's locals: `i`, `xs`. -/
abbrev OutCtx : Ctx := [.val .uint, .mem Arr]

abbrev one : Val InsertionSort Γ .uint := .simple (.lit 1 rfl)
/-- `xs[e]` in the inner loop. -/
abbrev slot (e : Val InsertionSort InCtx .uint) : MLoc InsertionSort InCtx (.prim .uint) :=
  .index .dyn (.var (.there (.there (.there .here))) rfl) e
abbrev pred : Val InsertionSort InCtx .uint := .binop .sub rfl rfl (.simple (.local .here)) one
/-- `j > 0 && xs[j - 1] > key` -/
abbrev innerCond : Val InsertionSort InCtx .bool :=
  .binop .and rfl rfl (.binop .gt rfl rfl (.simple (.local .here)) (.simple (.lit 0 rfl)))
    (.binop .gt rfl rfl (.readMem (slot pred)) (.simple (.local (.there .here))))
/-- `{ xs[j] = xs[j - 1]; j -= 1; }` -/
abbrev innerBody : Prog InsertionSort InCtx InCtx :=
  .cons (.assignMem (slot (.simple (.local .here))) (.val (.readMem (slot pred))))
    (.cons (.opAssign .sub rfl rfl (.local .here) one) .nil)
/-- `i < xs.length` -/
abbrev outerCond : Val InsertionSort OutCtx .bool :=
  .binop .lt rfl rfl (.simple (.local .here)) (.mlen (.var (.there .here) rfl) rfl)
/-- `uint key = xs[i];` -/
abbrev readKey : Stmt InsertionSort OutCtx (.val .uint :: OutCtx) :=
  .declLocal .uint (.fresh "se" 4)
    (some (.readMem (.index .dyn (.var (.there .here) rfl) (.simple (.local .here)))))
/-- `xs[j] = key; i++;` -/
abbrev insertKey : Prog InsertionSort InCtx InCtx :=
  .cons (.assignMem (slot (.simple (.local .here))) (.val (.simple (.local (.there .here)))))
    (.cons (.incDec .postInc rfl (.local (.there (.there .here)))) .nil)
/-- `{ uint key = xs[i]; uint j = i; while … xs[j] = key; i++; }` -/
abbrev outerBody (a : LoopAnn InsertionSort InCtx) : Prog InsertionSort OutCtx InCtx :=
  .cons readKey (.cons (.declLocal .uint (.fresh "se" 5) (some (.simple (.local (.there .here)))))
    (.cons (.loop a innerCond innerBody) insertKey))

/-- The elaborated body is `uint i = 1;` and the two loops above. -/
theorem sortBody_shape : ∃ a b, sortBody =
    .cons (.declLocal .uint (.fresh "se" 3) (some one))
      (.cons (.loop a outerCond (outerBody b)) .nil) := ⟨_, _, rfl⟩

/-- The elements of an array object, as the heap holds them. -/
def words {H : HTy} (hp : Heap H) (r : HRef H Arr) : List Word := MObj.elems .dyn (hp.get r)

/-- The list the heap holds at an array reference, as naturals. -/
def heapList {H : HTy} (hp : Heap H) (r : HRef H Arr) : List Nat := (words hp r).map (·.1.toNat)

section Run
variable {Γ₀ : Ctx} (σ : State InsertionSort Γ₀) (r : HRef σ.H Arr)

/-- The frames of the two loops. -/
abbrev inSt (hp : Heap σ.H) (j key i : Word) : State InsertionSort InCtx :=
  { σ with heap := hp, env := (j, key, i, some r, ()) }
abbrev outSt (hp : Heap σ.H) (i : Word) : State InsertionSort OutCtx :=
  { σ with heap := hp, env := (i, some r, ()) }

/-- A run or a value, evaluated; the facts given decide its checks. -/
local macro "eval_run" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp [Prog.run, Prog.runR, Stmt.run, Stmt.runR, TRun.seq, TRun.nil, TRun.assignMem,
    TRun.opAssign, TRun.incDec, TRun.declLocal, OpLoc.storeT, OpLoc.bumpT, compoundT, bumpT,
    MSrc.mvalT, MLoc.addrT, MPath.mvalT, Val.evalT, Simple.evalT, BinOp.shortT, BinOp.evalT,
    BinOp.evalNum, BinOp.evalBool, BinOp.arithInt, TEnv.get, TEnv.set, PrimTy.key,
    IncDec.isIncrement, bind, Except.bind, pure, Except.pure, Except.map, TRes.ofOpt,
    PrimTy.ofLit, boolT, State.push, State.setLocal, State.withHeap, $ts,*])

/-- Every object but the one at `r` is the same in both heaps. -/
def Only {H : HTy} (r : HRef H Arr) (hp hp' : Heap H) : Prop :=
  ∀ {R : RefTy} (r' : HRef H R), r'.id ≠ r.id → hp'.get r' = hp.get r'

/-- A write in bounds succeeds, sets that slot and no other object. -/
theorem write_word {H : HTy} (hp : Heap H) (r : HRef H Arr) (k v : Word)
    (hk : k.1.toNat < (words hp r).length) :
    ∃ hp', hp.writeAddr (.index r .dyn k) v = some hp' ∧
      words hp' r = (words hp r).set k.1.toNat v ∧ Only r hp hp' :=
  ⟨_, if_pos hk, by unfold words; rw [Heap.get_set_same, MObj.elems_setElem],
    fun r' h => Heap.get_set_ne hp r r' (Ne.symm h) _⟩

/-- A read in bounds gives the element of the list. -/
theorem read_word {H : HTy} (hp : Heap H) (r : HRef H Arr) (k : Word)
    (hk : k.1.toNat < (words hp r).length) :
    hp.readAddr (.index r .dyn k) = some (words hp r)[k.1.toNat] := List.getElem?_eq_getElem hk

/-- `xs[j - 1]`, in bounds. -/
theorem read_pred {H : HTy} (hp : Heap H) (r : HRef H Arr) (j : Word) (h0 : 0 < j.1.toNat)
    (hj : j.1.toNat ≤ (words hp r).length) : ∃ j' : Word,
      PrimTy.uint.ofInt? (j.1 - 1) = some j' ∧ j'.1.toNat = j.1.toNat - 1 ∧
      hp.readAddr (.index r .dyn j') = some (words hp r)[j.1.toNat - 1] := by
  have hr := CloseS.uintRange j
  obtain ⟨j', e, ej⟩ := Decide.uint_ofInt?_some (n := j.1 - 1) (by omega) (by omega)
  have ej : j'.1.toNat = j.1.toNat - 1 := by omega
  exact ⟨j', e, ej, by simp only [read_word hp r j' (by omega), ej]⟩

/-- The inner condition reads `xs[j - 1]` only where `0 < j`. -/
theorem inner_guard (hp : Heap σ.H) (i j key : Word) (hj : j.1.toNat ≤ (words hp r).length) :
    innerCond.evalT (inSt σ r hp j key i) =
      .ok (decide (∃ h : 0 < j.1.toNat, key.1 < ((words hp r)[j.1.toNat - 1]'(by omega)).1)) := by
  by_cases h0 : 0 < j.1.toNat
  · obtain ⟨j', e, -, rd⟩ := read_pred hp r j h0 hj
    have h0' : 0 < j.1 := by omega
    eval_run [e, rd, h0, h0']
    rfl
  · have h0' : ¬ 0 < j.1 := by omega
    rw [decide_eq_false (fun h => h0 h.1)]
    eval_run [h0']
    rfl

/-- What the inner loop keeps, from the heap `hp` it starts in. -/
def Shifting (hp : Heap σ.H) (key i : Word) (hp' : Heap σ.H) (j : Word) : Prop :=
  Only r hp hp' ∧ Shifted (·.1) (words hp r) (words hp' r) key i.1.toNat j.1.toNat

/-- Where it stops: `j` is `0` or `xs[j - 1] <= key`. -/
def Stops (key : Word) (hp : Heap σ.H) (j : Word) : Prop :=
  j.1.toNat = 0 ∨ ∃ h : j.1.toNat - 1 < (words hp r).length,
    ((words hp r)[j.1.toNat - 1]).1 ≤ key.1

/-- **The inner loop** returns, by induction on `j`: from `j = i` it moves the elements larger than
`key` up by one slot, changes no other slot and no other object, and stops at a slot whose left
neighbour, if any, is at most `key`. -/
theorem inner_loop (a : LoopAnn InsertionSort InCtx) (hp : Heap σ.H) (i key : Word)
    (hi : i.1.toNat < (words hp r).length) (hkey : (words hp r)[i.1.toNat] = key) :
    ∃ o, Stmt.run (inSt σ r hp i key i) (.loop a innerCond innerBody) = .ok o ∧
      ∃ hp' j, o.st = inSt σ r hp' j key i ∧ Shifting σ r hp key i hp' j ∧
        Stops σ r key hp' j := by
  have wf := Stmt.loop_terminates_of_wellFounded (inSt σ r hp i key i) a innerCond innerBody
    Nat.lt_wfRel.wf (fun τ => (TEnv.get .here τ.env : Word).1.toNat)
    (I := fun τ => ∃ hp' j, τ = inSt σ r hp' j key i ∧ Shifting σ r hp key i hp' j)
    (G := fun τ => ∃ hp' j, τ = inSt σ r hp' j key i ∧ Shifting σ r hp key i hp' j ∧
      Stops σ r key hp' j)
  refine wf ⟨hp, i, rfl, fun _ _ => rfl, hkey ▸ Shifted.start hi⟩ ?_ ?_ ?_
  · rintro _ ⟨hp', j, rfl, -, hs⟩
    have := hs.length; have := hs.le
    rw [inner_guard σ r hp' i j key (by omega)]
    exact (Bool.eq_false_or_eq_true _).imp (congrArg _) (congrArg _)
  · rintro _ ⟨hp', j, rfl, ho, hs⟩ hc
    have := hs.length; have := hs.le
    rw [inner_guard σ r hp' i j key (by omega)] at hc
    obtain ⟨h0, hlt⟩ := of_decide_eq_true (Except.ok.inj hc)
    obtain ⟨j', e, hj', rd⟩ := read_pred hp' r j h0 (by omega)
    obtain ⟨hp₂, wr, hw, ho'⟩ := write_word hp' r j ((words hp' r)[j.1.toNat - 1]'(by omega))
      (by omega)
    refine ⟨⟨inSt σ r hp₂ j' key i, List.prefix_refl _⟩, by eval_run [e, rd, wr],
      ⟨hp₂, j', rfl, fun r' h => (ho' r' h).trans (ho r' h), ?_⟩, ?_⟩
    · rw [hw, hj']
      exact hs.step hi h0 (by omega) hlt
    · show j'.1.toNat < j.1.toNat
      omega
  · rintro _ ⟨hp', j, rfl, ho, hs⟩ hc
    have := hs.length; have := hs.le
    rw [inner_guard σ r hp' i j key (by omega)] at hc
    have hc := of_decide_eq_false (Except.ok.inj hc)
    exact ⟨hp', j, rfl, ⟨ho, hs⟩, (Nat.eq_zero_or_pos _).imp_right fun h0 =>
      ⟨by omega, Int.not_lt.mp fun h => hc ⟨h0, h⟩⟩⟩

/-- The outer condition is `i < xs.length` on the list. -/
theorem outer_guard (hp : Heap σ.H) (i : Word) :
    outerCond.evalT (outSt σ r hp i) = .ok (decide (i.1.toNat < (words hp r).length)) := by
  have hi := PrimTy.uint_nonneg i
  have e : (i.1 < (hp.lenU r).1) = (i.1.toNat < (words hp r).length) :=
    propext (show i.1 < ((words hp r).length : Int) ↔ _ by omega)
  eval_run [e]

/-- What the outer loop keeps: the first `n` elements are in order. -/
def Sorting (hp hp' : Heap σ.H) (n : Nat) : Prop :=
  Only r hp hp' ∧ (words hp' r).Perm (words hp r) ∧ SortedTo (·.1) (words hp' r) n

/-- One turn of the outer loop: the sorted prefix grows by one. -/
theorem outer_body (b : LoopAnn InsertionSort InCtx) (hp : Heap σ.H) (i : Word)
    (hi : i.1.toNat < (words hp r).length) (hs : SortedTo (·.1) (words hp r) i.1.toNat) :
    ∃ o, Prog.run (outSt σ r hp i) (outerBody b) = .ok o ∧
      ∃ hp' i', o.st.drop (outerBody b).ext = outSt σ r hp' i' ∧
        i'.1.toNat = i.1.toNat + 1 ∧ Sorting σ r hp hp' (i.1.toNat + 1) := by
  obtain ⟨⟨_, ext⟩, hrun, hp₁, j, rfl, ⟨ho, sh⟩, stop⟩ := inner_loop σ r b hp i _ hi rfl
  have hl := sh.length; have hle := sh.le; have hr := CloseS.uintRange i
  obtain ⟨hp₂, wr, hw, ho₂⟩ := write_word hp₁ r j (words hp r)[i.1.toNat] (by omega)
  have hn : (words hp r).length < 2 ^ 256 := hp.len_dyn_lt r
  obtain ⟨i', e, hi'⟩ := Decide.uint_ofInt?_some (n := i.1 + 1) (by omega) (by omega)
  have rd := read_word hp r i hi
  have s1 : Stmt.run (outSt σ r hp i) readKey = .ok
      ⟨(outSt σ r hp i).push (t := .val .uint) (words hp r)[i.1.toNat], List.prefix_refl _⟩ := by
    eval_run [rd]
  have s3 : Prog.run (inSt σ r hp₁ j (words hp r)[i.1.toNat] i) insertKey =
      .ok ⟨inSt σ r hp₂ j (words hp r)[i.1.toNat] i', List.prefix_refl _⟩ := by
    eval_run [wr, e]
  have s2 : Stmt.run ((outSt σ r hp i).push (t := .val .uint) (words hp r)[i.1.toNat])
      (.declLocal .uint (.fresh "se" 5) (some (.simple (.local (.there .here))))) =
      .ok ⟨inSt σ r hp i (words hp r)[i.1.toNat] i, List.prefix_refl _⟩ := rfl
  exact ⟨_, by rw [Prog.run_cons_ok s1, Prog.run_cons_ok s2, Prog.run_cons_ok hrun, s3]; rfl,
    hp₂, i', rfl, by omega, fun r' h => (ho₂ r' h).trans (ho r' h), hw ▸ sh.perm,
    hw ▸ sh.sorted hi hs stop⟩

/-- **The outer loop** returns with the whole list sorted, a permutation of the entry list. -/
theorem outer_loop (a : LoopAnn InsertionSort OutCtx) (b : LoopAnn InsertionSort InCtx)
    (hp : Heap σ.H) (i : Word) (h1 : i.1.toNat = 1) :
    ∃ o, Stmt.run (outSt σ r hp i) (.loop a outerCond (outerBody b)) = .ok o ∧
      ∃ hp' i', o.st = outSt σ r hp' i' ∧ Sorting σ r hp hp' (words hp' r).length := by
  have wf := Stmt.loop_terminates_of_wellFounded (outSt σ r hp i) a outerCond (outerBody b)
    Nat.lt_wfRel.wf (fun τ => (words hp r).length - (TEnv.get .here τ.env : Word).1.toNat)
    (I := fun τ => ∃ hp' i, τ = outSt σ r hp' i ∧ Sorting σ r hp hp' i.1.toNat)
    (G := fun τ => ∃ hp' i, τ = outSt σ r hp' i ∧ Sorting σ r hp hp' (words hp' r).length)
  refine wf ⟨hp, i, rfl, fun _ _ => rfl, .refl _, fun p q _ _ _ => by
    obtain rfl : p = q := by omega
    exact Int.le_refl _⟩ ?_ ?_ ?_
  · rintro _ ⟨hp', i, rfl, -⟩
    rw [outer_guard]
    exact (Bool.eq_false_or_eq_true _).imp (congrArg _) (congrArg _)
  · rintro _ ⟨hp', i, rfl, ho, pm, hs⟩ hc
    rw [outer_guard] at hc
    have hi := of_decide_eq_true (Except.ok.inj hc)
    obtain ⟨o, hrun, hp₂, i', ho', hi', only, pm', hs'⟩ := outer_body σ r b hp' i hi hs
    refine ⟨o, hrun, ⟨hp₂, i', ho', fun r' h => (only r' h).trans (ho r' h), pm'.trans pm,
      hi' ▸ hs'⟩, ?_⟩
    rw [ho']; show _ - i'.1.toNat < _ - i.1.toNat
    have := pm.length_eq; omega
  · rintro _ ⟨hp', i, rfl, ho, pm, hs⟩ hc
    rw [outer_guard] at hc
    have hi := of_decide_eq_false (Except.ok.inj hc)
    exact ⟨hp', i, rfl, ho, pm, fun p q hq hpq _ => hs p q hq hpq (by omega)⟩

/-- The body returns, from a frame with `xs` set. -/
theorem sort_body (hp : Heap σ.H) :
    ∃ o, Prog.run ({ σ with heap := hp, env := (some r, ()) } : State InsertionSort [.mem Arr])
        sortBody = .ok o ∧
      ∃ hp' i, o.st = outSt σ r hp' i ∧ Only r hp hp' ∧
        NaturalSpec (heapList hp r) (heapList hp' r) := by
  obtain ⟨a, b, h⟩ := sortBody_shape
  obtain ⟨⟨_, ext⟩, hrun, hp', i, rfl, ho, pm, hs⟩ := outer_loop σ r a b hp ⟨1, by decide⟩ rfl
  have s1 : Stmt.run ({ σ with heap := hp, env := (some r, ()) } : State InsertionSort [.mem Arr])
      (.declLocal .uint (.fresh "se" 3) (some one)) =
      .ok ⟨outSt σ r hp ⟨1, by decide⟩, List.prefix_refl _⟩ := rfl
  refine ⟨_, by rw [h, Prog.run_cons_ok s1, Prog.run_cons_ok hrun]; rfl, hp', i, rfl, ho, ?_⟩
  exact ⟨(pm.map _).symm, List.pairwise_map.mpr (List.pairwise_iff_getElem.mpr
    fun p q _ hq hpq => Int.toNat_le_toNat (hs p q hq (Nat.le_of_lt hpq) hq))⟩

/-- **`sort(xs)` always returns** where `xs` is set, whatever the length: the caller's state with
only `xs` written, its list a sorted permutation of the entry list. `ret` returns nothing. -/
theorem sort_returns (f : Name) {args : Args InsertionSort Γ₀ [.mem Arr]}
    {ret : CallRet Γ₀ [] Γ₀} (hret : ret = .none ∨ ret = .rets .nil)
    (ha : args.evalT σ = .ok (some r, ())) :
    ∃ o, Stmt.run σ (.call f args ret sortBody) = .ok o ∧
      ∃ hp' : Heap σ.H, o.st = σ.withHeap hp' ∧ Only r σ.heap hp' ∧
        NaturalSpec (heapList σ.heap r) (heapList hp' r) := by
  obtain ⟨⟨_, ext⟩, hrun, hp', i, rfl, ho, hs⟩ := sort_body σ r σ.heap
  refine ⟨⟨σ.withHeap hp', List.prefix_refl _⟩, ?_, hp', rfl, ho, hs⟩
  have hb : sortBody.runR (σ.withEnv (Δ := [.mem Arr]) (some r, ())) = _ := hrun
  show TRun.call args ret sortBody.ext sortBody.runR σ = _
  rw [TRun.call_eq, ha]
  rcases hret with rfl | rfl <;>
  · show (sortBody.runR (σ.withEnv (Δ := [.mem Arr]) (some r, ())) >>= _) = _
    rw [hb]
    show Except.ok (Out.mk (State.withEnv _ (TEnv.wk _ Γ₀ σ.env)) _) = _
    simp only [TEnv.wk_self]
    rfl

/-- **The frame**: storage, ledger, own balance and every other heap object are kept, and
nothing is allocated. -/
theorem sort_frame (f : Name) {args : Args InsertionSort Γ₀ [.mem Arr]}
    {ret : CallRet Γ₀ [] Γ₀} (hret : ret = .none ∨ ret = .rets .nil)
    (ha : args.evalT σ = .ok (some r, ())) {o : Out InsertionSort σ.H Γ₀}
    (hr : Stmt.run σ (.call f args ret sortBody) = .ok o) :
    o.st.storage = σ.storage ∧ o.st.net = σ.net ∧ o.st.selfBalance = σ.selfBalance ∧
      o.st.H = σ.H ∧ ∀ {R : RefTy} (r' : HRef σ.H R), r'.id ≠ r.id →
        o.st.heap.get (r'.wk o.ext) = MObj.wk o.ext R (σ.heap.get r') := by
  obtain ⟨_, hr', hp', hs, ho, -⟩ := sort_returns σ r f hret ha
  cases hr.symm.trans hr'
  obtain ⟨_, ext⟩ := o
  subst hs
  exact ⟨rfl, rfl, rfl, rfl, fun r' h => (ho r' h).trans (MObj.wk_refl _ _).symm⟩

end Run

/-! ## The formulas -/

/-- `requires`: `xs` is set (`{ xs := xs } true`, as in `spec!{ sort }`). -/
def sortReq : Fml InsertionSort [.mem Arr] := Fml.refInputs _ _
/-- `ensures`: the port's sortedness clause. -/
def sortEns : Fml InsertionSort [.oldNet, .old, .mem Arr] :=
  cdlIn![uint[] memory xs, old, oldNet]{
    ∀ uint i; ∀ uint j; (i < j ∧ j < xs.length → xs[i] <= xs[j]) }

section
variable {Γ : Ctx} {τ : State InsertionSort Γ} {q : HRef τ.H Arr}
/-- `xs.length`, `xs[k]` in a formula. -/
abbrev lenTm (x : Idx Γ (.mem Arr)) : Tm InsertionSort Γ (.val .uint) :=
  .app2 .mlen (.app0 .memory) (.pvI x)
abbrev elemTm (x : Idx Γ (.mem Arr)) (k : Idx Γ (.val .uint)) : Tm InsertionSort Γ (.val .uint) :=
  .app2 .read (.app0 .memory) (.app2 (.mat .dyn) (.pvI x) (.pvV k))

/-- `xs.length` denotes the length in the heap. -/
theorem len_denote {x : Idx Γ (.mem Arr)} (h : TEnv.get x τ.env = some q) :
    (lenTm x).denote τ = some (τ.heap.lenU q) := by
  refine Tm.denote_eval τ (s := .val .uint) _ _ ?_
  rw [CloseS.eval_mlen]
  show ((TEnv.get x τ.env : Option (HRef τ.H Arr)).map _).bind _ = _
  rw [h]
  exact Grown.lenId_ref (⟨List.prefix_refl _, τ.heap, ()⟩ : Grown τ.H fun _ => Unit) q

/-- `xs[k]`, in bounds, denotes the element of the list. -/
theorem read_denote {x : Idx Γ (.mem Arr)} (h : TEnv.get x τ.env = some q) (k : Idx Γ (.val .uint))
    (hk : (TEnv.get k τ.env : Word).1.toNat < (words τ.heap q).length) :
    (elemTm x k).denote τ = some (words τ.heap q)[(TEnv.get k τ.env : Word).1.toNat] := by
  refine Tm.denote_eval τ (s := .val .uint) _ _ ?_
  rw [Tm.eval_read]
  show ((((TEnv.get x τ.env : Option (HRef τ.H Arr)).map _).bind _ :
    Option (MAddrT (.prim .uint))).bind _) = _
  rw [h]
  show ((HRef.ofId? τ.H Arr q.id).map _).bind _ = _
  rw [HRef.ofId?_self]
  exact read_word τ.heap q _ hk

/-- The sortedness clause at two indices. -/
theorem sorted_at {x : Idx Γ (.mem Arr)} (h : TEnv.get x τ.env = some q)
    (hs : (heapList τ.heap q).Pairwise (· ≤ ·)) (i j : Idx Γ (.val .uint))
    (hij : (TEnv.get i τ.env : Word).1 < (TEnv.get j τ.env : Word).1)
    (hj : (((lenTm x).denote τ : Option Word).bind fun b =>
      some (decide ((TEnv.get j τ.env : Word).1 < b.1))) = some true) :
    (((elemTm x i).denote τ : Option Word).bind fun a =>
      ((elemTm x j).denote τ : Option Word).bind fun b => some (decide (a.1 ≤ b.1))) =
        some true := by
  rw [len_denote h] at hj
  have hj : (TEnv.get j τ.env : Word).1 < ((words τ.heap q).length : Int) :=
    of_decide_eq_true (Option.some.inj hj)
  have hi := PrimTy.uint_nonneg (TEnv.get i τ.env)
  rw [heapList, List.pairwise_map] at hs
  have hv := List.pairwise_iff_getElem.mp hs (TEnv.get i τ.env : Word).1.toNat
    (TEnv.get j τ.env : Word).1.toNat (by omega) (by omega) (by omega)
  rw [read_denote h i (by omega), read_denote h j (by omega)]
  refine congrArg some (decide_eq_true ?_)
  have := PrimTy.uint_nonneg ((words τ.heap q)[(TEnv.get j τ.env : Word).1.toNat]'(by omega))
  omega
end

/-- **The port's `sortednessTarget` is valid.** Its premise `xs.length <= 8` is not used. -/
theorem sortednessTarget_valid : ⊨ᶠ sortednessTarget := by
  unfold sortednessTarget
  rintro σ x ⟨h0, -⟩
  cases x with
  | none => exact Or.elim h0 False.elim (fun h => by cases h)
  | some q =>
    rw [holds_modal_iff, Prog.runSt_cons]
    obtain ⟨⟨_, ext⟩, hr, hp', rfl, -, -, hs⟩ := sort_returns
      ((σ.push (t := .mem Arr) (some q)).push (t := .mem Arr) (some q)) q "sort"
      (args := .snocMemory .nil Arr (.fresh "mv" 2) (.var .here rfl)) (.inr rfl) rfl
    have hr' := congrArg (Except.map (·.st)) hr
    show Modality.box.afterRunTR _ ((Prog.runSt
      ((σ.push (t := .mem Arr) (some q)).push (t := .mem Arr) (some q)) _).bind _)
    rw [Prog.runSt_cons]
    refine (congrArg (fun X : TRes (State InsertionSort [.mem Arr, .mem Arr]) =>
      Modality.box.afterRunTR _ ((X.bind _).bind _)) hr').mpr ⟨?_, nofun⟩
    intro i j
    simp only [close_rw_s]
    exact fun h => sorted_at (τ := ((((σ.push (t := .mem Arr) (some q)).push (t := .mem Arr)
      (some q)).withHeap hp').push (t := .val .uint) i).push (t := .val .uint) j)
      (q := q) rfl hs (.there .here) .here (of_decide_eq_true h)

/-- **The total specification** of the body: where `xs` is set it ends with `xs` sorted, exhaustion
aside (`sort_returns` excludes it); where `xs` is unset it reverts. -/
theorem sort_total : TotalSpec (Γ := []) .none sortBody sortReq sortEns .tt := by
  constructor <;> rintro ⟨st, H, hp, ⟨_ | q, ⟨⟩⟩, nt, sb, tx⟩ h
  · exact Or.elim h False.elim (fun h => by cases h)
  · obtain ⟨⟨_, ext⟩, hr, hp', i, rfl, -, -, hs⟩ := sort_body
      (⟨st, H, hp, (), nt, sb, tx⟩ : State InsertionSort []) q hp
    show Modality.diamond.afterRunTR _ (Except.map _ (Prog.run _ sortBody))
    erw [hr]
    refine ⟨⟨fun i j => ?_, trivial⟩, nofun⟩
    simp only [close_rw_s]
    exact fun h => sorted_at (q := q) rfl hs (.there .here) .here (of_decide_eq_true h)
  · obtain ⟨a, b, e⟩ := sortBody_shape
    refine ⟨.revert, ?_, .inl rfl⟩
    have s1 : Stmt.run (⟨st, H, hp, (none, ()), nt, sb, tx⟩ : State InsertionSort [.mem Arr])
        (.declLocal .uint (.fresh "se" 3) (some one)) =
        .ok ⟨⟨st, H, hp, ((⟨1, by decide⟩ : Word), none, ()), nt, sb, tx⟩, List.prefix_refl _⟩ :=
      rfl
    refine (congrArg _ e).trans ((Prog.run_cons_ok s1).trans ?_)
    have s2 := Stmt.run_loop (Γ := OutCtx) ⟨st, H, hp, (⟨1, by decide⟩, none, ()), nt, sb, tx⟩
      a outerCond (outerBody b)
    rw [TLoop.run_of_iterN (n := 1) (r := .error .revert) rfl] at s2
    show Except.map _ (TRun.seq (Stmt.loop a outerCond (outerBody b)).runR _ _) = _
    rw [TRun.seq, show (Stmt.loop a outerCond (outerBody b)).runR _ = _ from s2]
    rfl
  · exact absurd (fun _ _ => trivial) h

/-! ## Control -/

/-- Sortedness alone is not `NaturalSpec`: `[0, 0]` is sorted and no permutation of `[2, 1]`. -/
theorem sorted_not_natural : ∃ before after : List Nat,
    after.Pairwise (· ≤ ·) ∧ ¬ NaturalSpec before after :=
  ⟨[2, 1], [0, 0], by decide, fun h => absurd h.1 (by decide)⟩

-- The results rest on the standard axioms only.
open Lean Elab Command in run_elab do
  for decl in [``inner_loop, ``outer_loop, ``sort_returns, ``sort_frame, ``sort_total,
      ``sortednessTarget_valid, ``sorted_not_natural] do
    let deps ← collectAxioms decl
    unless deps.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "unexpected logical dependencies of {decl}: {deps}"

end Solidity.Examples.TotalSpecs.InsertionSort
