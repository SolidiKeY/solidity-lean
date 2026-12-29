import Solidity.Examples.Benchmark.MemoryAlgorithms.PrefixSums
import Solidity.Examples.TotalSpecs.Support
import Solidity.Taclets.Loops.LoopRun
import Solidity.Theory.Typed.Mem

/-!
# The exact outcome of `prefixSums`

`prefixSums(xs, out)` of `Examples/Benchmark/MemoryAlgorithms/PrefixSums.lean` fills the
caller's `out` with the prefix sums of `xs`.  No clause states the sum, so both halves are
stated of the run, from any state and for any arguments that evaluate; no loop rule is used.

* `write_keeps_xs`: under the port's premise `out` is not `xs`, and a write to it keeps `xs`.
* `loop_long`: by induction on the remaining length, `out[j]` is the sum of the first `j`
  elements for `j ≤ xs.length` (`Filled.sums`), or the loop reverts and the sum overflows.
* `call_returns_iff`: the call returns exactly if `Fits`: both arrays set, `out` longer than
  `xs`, the whole sum below `2 ^ 256`.  Otherwise it reverts (`call_revert`), as with an aliased
  `out` (`not_fits_alias`).
* `call_ok`: the state after the call is the caller's but for the heap, which keeps `xs`, the
  later slots of `out` (`Filled.rest`) and every other object (`Filled.kept`).
* `Filled.ensures`, `correctnessTarget_valid`: the port's ensures and its contract.  The contract
  is a box, so a call that reverts meets it; its length premise is not used.
* Controls: `same_length_reverts`, `portRequires_not_total` and two concrete runs of the body.

Exhaustion: a box and the normal half of a total specification accept an `exhausted` run.  None
occurs: each run is shown to be `.ok` or `.error .revert`, so it neither exhausts nor diverges.
-/

namespace Solidity.Examples.TotalSpecs.PrefixSums

open Solidity.Examples.Benchmark.MemoryAlgorithms.PrefixSums
open Solidity.Taclets.LoopRun
open scoped Scoped
local instance : InContract := ⟨PrefixSums⟩
abbrev Words : RefTy := .array (.prim .uint)
/-- The parameters, the last one first: `out`, `xs`. -/
abbrev Ps : Ctx := [.mem Words, .mem Words]
local notation "Word" => PrimTy.Denote PrimTy.uint
local notation "⟪" s "⟫" => Out.mk s (List.prefix_refl _)
def prefixCall : Fml PrefixSums [] := dl!{ [ uint[] memory xs; uint[] memory out; prefixSums(xs, out); ] true }
/-- The body of `prefixSums`, as the call elaborates it. -/
abbrev callee : Prog PrefixSums Ps (.val .uint :: Ps) := call_part% 2 prefixCall
/-- `i < xs.length` -/
def guard : Val PrefixSums (.val .uint :: Ps) .bool :=
  .binop .lt rfl rfl (.simple (.local .here)) (.mlen (.var (.there (.there .here)) rfl) rfl)
/-- `out[0] = 0;` -/
def clear : Stmt PrefixSums Ps Ps :=
  .assignMem (.index .dyn (.var .here rfl) (.simple (.lit 0 rfl))) (.val (.simple (.lit 0 rfl)))
/-- `out[i + 1] = out[i] + xs[i];` -/
def store : Stmt PrefixSums (.val .uint :: Ps) (.val .uint :: Ps) :=
  .assignMem (.index .dyn (.var (.there .here) rfl)
      (.binop .add rfl rfl (.simple (.local .here)) (.simple (.lit 1 rfl))))
    (.val (.binop .add rfl rfl
      (.readMem (.index .dyn (.var (.there .here) rfl) (.simple (.local .here))))
      (.readMem (.index .dyn (.var (.there (.there .here)) rfl) (.simple (.local .here))))))
def turn : Prog PrefixSums (.val .uint :: Ps) (.val .uint :: Ps) :=
  .cons store (.cons (.incDec .postInc rfl (.local .here)) .nil)
theorem callee_shape : ∃ x a, callee = .cons clear (.cons (.declLocal .uint x (some (.simple (.lit 0 rfl))))
    (.cons (.loop a guard turn) .nil)) := ⟨_, _, rfl⟩

variable {Γ : Ctx} (σ : State PrefixSums Γ) (out xs : HRef σ.H Words) {H : HTy}
/-- The words of an array object. -/
abbrev words (hp : Heap H) (r : HRef H Words) : List Word := MObj.elems .dyn (hp.get r)
/-- `r[k] = v`, in bounds. -/
abbrev put (hp : Heap H) (r : HRef H Words) (k : Nat) (v : Word) : Heap H :=
  hp.set r (MObj.setElem .dyn (hp.get r) k v)
/-- `0` -/
abbrev word0 : Word := PrimTy.ofLit .uint 0 rfl
/-- The loop's head: `i` and the parameters. -/
abbrev head (hp : Heap σ.H) (i : Word) : State PrefixSums (.val .uint :: Ps) :=
  (σ.withHeap hp).withEnv (i, some out, some xs, ())
theorem ofInt_eq {n : Int} {w : Word} (h : w.1 = n) : PrimTy.ofInt? .uint n = some w := by
  subst h; exact dif_pos w.2
theorem ofInt_none {n : Int} (h : ¬ n < 2 ^ 256) : PrimTy.ofInt? .uint n = none :=
  dif_neg (by simp only [PrimTy.inRange, decide_eq_true_eq]; omega)

/-! ## One turn -/
theorem store_run (hp : Heap σ.H) (i : Word) : Stmt.run (head σ out xs hp i) store = (do
    let v ← (do
      let a ← TRes.ofOpt (hp.index out .dyn i); let b ← TRes.ofOpt (hp.index xs .dyn i)
      TRes.ofOpt (PrimTy.ofInt? .uint (a.1 + b.1)))
    let ad ← (do let k ← TRes.ofOpt (PrimTy.ofInt? .uint (i.1 + 1)); pure (MAddr.index out .dyn k))
    let hp' ← TRes.ofOpt (hp.writeAddr ad v)
    pure ⟪head σ out xs hp' i⟫) := rfl
theorem inc_run (hp : Heap σ.H) {i w : Word} (h : PrimTy.ofInt? .uint (i.1 + 1) = some w) :
    Stmt.run (head σ out xs hp i) (.incDec .postInc rfl (.local .here)) = .ok ⟪head σ out xs hp w⟫ := by
  show TRun.incDec _ _ _ = _
  simp only [TRun.incDec, OpLoc.bumpT, Solidity.bumpT, IncDec.isIncrement, PrimTy.key, if_true,
    TEnv.get, bind, Except.bind, pure, Except.pure, State.withEnv, TRes.ofOpt, h]
  rfl
/-- The loop's body as `Stmt.run_loop` iterates it. -/
abbrev iter (H : HTy) (o : Out PrefixSums H (.val .uint :: Ps)) : TRes (Out PrefixSums H (.val .uint :: Ps)) :=
  (Prog.run o.st turn).map fun o' => ⟨o'.st.drop turn.ext, o.ext.trans o'.ext⟩
abbrev goesOn (H : HTy) (o : Out PrefixSums H (.val .uint :: Ps)) : TRes Bool := guard.evalT o.st
local notation "step" => TLoop.step (iter (State.H σ)) (goesOn (State.H σ))
/-- The loop from the heap `hp` and `i`. -/
abbrev loopFrom (σ : State PrefixSums Γ) (out xs : HRef σ.H Words) (hp : Heap σ.H) (i : Word) :=
  TLoop.run (iter σ.H) (goesOn σ.H) ⟪head σ out xs hp i⟫
theorem step_ok {hp hp' : Heap σ.H} {i w : Word} (hi : i.1 < (hp.len xs .dyn : Int))
    (hw : PrimTy.ofInt? .uint (i.1 + 1) = some w)
    (hs : Stmt.run (head σ out xs hp i) store = .ok ⟪head σ out xs hp' i⟫) :
    step ⟪head σ out xs hp i⟫ = .inl ⟪head σ out xs hp' w⟫ := by
  refine step_of (congrArg Except.ok (decide_eq_true hi)) ?_
  show Except.map _ (Prog.run (head σ out xs hp i) turn) = _
  rw [turn, Prog.run_cons_ok hs, Prog.run_cons_ok (inc_run σ out xs hp' hw)]
  rfl
theorem step_revert {hp : Heap σ.H} {i : Word} (hi : i.1 < (hp.len xs .dyn : Int))
    (hs : Stmt.run (head σ out xs hp i) store = .error .revert) :
    step ⟪head σ out xs hp i⟫ = .inr (.error .revert) := by
  have hc : guard.evalT (head σ out xs hp i) = .ok true := congrArg Except.ok (decide_eq_true hi)
  simp only [TLoop.step, goesOn, hc, iter, turn, run_cons_error hs, Except.map]
theorem step_exit {hp : Heap σ.H} {i : Word} (hi : ¬ i.1 < (hp.len xs .dyn : Int)) :
    step ⟪head σ out xs hp i⟫ = .inr (.ok ⟪head σ out xs hp i⟫) := by
  have hc : guard.evalT (head σ out xs hp i) = .ok false := congrArg Except.ok (decide_eq_false hi)
  simp only [TLoop.step, goesOn, hc]
/-- The step at `i = n < xs.length`: the sum is written past `n`, if it fits and the slot is there. -/
theorem turn_step (hp : Heap σ.H) {n : Nat} {i a b : Word} (hi : i.1 = n)
    (ha : (words hp out)[n]? = some a) (hb : (words hp xs)[n]? = some b) :
    ∃ w : Word, w.1 = (n + 1 : Nat) ∧
      step ⟪head σ out xs hp i⟫ = if a.1 + b.1 < 2 ^ 256 ∧ n + 1 < hp.len out .dyn then .inl
        ⟪head σ out xs (put hp out (n + 1) (uintD (a.1 + b.1))) w⟫ else .inr (.error .revert) := by
  have hn : n < hp.len xs .dyn := (List.getElem?_eq_some_iff.1 hb).1
  have hl := hp.len_dyn_lt xs
  obtain ⟨w, hw⟩ : ∃ w : Word, w.1 = (n + 1 : Nat) := ⟨uintD _, uintD_val (by omega) (by omega)⟩
  refine ⟨w, hw, ?_⟩
  have hi' : i.1 < (hp.len xs .dyn : Int) := by omega
  have ha' : hp.index out .dyn i = some a := by rw [Heap.index, show i.1.toNat = n by omega]; exact ha
  have hb' : hp.index xs .dyn i = some b := by rw [Heap.index, show i.1.toNat = n by omega]; exact hb
  have hk : PrimTy.ofInt? .uint (i.1 + 1) = some w := ofInt_eq (by omega)
  have hs := store_run σ out xs hp i
  simp only [ha', hb', hk, TRes.ofOpt, ok_bind, pure, Except.pure, Heap.writeAddr, Heap.setIndex,
    show w.1.toNat = n + 1 by omega] at hs
  by_cases hab : a.1 + b.1 < 2 ^ 256
  · have ha0 := uint_bounds a; have hb0 := uint_bounds b
    simp only [ofInt_eq (uintD_val (by omega) hab), ok_bind] at hs
    by_cases ho : n + 1 < hp.len out .dyn
    · rw [if_pos ⟨hab, ho⟩]
      rw [if_pos (show _ < List.length _ from ho)] at hs
      exact step_ok σ out xs hi' hk hs
    · rw [if_neg fun h => ho h.2]
      rw [if_neg (show ¬ _ < List.length _ from ho)] at hs
      exact step_revert σ out xs hi' hs
  · rw [if_neg fun h => hab h.1]
    exact step_revert σ out xs hi' (hs.trans (by rw [ofInt_none hab]; rfl))

/-! ## Sums and memory -/
/-- The sum of the first `k` elements of `xs`, in the heap the call starts in. -/
def psum (k : Nat) : Nat := (((words σ.heap xs).take k).map (·.1.toNat)).sum
theorem psum_succ {n : Nat} {b : Word} (hb : (words σ.heap xs)[n]? = some b) :
    psum σ xs (n + 1) = psum σ xs n + b.1.toNat := by
  simp only [psum, List.take_succ, hb, Option.toList_some, List.map_append, List.sum_append_nat,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
theorem psum_le (n : Nat) : psum σ xs n ≤ psum σ xs (σ.heap.len xs .dyn) := by
  have h := congrArg (fun l => (l.map (·.1.toNat)).sum) (List.take_append_drop n (words σ.heap xs))
  simp only [List.map_append, List.sum_append_nat] at h
  simp only [psum, show (words σ.heap xs).take (σ.heap.len xs .dyn) = words σ.heap xs from List.take_length]
  omega
theorem words_put_same (hp : Heap H) (r : HRef H Words) (k : Nat) (v : Word) :
    words (put hp r k v) r = (words hp r).set k v := by
  simp only [words, put, Heap.get_set_same, MObj.elems_setElem]
theorem len_put (hp : Heap H) (r r' : HRef H Words) (k : Nat) (v : Word) :
    (put hp r k v).len r' .dyn = hp.len r' .dyn := by
  by_cases e : r.id = r'.id
  · obtain ⟨-, h⟩ := HRef.heq_of_id r r' e
    cases h; exact (congrArg List.length (words_put_same ..)).trans List.length_set
  · simp only [Heap.len, put, Heap.get_set_ne _ _ _ e]
/-- A longer `out` is another array than `xs`. -/
theorem ne_of_longer {hp : Heap H} {out xs : HRef H Words} (h : hp.len xs .dyn < hp.len out .dyn) :
    out.id ≠ xs.id := fun e => by
  obtain ⟨-, h'⟩ := HRef.heq_of_id out xs e
  cases h'; exact Nat.lt_irrefl _ h

/-- **Under the port's premise `out` and `xs` differ, and a write to `out` keeps `xs`.** -/
theorem write_keeps_xs {hp : Heap H} {out xs : HRef H Words}
    (h : hp.len out .dyn = hp.len xs .dyn + 1) (k : Nat) (v : Word) :
    out.id ≠ xs.id ∧ (put hp out k v).get xs = hp.get xs :=
  have hne := ne_of_longer (show hp.len xs .dyn < hp.len out .dyn by omega)
  ⟨hne, Heap.get_set_ne _ _ _ hne _⟩

/-- `out[j]` is the sum of the first `j` elements of `xs` for `j ≤ n`; its later slots, its
length and every other object are kept. -/
structure Filled (n : Nat) (hp : Heap σ.H) : Prop where
  len : hp.len out .dyn = σ.heap.len out .dyn
  sums : ∀ j, j ≤ n → ∃ v, (words hp out)[j]? = some v ∧ v.1 = psum σ xs j
  rest : ∀ j, n < j → (words hp out)[j]? = (words σ.heap out)[j]?
  kept : ∀ {R : RefTy} (r : HRef σ.H R), out.id ≠ r.id → hp.get r = σ.heap.get r

variable {σ out xs}
theorem Filled.zero (h : 0 < σ.heap.len out .dyn) : Filled σ out xs 0 (put σ.heap out 0 word0) where
  len := len_put ..
  sums j hj := by
    obtain rfl : j = 0 := by omega
    exact ⟨word0, by rw [words_put_same]; exact List.getElem?_set_self h, rfl⟩
  rest j hj := by rw [words_put_same, List.getElem?_set_ne (by omega)]
  kept r hr := Heap.get_set_ne _ _ _ hr _
theorem Filled.succ {n : Nat} {hp : Heap σ.H} (h : Filled σ out xs n hp) {v : Word}
    (hv : v.1 = psum σ xs (n + 1)) (ho : n + 1 < hp.len out .dyn) :
    Filled σ out xs (n + 1) (put hp out (n + 1) v) where
  len := (len_put ..).trans h.len
  sums j hj := by
    rw [words_put_same]
    by_cases e : j = n + 1
    · subst e; exact ⟨v, List.getElem?_set_self ho, hv⟩
    · rw [List.getElem?_set_ne (Ne.symm e)]; exact h.sums j (by omega)
  rest j hj := by rw [words_put_same, List.getElem?_set_ne (by omega)]; exact h.rest j (by omega)
  kept r hr := (Heap.get_set_ne _ _ _ hr _).trans (h.kept r hr)

/-! ## The loop -/
theorem run_exit {α : Type} {body : α → TRes α} {c : α → TRes Bool} {s : α} {r : TRes α}
    (h : TLoop.step body c s = .inr r) : TLoop.run body c s = r := by rw [TLoop.run_unfold, h]
/-- **`out` longer than `xs`**, by induction on the remaining length `m`: the
loop ends with `out` filled, or reverts and the whole sum overflows. -/
theorem loop_long (hlong : σ.heap.len xs .dyn < σ.heap.len out .dyn) : (m n : Nat) → (hp : Heap σ.H) →
    (i : Word) → i.1 = n → n + m = σ.heap.len xs .dyn → Filled σ out xs n hp →
    (∃ hp' i', Filled σ out xs (σ.heap.len xs .dyn) hp' ∧
      loopFrom σ out xs hp i = .ok ⟪head σ out xs hp' i'⟫) ∨
    (2 ^ 256 ≤ psum σ xs (σ.heap.len xs .dyn) ∧ loopFrom σ out xs hp i = .error .revert)
  | 0, n, hp, i, hi, hm, hf => by
    have hx : hp.len xs .dyn = σ.heap.len xs .dyn :=
      congrArg (fun o => (MObj.elems .dyn o).length) (hf.kept xs (ne_of_longer hlong))
    exact .inl ⟨hp, i, (show n = _ from hm) ▸ hf, run_exit (step_exit σ out xs (by omega))⟩
  | m + 1, n, hp, i, hi, hm, hf => by
    have hk : words hp xs = words σ.heap xs := congrArg _ (hf.kept xs (ne_of_longer hlong))
    obtain ⟨a, ha, hav⟩ := hf.sums n (Nat.le_refl _)
    have hn : n < (words hp xs).length := by rw [hk]; show n < σ.heap.len xs .dyn; omega
    obtain ⟨b, hb⟩ : ∃ b, (words hp xs)[n]? = some b := ⟨_, List.getElem?_eq_getElem hn⟩
    have hs := psum_succ σ xs (hk ▸ hb)
    have hb0 := uint_bounds b; have hlen := hf.len
    obtain ⟨w, hw, h⟩ := turn_step σ out xs hp hi ha hb
    rw [loopFrom, TLoop.run_unfold, h]
    by_cases h : a.1 + b.1 < 2 ^ 256
    · rw [if_pos ⟨h, by omega⟩]
      exact loop_long hlong m (n + 1) _ w hw (by omega)
        (hf.succ (by rw [uintD_val (by omega) h, hs, hav]; omega) (by omega))
    · rw [if_neg fun h' => h h'.1]
      exact have hle := psum_le σ xs (n + 1); .inr ⟨by omega, rfl⟩

/-- **`out` no longer than `xs`** (the same array included) and `i` within `out`: the loop reverts,
at the first write past `out`'s end if not before. -/
theorem loop_short : (m n : Nat) → (hp : Heap σ.H) → (i : Word) → i.1 = n →
    n + (m + 1) = hp.len out .dyn → hp.len out .dyn ≤ hp.len xs .dyn →
    loopFrom σ out xs hp i = .error .revert
  | m, n, hp, i, hi, hm, hle => by
    have ha := List.getElem?_eq_getElem (l := words hp out) (show n < hp.len out .dyn by omega)
    have hb := List.getElem?_eq_getElem (l := words hp xs) (show n < hp.len xs .dyn by omega)
    obtain ⟨w, hw, h⟩ := turn_step σ out xs hp hi ha hb
    rw [loopFrom, TLoop.run_unfold]
    split at h <;> rw [h]
    cases m with
    | zero => omega
    | succ m => exact loop_short m (n + 1) _ w hw (by rw [len_put]; omega) (by rw [len_put, len_put]; exact hle)

/-! ## The call -/
variable (σ)
/-- **The success condition** of a call from `σ` with the arguments `a`: both
arrays set, `out` longer than `xs`, the whole sum a `uint256`. -/
def Fits (σ : State PrefixSums Γ) (a : TEnv PrefixSums σ.H Ps) : Prop := ∃ out xs : HRef σ.H Words,
  a = (some out, some xs, ()) ∧ σ.heap.len xs .dyn < σ.heap.len out .dyn ∧
    psum σ xs (σ.heap.len xs .dyn) < 2 ^ 256
theorem clear_run (out : HRef σ.H Words) (x : Option (HRef σ.H Words)) :
    Stmt.run (σ.withEnv (some out, x, ()) : State PrefixSums Ps) clear =
      if 0 < σ.heap.len out .dyn then .ok ⟪(σ.withHeap (put σ.heap out 0 word0)).withEnv (some out, x, ())⟫
      else .error .revert := by
  show (do
    let hp' ← TRes.ofOpt (if 0 < σ.heap.len out .dyn then some (put σ.heap out 0 word0) else none)
    pure ⟪(σ.withHeap hp').withEnv (some out, x, ())⟫ : TRes (Out PrefixSums σ.H Ps)) = _
  by_cases h : 0 < σ.heap.len out .dyn <;> simp only [h, if_true, if_false] <;> rfl
/-- The body with a nonempty `out` is the loop from `0`, `out[0]` cleared. -/
theorem callee_run (h : 0 < σ.heap.len out .dyn) {r : TRes (Out PrefixSums σ.H (.val .uint :: Ps))}
    (hl : loopFrom σ out xs (put σ.heap out 0 word0) word0 = r) :
    Prog.run (σ.withEnv (Δ := Ps) (some out, some xs, ())) callee = r := by
  obtain ⟨x, a, hc⟩ := callee_shape
  have h2 : Stmt.run ((σ.withHeap (put σ.heap out 0 word0)).withEnv (Δ := Ps) (some out, some xs, ()))
      (.declLocal .uint x (some (.simple (.lit 0 rfl)))) =
      .ok ⟪head σ out xs (put σ.heap out 0 word0) word0⟫ := rfl
  have h3 : Stmt.run (head σ out xs (put σ.heap out 0 word0) word0) (.loop a guard turn) = r := hl
  rw [hc, Prog.run_cons_ok ((clear_run ..).trans (if_pos h)), Prog.run_cons_ok h2]
  cases r with
  | ok o => rw [Prog.run_cons_ok h3]; rfl
  | error e => rw [run_cons_error h3]; rfl
/-- **Where the call fits, the body ends** with `out` filled to `xs.length`. -/
theorem callee_ok {a : TEnv PrefixSums σ.H Ps} (hf : Fits σ a) :
    ∃ out xs hp i, a = (some out, some xs, ()) ∧ out.id ≠ xs.id ∧
      Filled σ out xs (σ.heap.len xs .dyn) hp ∧ Prog.run (σ.withEnv a) callee = .ok ⟪head σ out xs hp i⟫ := by
  obtain ⟨out, xs, rfl, hlong, hsum⟩ := hf
  have h0 : 0 < σ.heap.len out .dyn := by omega
  rcases loop_long hlong _ 0 _ word0 rfl (Nat.zero_add _) (Filled.zero h0) with ⟨hp, i, hf, hl⟩ | ⟨h, -⟩
  · exact ⟨out, xs, hp, i, rfl, ne_of_longer hlong, hf, callee_run σ h0 hl⟩
  · omega

/-- **Otherwise the body reverts**: an unset array, `out` no longer than `xs`
(so also `out` and `xs` the same array), or a sum past `2^256`. -/
theorem callee_revert {a : TEnv PrefixSums σ.H Ps} (hf : ¬ Fits σ a) :
    Prog.run (σ.withEnv a) callee = .error .revert := by
  obtain ⟨o, x, ⟨⟩⟩ := a
  obtain ⟨n, ann, hc⟩ := callee_shape
  cases o with
  | none => rw [hc]; exact run_cons_error rfl
  | some out =>
    by_cases h0 : 0 < σ.heap.len out .dyn
    · cases x with
      | none =>
        rw [hc, Prog.run_cons_ok ((clear_run ..).trans (if_pos h0)), Prog.run_cons_ok rfl,
          run_cons_error (e := .revert)]
        · rfl
        · rw [Stmt.run_loop]; exact run_exit rfl
      | some xs =>
        by_cases hlong : σ.heap.len xs .dyn < σ.heap.len out .dyn
        · rcases loop_long hlong _ 0 _ word0 rfl (Nat.zero_add _) (Filled.zero h0) with ⟨hp, i, hF, hl⟩ | ⟨-, hl⟩
          · obtain ⟨v, -, hv⟩ := hF.sums _ (Nat.le_refl _); have := uint_bounds v
            exact absurd ⟨out, xs, rfl, hlong, by omega⟩ hf
          · exact callee_run σ h0 hl
        · exact callee_run σ h0 (loop_short (σ.heap.len out .dyn - 1) 0 _ word0 rfl
            (by rw [len_put]; omega) (by rw [len_put, len_put]; omega))
    · rw [hc]; exact run_cons_error ((clear_run ..).trans (if_neg h0))
variable (f : Name) {args : Args PrefixSums Γ Ps} {a : TEnv PrefixSums σ.H Ps}
theorem call_run (ha : args.evalT σ = .ok a) : Stmt.run σ (.call f args .none callee) =
    TRun.callFrom (.none : CallRet Γ [] Γ) callee.ext callee.runR σ ⟪σ.withEnv a⟫ := by
  show TRun.call args (.none : CallRet Γ [] Γ) callee.ext callee.runR σ = _
  rw [TRun.call_eq, ha]; rfl

/-- **The normal half**, for a call with no result from any caller state `σ`:
`out` is filled, `xs` and the caller's state but for the heap are kept. -/
theorem call_ok (ha : args.evalT σ = .ok a) (hf : Fits σ a) :
    ∃ out xs hp, a = (some out, some xs, ()) ∧ out.id ≠ xs.id ∧ hp.get xs = σ.heap.get xs ∧
      Filled σ out xs (σ.heap.len xs .dyn) hp ∧ Stmt.run σ (.call f args .none callee) = .ok ⟪σ.withHeap hp⟫ := by
  obtain ⟨out, xs, hp, _, he, hne, hF, hr⟩ := callee_ok σ hf
  refine ⟨out, xs, hp, he, hne, hF.kept xs hne, hF, ?_⟩
  rw [call_run σ f ha, TRun.callFrom, show callee.runR (σ.withEnv a) = _ from hr]
  show Except.ok _ = _; simp only [TEnv.wk_self]; rfl
/-- **The exceptional half**: every other call reverts. -/
theorem call_revert (ha : args.evalT σ = .ok a) (hf : ¬ Fits σ a) :
    Stmt.run σ (.call f args .none callee) = .error .revert := by
  rw [call_run σ f ha, TRun.callFrom, show callee.runR (σ.withEnv a) = _ from callee_revert σ hf]; rfl

/-- **The exact success condition.** -/
theorem call_returns_iff (ha : args.evalT σ = .ok a) :
    (∃ o, Stmt.run σ (.call f args .none callee) = .ok o) ↔ Fits σ a := by
  refine ⟨fun ⟨o, ho⟩ => Classical.byContradiction fun hf => ?_, fun hf => ?_⟩
  · rw [call_revert σ f ha hf] at ho; cases ho
  · obtain ⟨_, _, _, -, -, -, -, h⟩ := call_ok σ f ha hf; exact ⟨_, h⟩
/-- The same array as `out` and `xs` never fits. -/
theorem not_fits_alias (r : HRef σ.H Words) : ¬ Fits σ (some r, some r, ()) :=
  fun ⟨_, _, he, h, _⟩ => by cases he; exact Nat.lt_irrefl _ h

/-! ## The port's clauses -/
variable {σ}

/-- **The port's two ensures** from a filled `out`: `out[0]` is zero and
`out[j + 1]` is `out[j] + xs[j]` below `xs.length`. -/
theorem Filled.ensures {hp : Heap σ.H} (hF : Filled σ out xs (σ.heap.len xs .dyn) hp) (hne : out.id ≠ xs.id) :
    (∃ z, (words hp out)[0]? = some z ∧ z.1 = 0) ∧
    ∀ j, j < hp.len xs .dyn → ∃ v a b, (words hp out)[j + 1]? = some v ∧
      (words hp out)[j]? = some a ∧ (words hp xs)[j]? = some b ∧ v.1 = a.1 + b.1 := by
  have hk : words hp xs = words σ.heap xs := congrArg _ (hF.kept xs hne)
  refine ⟨hF.sums 0 (Nat.zero_le _), fun j hj => ?_⟩
  have hj' : j < (words σ.heap xs).length := hk ▸ hj
  obtain ⟨v, hv, hvs⟩ := hF.sums (j + 1) hj'
  obtain ⟨a, ha, has⟩ := hF.sums j (Nat.le_of_lt hj')
  obtain ⟨b, hb⟩ : ∃ b, (words hp xs)[j]? = some b := ⟨_, List.getElem?_eq_getElem hj⟩
  have hs := psum_succ σ xs (hk ▸ hb); have := uint_bounds b
  exact ⟨v, a, b, hv, ha, hb, by omega⟩
variable {Δ : Ctx} {τ : State PrefixSums Δ} {r : HRef τ.H Words}
/-! `r.length`, `r[e]` and `a + b`, as a clause reads them. -/
theorem eval_len {i : Idx Δ (.mem Words)} (hi : TEnv.get i τ.env = some r) :
    (Tm.app2 .mlen (.app0 .memory) (.pvI i)).eval τ = some (τ.heap.lenU r) := by
  show ((TEnv.get i τ.env : Option (HRef τ.H Words)).map (·.id)).bind (fun id => τ.glob.memT.lenId _ id) = _
  rw [hi]; exact Grown.lenId_ref τ.glob.memT r
theorem eval_elem {i : Idx Δ (.mem Words)} (hi : TEnv.get i τ.env = some r)
    {e : Tm PrefixSums Δ (.val .uint)} {k v : Word} (hk : e.eval τ = some k)
    (hv : (words τ.heap r)[k.1.toNat]? = some v) :
    (Tm.app2 .read (.app0 .memory) (.app2 (.mat .dyn) (.pvI i) e)).eval τ = some v := by
  show Op2.eval τ.glob .read (some τ.glob.memT) (Op2.eval τ.glob (.mat .dyn)
    ((TEnv.get i τ.env : Option (HRef τ.H Words)).map (·.id)) (e.eval τ)) = _
  rw [Op2.eval_eq_evalM, Op2.eval_eq_evalM, hi, hk]
  show ((HRef.ofId? τ.H Words r.id).map (MAddr.index · .dyn k)).bind τ.heap.readAddr = _
  rw [HRef.ofId?_self]; exact hv
theorem eval_add {a b : Tm PrefixSums Δ (.val .uint)} {x y z : Word} {h}
    (ha : a.eval τ = some x) (hb : b.eval τ = some y) (hz : z.1 = x.1 + y.1) :
    (Tm.app2 (.binop .add h) a b).eval τ = some z := by
  show (a.eval τ).bind (fun x => (b.eval τ).bind fun y => PrimTy.ofInt? .uint (x.1 + y.1)) = _
  rw [ha, hb]; exact ofInt_eq hz
theorem denote_some {t : Tm PrefixSums Δ (.val .uint)} {v : Word} (h : t.eval τ = some v) :
    t.denote τ = some v := Tm.denote_eval τ t v h

/-- **The port's contract is valid**, `correctnessTarget`; a derivation in the calculus stays open. -/
theorem correctnessTarget_valid : ⊨ᶠ correctnessTarget := by
  intro σ0 x o _
  refine (holds_modal_iff _ _ _ _).2 ?_
  rcases x with _ | xs
  · exact Modality.afterRunTR_box_of_revert (.inl rfl)
  rcases o with _ | out
  · exact Modality.afterRunTR_box_of_revert (.inl rfl)
  let τ : State PrefixSums [.mem Words, .mem Words, .mem Words, .mem Words] :=
    σ0.withEnv (some out, some xs, some out, some xs, σ0.env)
  let args : Args PrefixSums [.mem Words, .mem Words, .mem Words, .mem Words] Ps :=
    (Args.nil.snocMemory Words (.fresh "mv" 3) (.var (.there .here) rfl)).snocMemory Words
      (.fresh "mv" 4) (.var .here rfl)
  have ha : args.evalT τ = .ok (some out, some xs, ()) := rfl
  iterate 2
    rw [Prog.runSt_cons, Stmt.runSt_declMem]
    simp only [MPath.mvalT, TEnv.get, State.push, Except.map, Except.bind]
  rw [Prog.runSt_single, Stmt.runSt]
  generalize hg : Stmt.run _ (Stmt.call _ _ _ _) = res
  by_cases hf : Fits τ (some out, some xs, ())
  · obtain ⟨_, _, hp, he, hne, -, hF, hr⟩ := call_ok τ "prefixSums" ha hf
    cases he; cases hr.symm.trans hg
    obtain ⟨⟨z, hz, hz0⟩, hrec⟩ := hF.ensures hne
    refine ⟨⟨?_, fun j hj => ?_⟩, nofun⟩
    · exact (denote_some (eval_elem (τ := τ.withHeap hp) (r := out) (k := PrimTy.ofLit .uint 0 rfl)
        rfl rfl hz)).trans (congrArg some (Subtype.ext hz0))
    · let υ : State PrefixSums [.val .uint, .mem Words, .mem Words, .mem Words, .mem Words] :=
        (τ.withHeap hp).push (t := .val .uint) j
      have hj0 := uint_bounds j
      replace hj : ((Tm.app2 .mlen (.app0 .memory) (.pvI (.there (.there (.there (.there .here)))))).denote υ).bind
        (fun n : Word => some (decide (j.1 < n.1))) = some true := hj
      rw [denote_some (eval_len (τ := υ) (r := xs) rfl)] at hj
      have hj : j.1 < (hp.len xs .dyn : Int) := of_decide_eq_true (Option.some.inj hj)
      obtain ⟨v, x, y, hv, hx, hy, hs⟩ := hrec j.1.toNat (by omega)
      have hl := hp.len_dyn_lt xs
      have hk : (uintD (j.1 + 1)).1 = j.1 + 1 := uintD_val (by omega) (by omega)
      have e1 := eval_add (τ := υ) (a := .pvV .here) (b := .app0 (.lit (PrimTy.ofLit .uint 1 rfl)))
        (z := uintD (j.1 + 1)) (h := rfl) rfl rfl hk
      have h1 := eval_elem (τ := υ) (i := .there (.there (.there .here))) (r := out) rfl e1 (v := v)
        (by rw [hk, show (j.1 + 1).toNat = j.1.toNat + 1 by omega]; exact hv)
      exact (denote_some h1).trans (denote_some (eval_add (h := rfl)
        (eval_elem (τ := υ) (i := .there (.there (.there .here))) (e := .pvV .here) (r := out) rfl rfl hx)
        (eval_elem (τ := υ) (i := .there (.there (.there (.there .here)))) (e := .pvV .here) (r := xs)
          rfl rfl hy) hs)).symm
  · cases (call_revert τ "prefixSums" ha hf).symm.trans hg
    exact Modality.afterRunTR_box_of_revert (.inl rfl)

/-! ## Total specifications, as far as clauses reach -/
/-- The clause for `Fits` without the sum. -/
def longer : Fml PrefixSums Ps := cdlIn![uint[] memory xs, uint[] memory out]{ out.length > xs.length }
def portRequires : Fml PrefixSums Ps :=
  cdlIn![uint[] memory xs, uint[] memory out]{ out.length == xs.length + 1 }
/-- The length half of the success condition is a clause: where it fails, the body reverts. -/
theorem longer_revertSpec : RevertSpec (CallRet.none (Γ := Γ)) callee longer := by
  intro σ hn
  refine ⟨.revert, callee_revert σ (a := σ.env) fun ⟨out, xs, he, hl, _⟩ => hn ?_, .inl rfl⟩
  show ((Tm.app2 .mlen (.app0 .memory) (.pvI .here)).denote σ).bind (fun m : Word =>
    ((Tm.app2 .mlen (.app0 .memory) (.pvI (.there .here))).denote σ).bind
      fun n : Word => some (decide (m.1 > n.1))) = some true
  rw [denote_some (eval_len (r := out) (by rw [he]; rfl)), denote_some (eval_len (r := xs) (by rw [he]; rfl))]
  exact congrArg some (decide_eq_true (Int.ofNat_lt.2 hl))

/-! ## Controls -/
/-- An `out` of the same length as `xs`: the call reverts. -/
theorem same_length_reverts {out xs : HRef σ.H Words} (ha : args.evalT σ = .ok (some out, some xs, ()))
    (h : σ.heap.len out .dyn = σ.heap.len xs .dyn) :
    Stmt.run σ (.call f args .none callee) = .error .revert :=
  call_revert σ f ha fun ⟨_, _, he, hl, _⟩ => by cases he; omega
/-- A state whose memory is the arrays `x` and `o`. -/
def two (x o : List Word) (hx : x.length < 2 ^ 256) (ho : o.length < 2 ^ 256) : State PrefixSums [] :=
  { State.init PrefixSums with H := [Words, Words], heap := (⟨x, hx⟩, ⟨o, ho⟩, ()) }
def xsRef : HRef [Words, Words] Words := ⟨0, rfl⟩
def outRef : HRef [Words, Words] Words := ⟨1, rfl⟩
theorem fits_two (x o hx ho) : Fits (two x o hx ho) (some outRef, some xsRef, ()) ↔
    x.length < o.length ∧ (x.map (·.1.toNat)).sum < 2 ^ 256 := by
  have h0 : words (two x o hx ho).heap xsRef = x := MObj.elems_dyn _
  have h1 : (two x o hx ho).heap.len xsRef .dyn = x.length := congrArg List.length h0
  have h2 : (two x o hx ho).heap.len outRef .dyn = o.length := congrArg List.length (MObj.elems_dyn _)
  have h3 : psum (two x o hx ho) xsRef x.length = (x.map (·.1.toNat)).sum := by rw [psum, h0, List.take_length]
  rw [← h3, ← h2, ← h1]
  exact ⟨fun ⟨_, _, he, h⟩ => by cases he; exact h, fun h => ⟨_, _, rfl, h⟩⟩
/-- `xs = [5]`, `out = [0]`: the body reverts. -/
example : Prog.run ((two [uintD 5] [uintD 0] (by decide) (by decide)).withEnv
    (Δ := Ps) (some outRef, some xsRef, ())) callee = .error .revert :=
  callee_revert (two ..) (by rw [fits_two]; decide)
/-- `xs = [1, 2]`, `out = [9, 9, 9, 7]`: it returns, though `out` has a slot more than the port asks. -/
example : ∃ o, Prog.run ((two [uintD 1, uintD 2] [uintD 9, uintD 9, uintD 9, uintD 7] (by decide)
    (by decide)).withEnv (Δ := Ps) (some outRef, some xsRef, ())) callee = .ok o :=
  have ⟨_, _, _, _, _, _, _, h⟩ := callee_ok (two ..) ((fits_two ..).2 (by decide +kernel)); ⟨_, h⟩

/-- **The port's `requires` is no total specification**, whatever is ensured:
`xs = [2^256 - 1, 1]` with an `out` of length 3 meets it and reverts on the sum. -/
theorem portRequires_not_total (ens frame) :
    ¬ TotalSpec (CallRet.none (Γ := Γ)) callee portRequires ens frame := by
  let σ := two [uintD (2 ^ 256 - 1), uintD 1] [uintD 0, uintD 0, uintD 0] (by decide) (by decide)
  refine TotalSpec.not_of_reverts (σ.withEnv (some outRef, some xsRef, ())) ?_
    ⟨.revert, callee_revert σ (by rw [fits_two]; decide +kernel), .inl rfl⟩
  refine (denote_some (eval_len (r := outRef) rfl)).trans
    (denote_some (eval_add (h := rfl) (eval_len (r := xsRef) rfl) rfl ?_)).symm
  have h1 : σ.heap.len xsRef .dyn = 2 := congrArg List.length (MObj.elems_dyn _)
  have h2 : σ.heap.len outRef .dyn = 3 := congrArg List.length (MObj.elems_dyn _)
  show ((σ.heap.len outRef .dyn : Nat) : Int) = (σ.heap.len xsRef .dyn : Nat) + 1
  rw [h1, h2]; rfl

-- The results rest on the standard axioms only.
open Lean Elab Command in run_elab do
  for decl in [``write_keeps_xs, ``loop_long, ``loop_short, ``Filled.ensures, ``call_ok, ``call_revert,
      ``call_returns_iff, ``not_fits_alias, ``correctnessTarget_valid, ``longer_revertSpec,
      ``same_length_reverts, ``portRequires_not_total] do
    let deps ← collectAxioms decl
    unless deps.all ([``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "unexpected logical dependencies of {decl}: {deps}"
end Solidity.Examples.TotalSpecs.PrefixSums
