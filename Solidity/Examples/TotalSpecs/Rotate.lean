import Solidity.Calculus.QuotientCut
import Solidity.Examples.Benchmark.MemoryAlgorithms.Rotate
import Solidity.Examples.TotalSpecs.Support
import Solidity.Storage.HashedLayout
import Solidity.Taclets.Loops.LoopRun
import Solidity.Theory.Typed.Mem

/-!
# Rotation into a caller's array: the aliasing counterexample and the total result

The clause of `Examples/Benchmark/MemoryAlgorithms/Rotate.lean`, over the port's own function:

* `aliased_run`, `clause_fails`: one array `1, 2, 3` passed twice with `k = 2` ends as `2, 1, 1`,
  and the clause, whose call runs as that one (`target_call`), fails there; so `target_not_valid`,
  `target_not_proved`, and `no_contract` for contracts of the body with such an `ensures`.
* `rotate_returns`: for different references and equal lengths `n` with `n + k % n ≤ 2^256` the
  call returns, element `j` at `(j + k % n) % n` for every `j < n`; all but `r` is kept.
* `rotate_empty`: an empty `xs` returns at once in the state it was called in.
* `i + k % n` cannot overflow for `n ≤ 2^255` (`fits_of_length_le`); it does at the admitted length
  `2^255 + 1` with `k = 2^255` (`overflow_reached`), and the call then reverts (`rotate_overflows`).
* `rotate_aliased_multiple`: one array passed twice with `k` a multiple of `n` is kept.

The references' disequality is a hypothesis on the state; no specification syntax states it.
**Exhaustion**, which the diamond accepts, is not accepted by the run theorems: each is an equation
with `.ok` or `.error .revert`, so under its hypotheses the call neither exhausts nor diverges.
-/

namespace Solidity.Examples.TotalSpecs.Rotate

open scoped Scoped
open Solidity.Examples.Benchmark.MemoryAlgorithms.Rotate
local instance : InContract := ⟨Rotate⟩

def rotateCall : Fml Rotate [] :=
  dl!{ [ uint[] memory xs; uint[] memory r; rotate(xs, 1, r); ] true }

abbrev Arr : RefTy := .array (.prim .uint)
abbrev Word := PrimTy.uint.Denote
/-- The parameters `r`, `k`, `xs`, the last on top. -/
abbrev Params : Ctx := [.mem Arr, .val .uint, .mem Arr]
/-- The port's body, as the call above elaborates it. -/
abbrev body := call_part% 2 rotateCall

/-- The elements of the array `r`. -/
def elems {H : HTy} (hp : Heap H) (r : HRef H Arr) : List Word := MObj.elems .dyn (hp.get r)

/-- `r[p] = v`, in bounds. -/
def put {H : HTy} (hp : Heap H) (r : HRef H Arr) (p : Nat) (v : Word) : Heap H :=
  hp.set r (MObj.setElem .dyn (hp.get r) p v)

/-- The heap after `i` turns `r[(i + k % n) % n] = xs[i]`, `xs` read as the earlier
turns left it. -/
def turns {H : HTy} (hp : Heap H) (xs r : HRef H Arr) (n k : Nat) : Nat → Heap H
  | 0 => hp
  | i + 1 => put (turns hp xs r n k i) r ((i + k % n) % n)
      ((elems (turns hp xs r n k i) xs).getD i (PrimTy.dflt .uint))

/-- The loop's locals: `i`, `n`, then the parameters. -/
abbrev Locals : Ctx := .val .uint :: .val .uint :: Params

/-- `i < n`. -/
def cond : Val Rotate Locals .bool :=
  .binop (p := .uint) .lt rfl rfl (.simple (.local .here)) (.simple (.local (.there .here)))

/-- `r[(i + k % n) % n] = xs[i]; i++;`. -/
def turn : Prog Rotate Locals Locals :=
  .cons (.assignMem
      (.index .dyn (.var (.there (.there .here)) rfl)
        (.binop (p := .uint) .mod rfl rfl
          (.binop (p := .uint) .add rfl rfl (.simple (.local .here))
            (.binop (p := .uint) .mod rfl rfl (.simple (.local (.there (.there (.there .here)))))
              (.simple (.local (.there .here)))))
          (.simple (.local (.there .here)))))
      (.val (.readMem (.index .dyn (.var (.there (.there (.there (.there .here)))) rfl)
        (.simple (.local .here))))))
    (.cons (.incDec .postInc rfl (.local .here)) .nil)

/-- The port's body: `uint n = xs.length; uint i = 0; while (i < n) { … }`. -/
theorem body_eq : ∃ ann n0 z x y, body =
    .cons (.declLocal .uint x (some (.mlen (.var (.there (.there .here)) rfl) n0)))
      (.cons (.declLocal .uint y (some (.simple (.lit 0 z)))) (.cons (.loop ann cond turn) .nil)) :=
  ⟨_, _, _, _, _, rfl⟩

section
variable (S : Storage Rotate) {H : HTy} (hp : Heap H) (net : Ledger) (sb : Word) (tx : TTx)
  (xs r : HRef H Arr)

/-- The state at the head of the loop. -/
abbrev head (k n i : Word) : State Rotate Locals :=
  { storage := S, H := H, heap := hp, env := (i, n, some r, k, some xs, ()), net := net,
    selfBalance := sb, tx := tx }

theorem uint_ofNat (m : Nat) (h : m < 2 ^ 256) :
    PrimTy.uint.ofInt? (m : Int) = some (uintOfNat m) :=
  Decide.uint_ofInt?_of_val (uintOfNat_val h)

theorem mod_eval {x n : Nat} (hx : x < 2 ^ 256) (hn : n < 2 ^ 256) (h0 : 0 < n) (h) :
    BinOp.mod.evalT (p := .uint) h (uintOfNat x) (uintOfNat n) = some (uintOfNat (x % n)) := by
  have h2 : x % n < 2 ^ 256 := Nat.lt_of_le_of_lt (Nat.mod_le x n) hx
  have h1 : BinOp.arithInt .mod (uintOfNat x).1 (uintOfNat n).1 = some (Int.tmod x n) := by
    rw [uintOfNat_val hx, uintOfNat_val hn]; exact if_neg (by omega)
  show (BinOp.arithInt .mod (uintOfNat x).1 (uintOfNat n).1).bind PrimTy.uint.ofInt? = _
  rw [h1, Option.bind_some, Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg x), ← Int.natCast_emod,
    uint_ofNat _ h2]

theorem add_eval {x y : Nat} (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) (h) :
    BinOp.add.evalT (p := .uint) h (uintOfNat x) (uintOfNat y) =
      if x + y < 2 ^ 256 then some (uintOfNat (x + y)) else none := by
  show (BinOp.arithInt .add (uintOfNat x).1 (uintOfNat y).1).bind PrimTy.uint.ofInt? = _
  rw [uintOfNat_val hx, uintOfNat_val hy, show BinOp.arithInt .add (x : Int) y =
    some ((x + y : Nat) : Int) from congrArg some (Int.natCast_add x y).symm, Option.bind_some]
  split
  · rename_i hs; exact uint_ofNat _ hs
  · rename_i hs
    have hr : ¬ PrimTy.uint.inRange ((x + y : Nat) : Int) = true := by
      simp only [PrimTy.inRange, decide_eq_true_eq]; omega
    rw [PrimTy.ofInt?, dif_neg hr]

/-- **One turn**, whatever `xs` and `r` are: it writes `xs[i]` at `(i + k % n) % n` and steps `i`,
or reverts where the checked `i + k % n` overflows. -/
theorem turn_run {k n i : Nat} (hk : k < 2 ^ 256) (hn : n < 2 ^ 256) (hi : i < n)
    (hx : i < (elems hp xs).length) (hr : (elems hp r).length = n) :
    Prog.run (head S hp net sb tx xs r (uintOfNat k) (uintOfNat n) (uintOfNat i)) turn =
      if i + k % n < 2 ^ 256 then
        .ok ⟨head S (put hp r ((i + k % n) % n) ((elems hp xs).getD i (PrimTy.dflt .uint)))
          net sb tx xs r (uintOfNat k) (uintOfNat n) (uintOfNat (i + 1)), List.prefix_refl _⟩
      else .error .revert := by
  have h1 := Nat.mod_lt k (by omega : 0 < n)
  have h2 := Nat.mod_lt (i + k % n) (by omega : 0 < n)
  have h3 : PrimTy.uint.ofInt? ((i : Int) + 1) = some (uintOfNat (i + 1)) :=
    uint_ofNat (i + 1) (by omega)
  have hx' : (MObj.elems .dyn (hp.get xs))[i]? =
      some ((elems hp xs).getD i (PrimTy.dflt .uint)) := by
    show (elems hp xs)[i]? = _
    simp [List.getD, List.getElem?_eq_getElem hx]
  simp only [turn, Taclets.LoopRun.runR_cons, Prog.run, TRun.seq]
  simp only [Stmt.runR, TRun.assignMem, MSrc.mvalT, Val.evalT, MLoc.addrT, MPath.mvalT, TEnv.get,
    Simple.evalT, bind, Except.bind, pure, Except.pure, Heap.readAddr, Heap.index, TRes.ofOpt,
    uintOfNat_val, Int.toNat_natCast, hx', Nat.lt_trans hi hn]
  simp only [show ∀ x, BinOp.add.shortT (p := .uint) x = none from fun _ => rfl,
    show ∀ x, BinOp.mod.shortT (p := .uint) x = none from fun _ => rfl,
    mod_eval hk hn (by omega : 0 < n), add_eval (Nat.lt_trans hi hn) (Nat.lt_trans h1 hn)]
  by_cases hs : i + k % n < 2 ^ 256
  · rw [if_pos hs, if_pos hs]
    simp only [mod_eval hs hn (by omega : 0 < n), Heap.writeAddr, Heap.setIndex,
      uintOfNat_val (Nat.lt_trans h2 hn), Int.toNat_natCast]
    rw [if_pos (by rw [show (MObj.elems .dyn (hp.get r)).length = n from hr]; exact h2)]
    simp only [TRun.incDec, OpLoc.bumpT, bumpT, IncDec.isIncrement, if_true, TEnv.get, PrimTy.key,
      State.withHeap, uintOfNat_val (Nat.lt_trans hi hn), h3, TRes.ofOpt, bind, Except.bind, pure,
      Except.pure]
    rfl
  · rw [if_neg hs, if_neg hs]

theorem elems_put_self (p : Nat) (v : Word) : elems (put hp r p v) r = (elems hp r).set p v := by
  rw [elems, put, Heap.get_set_same, MObj.elems_setElem]; rfl

/-- The turns keep every object but `r`. -/
theorem turns_get_ne (k n i : Nat) {R : RefTy} (s : HRef H R) (hs : s.id ≠ r.id) :
    (turns hp xs r n k i).get s = hp.get s := by
  induction i with
  | zero => rfl
  | succ i ih => exact (Heap.get_set_ne _ r s (Ne.symm hs) _).trans ih

/-- The turns keep every length. -/
theorem turns_length (k n i : Nat) (s : HRef H Arr) :
    (elems (turns hp xs r n k i) s).length = (elems hp s).length := by
  by_cases hs : s.id = r.id
  · obtain rfl : s = r := eq_of_heq (HRef.heq_of_id s r hs).2
    induction i with
    | zero => rfl
    | succ i ih => simp only [turns, elems_put_self, List.length_set, ih]
  · unfold elems; rw [turns_get_ne hp xs r k n i s hs]

/-- The frame the body is entered with. -/
abbrev start (k : Word) : State Rotate Params :=
  { storage := S, H := H, heap := hp, env := (some r, k, some xs, ()), net := net,
    selfBalance := sb, tx := tx }

theorem cond_nat (n i : Nat) (hn : n < 2 ^ 256) (hi : i ≤ n) (k : Word) :
    cond.evalT (head S hp net sb tx xs r k (uintOfNat n) (uintOfNat i)) = .ok (decide (i < n)) := by
  show Except.ok (decide ((uintOfNat i).1 < (uintOfNat n).1)) = _
  rw [uintOfNat_val hn, uintOfNat_val (Nat.lt_of_le_of_lt hi hn)]
  exact congrArg _ (decide_eq_decide.2 Int.ofNat_lt)

/-- The loop returns with `turns` after `n` turns, or reverts, by whether the last turn's
sum fits. -/
theorem loop_run (k n : Nat) (hk : k < 2 ^ 256) (hx : (elems hp xs).length = n)
    (hr : 0 < n → (elems hp r).length = n) (ann : LoopAnn Rotate Locals) :
    Stmt.run (head S hp net sb tx xs r (uintOfNat k) (uintOfNat n) (uintOfNat 0))
        (.loop ann cond turn) =
      if n + k % n ≤ 2 ^ 256 then
        .ok ⟨head S (turns hp xs r n k n) net sb tx xs r (uintOfNat k) (uintOfNat n) (uintOfNat n),
          List.prefix_refl _⟩
      else .error .revert := by
  have hn : n < 2 ^ 256 := hx ▸ hp.len_dyn_lt xs
  rw [Stmt.run_loop]
  let f (m : Nat) : Out Rotate H Locals :=
    ⟨head S (turns hp xs r n k m) net sb tx xs r (uintOfNat k) (uintOfNat n) (uintOfNat m),
      List.prefix_refl _⟩
  have go (m : Nat) (hm : m < n) := turn_run S (turns hp xs r n k m) net sb tx xs r hk hn hm
    (by rw [turns_length, hx]; exact hm) (by rw [turns_length]; exact hr (by omega))
  have next (m : Nat) (hm : m < n) (hs : m + k % n < 2 ^ 256) : TLoop.step
      (fun o : Out Rotate H Locals => (Prog.run o.st turn).map
        fun o' => ⟨o'.st.drop turn.ext, o.ext.trans o'.ext⟩)
      (fun o => cond.evalT o.st) (f m) = .inl (f (m + 1)) := Taclets.LoopRun.step_of
    ((cond_nat S _ net sb tx xs r n m hn (Nat.le_of_lt hm) _).trans (by rw [decide_eq_true hm]))
    (congrArg (Except.map _) ((go m hm).trans (if_pos hs)))
  split
  · refine TLoop.run_of_steps f n (fun m hm => next m hm (by omega)) ?_
    simp only [TLoop.step, f, cond_nat S _ net sb tx xs r n n hn (Nat.le_refl n),
      Nat.lt_irrefl, decide_false]
  · have hlt : k % n < 2 ^ 256 := Nat.lt_of_le_of_lt (Nat.mod_le k n) hk
    have hm : 2 ^ 256 - k % n < n := by omega
    refine TLoop.run_of_steps f (2 ^ 256 - k % n) (fun m hm => next m (by omega) (by omega)) ?_
    simp only [TLoop.step, f, cond_nat S _ net sb tx xs r n _ hn (Nat.le_of_lt hm), hm, decide_true]
    rw [go _ hm, if_neg (by omega)]
    rfl

/-- **The body's run**, `xs` and `r` equal or not. -/
theorem body_run (n : Nat) (k : Word) (hx : (elems hp xs).length = n)
    (hr : 0 < n → (elems hp r).length = n) :
    Prog.run (start S hp net sb tx xs r k) body =
      if n + k.1.toNat % n ≤ 2 ^ 256 then
        .ok ⟨head S (turns hp xs r n k.1.toNat n) net sb tx xs r k (uintOfNat n) (uintOfNat n),
          List.prefix_refl _⟩
      else .error .revert := by
  have hk := uint_bounds k
  have hn : n < 2 ^ 256 := hx ▸ hp.len_dyn_lt xs
  have hl : hp.lenU xs = uintOfNat n := by subst hx; exact (uintOfNat_eq_lenU _).symm
  obtain ⟨ann, n0, z, x, y, hb⟩ := body_eq
  have h := loop_run S hp net sb tx xs r k.1.toNat n (by omega) hx hr ann
  rw [uintOfNat_toNat, ← hl] at h
  rw [hb, ← hl]
  show ((Prog.run (head S hp net sb tx xs r k (hp.lenU xs) (uintOfNat 0))
    (.cons (.loop ann cond turn) .nil)).map _).map _ = _
  split at h
  · rename_i hfit; rw [if_pos hfit, Prog.run_cons_ok h]; rfl
  · rename_i hfit; rw [if_neg hfit, Taclets.LoopRun.run_cons_error h]; rfl
end

/-! ## The call -/

abbrev params {H : HTy} (xs : HRef H Arr) (k : Word) (r : HRef H Arr) : TEnv Rotate H Params :=
  (some r, k, some xs, ())

section
variable {Γ : Ctx} (σ : State Rotate Γ) {xs r : HRef σ.H Arr} {k : Word} (f : Name)
  {args : Args Rotate Γ Params}

/-- **The call's run**, its arguments read as `xs`, `k`, `r`: only the heap changes. -/
theorem call_run (ha : args.evalT σ = .ok (params xs k r)) {n : Nat}
    (hx : (elems σ.heap xs).length = n) (hr : 0 < n → (elems σ.heap r).length = n) :
    Stmt.run σ (.call f args .none body) =
      if n + k.1.toNat % n ≤ 2 ^ 256 then
        .ok ⟨σ.withHeap (turns σ.heap xs r n k.1.toNat n), List.prefix_refl _⟩
      else .error .revert := by
  have h := body_run σ.storage σ.heap σ.net σ.selfBalance σ.tx xs r n k hx hr
  show TRun.call args .none body.ext (Prog.runR body) σ = _
  rw [TRun.call_eq, ha]
  show TRun.callFrom .none body.ext (Prog.runR body) σ
    ⟨start σ.storage σ.heap σ.net σ.selfBalance σ.tx xs r k, List.prefix_refl _⟩ = _
  rw [TRun.callFrom_eq]
  refine (congrArg (Except.map _) h).trans ?_
  split
  · show Except.ok (⟨{ σ with
      heap := turns σ.heap xs r n k.1.toNat n, env := TEnv.wk _ Γ σ.env }, _⟩ : Out ..) = _
    rw [TEnv.wk_self]; rfl
  · rfl

/-- `j ↦ (j + k % n) % n` is injective below `n`. -/
theorem place_injective {n i j : Nat} (k : Nat) (hi : i < n) (hj : j < n)
    (h : (i + k % n) % n = (j + k % n) % n) : i = j :=
  Storage.Loc.off_eq_of_mod_eq (Nat.mod_lt k (by omega)) hi hj
    (by rwa [Nat.add_comm, Nat.add_comm _ j])

theorem turns_place {H : HTy} (hp : Heap H) {xs r : HRef H Arr} {n : Nat} (k : Nat)
    (hne : r.id ≠ xs.id) (hx : (elems hp xs).length = n) (hr : (elems hp r).length = n) {j : Nat} :
    {i : Nat} → i ≤ n → j < i →
    (elems (turns hp xs r n k i) r)[(j + k % n) % n]? = (elems hp xs)[j]?
  | i + 1, hi, hj => by
    have hp' : (i + k % n) % n < n := Nat.mod_lt _ (by omega)
    have hkeep : elems (turns hp xs r n k i) xs = elems hp xs :=
      congrArg (MObj.elems .dyn) (turns_get_ne hp xs r k n i xs (Ne.symm hne))
    rw [turns, elems_put_self, List.getElem?_set, hkeep]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, if_pos (by rw [turns_length, hr]; exact hp')]
      simp [List.getD, List.getElem?_eq_getElem (hx ▸ hi : i < (elems hp xs).length)]
    · rw [if_neg fun h => hij (place_injective k hi (by omega) h)]
      exact turns_place hp k hne hx hr (by omega) (by omega)

/-- **The corrected total result**: for different references and equal lengths `n`, the sum of the
last turn in range, the call returns; element `j` of `xs` is at `(j + k % n) % n` of `r`.
Frame: the state is `σ` with a heap that differs at `r` alone; `xs` is kept. -/
theorem rotate_returns (ha : args.evalT σ = .ok (params xs k r)) (hne : r.id ≠ xs.id) {n : Nat}
    (hx : (elems σ.heap xs).length = n) (hr : (elems σ.heap r).length = n)
    (hfit : n + k.1.toNat % n ≤ 2 ^ 256) :
    ∃ hp : Heap σ.H,
      Stmt.run σ (.call f args .none body) = .ok ⟨σ.withHeap hp, List.prefix_refl _⟩ ∧
      (elems hp r).length = n ∧
      (∀ j, j < n → (elems hp r)[(j + k.1.toNat % n) % n]? = (elems σ.heap xs)[j]?) ∧
      hp.get xs = σ.heap.get xs ∧
      ∀ {R : RefTy} (s : HRef σ.H R), s.id ≠ r.id → hp.get s = σ.heap.get s :=
  ⟨turns σ.heap xs r n k.1.toNat n, by rw [call_run σ f ha hx fun _ => hr, if_pos hfit],
    by rw [turns_length, hr], fun j hj => turns_place σ.heap _ hne hx hr (Nat.le_refl n) hj,
    turns_get_ne σ.heap xs r _ n n xs (Ne.symm hne),
    fun s hs => turns_get_ne σ.heap xs r _ n n s hs⟩

/-- **An empty `xs`** returns at once, whatever `k` and the array `r` are: `% n` is never reached. -/
theorem rotate_empty (ha : args.evalT σ = .ok (params xs k r)) (hx : elems σ.heap xs = []) :
    Stmt.run σ (.call f args .none body) = .ok ⟨σ, List.prefix_refl _⟩ := by
  have hk := uint_bounds k
  rw [call_run σ f ha (n := 0) (by rw [hx]; rfl) (fun h => absurd h (Nat.lt_irrefl 0)),
    if_pos (by rw [Nat.mod_zero]; omega)]
  rfl

/-- Where `i + k % n` overflows at the last `i`, the call reverts, `xs` and `r` equal or not. -/
theorem rotate_overflows (ha : args.evalT σ = .ok (params xs k r)) {n : Nat}
    (hx : (elems σ.heap xs).length = n) (hr : (elems σ.heap r).length = n)
    (h : 2 ^ 256 < n + k.1.toNat % n) :
    Stmt.run σ (.call f args .none body) = .error .revert := by
  rw [call_run σ f ha hx fun _ => hr, if_neg (by omega)]

/-- Up to length `2^255` no sum overflows. -/
theorem fits_of_length_le (k : Word) {n : Nat} (hn : n ≤ 2 ^ 255) :
    n + k.1.toNat % n ≤ 2 ^ 256 := by
  have hk := uint_bounds k
  rcases Nat.eq_zero_or_pos n with rfl | h
  · rw [Nat.mod_zero]; omega
  · have := Nat.mod_lt k.1.toNat h; omega

theorem objs_set_get {H : HTy} {R : RefTy} : (Rs : List RefTy) → (os : Objs H Rs) → (i : Nat) →
    (h : Rs[i]? = some R) → Objs.set Rs os i h (Objs.get Rs os i h) = os
  | [], _, _, _ => rfl
  | R' :: _, _, 0, h => by
    obtain rfl : R' = R := Option.some.inj (by simpa only [List.getElem?_cons_zero] using h)
    rfl
  | _ :: Rs, os, i + 1, h => congrArg (Prod.mk os.1) (objs_set_get Rs os.2 i _)

/-- Writing back the element an array holds changes nothing. -/
theorem put_self {H : HTy} (hp : Heap H) (r : HRef H Arr) {i : Nat} (hi : i < (elems hp r).length) :
    put hp r i ((elems hp r).getD i (PrimTy.dflt .uint)) = hp := by
  have h : MObj.setElem .dyn (hp.get r) i ((elems hp r).getD i (PrimTy.dflt .uint)) = hp.get r := by
    rw [MObj.setElem_dyn]
    refine Subtype.ext ?_
    simp only [elems, MObj.elems_dyn] at hi ⊢
    simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact List.set_getElem_self hi
  rw [put, h]
  exact objs_set_get _ hp _ _

/-- **One array passed twice, `k` a multiple of its length**: the call returns in the state it was
called in. -/
theorem rotate_aliased_multiple (ha : args.evalT σ = .ok (params r k r)) {n : Nat}
    (hr : (elems σ.heap r).length = n) (hk : n ∣ k.1.toNat) :
    Stmt.run σ (.call f args .none body) = .ok ⟨σ, List.prefix_refl _⟩ := by
  have h0 : k.1.toNat % n = 0 := Nat.mod_eq_zero_of_dvd hk
  have hn : n < 2 ^ 256 := hr ▸ σ.heap.len_dyn_lt r
  have hkeep : ∀ i, i ≤ n → turns σ.heap r r n k.1.toNat i = σ.heap := fun i => by
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih =>
      intro hi
      rw [turns, ih (by omega), h0, Nat.add_zero, Nat.mod_eq_of_lt hi]
      exact put_self σ.heap r (hr ▸ hi)
  rw [call_run σ f ha hr fun _ => hr, if_pos (by omega), hkeep n (Nat.le_refl n)]
  rfl
end

/-- `rotate(xs, k, r)` in the port's own frame. -/
def ownArgs : Args Rotate Params Params :=
  .snocMemory (.snoc (.snocMemory .nil Arr (.user "xs") (.var (.there (.there .here)) rfl))
    .uint (.user "k") (.simple (.local (.there .here)))) Arr (.user "r") (.var .here rfl)

/-- Two arrays of `n` zeros. -/
def wide (n : Nat) (hn : n < 2 ^ 256) (k : Word) : State Rotate Params :=
  let zeros : MObj [Arr, Arr] Arr :=
    ⟨List.replicate n (PrimTy.dflt .uint), by rw [List.length_replicate]; exact hn⟩
  { storage := (State.init Rotate).storage, H := [Arr, Arr], heap := (zeros, zeros, ()),
    env := params ⟨0, rfl⟩ k ⟨1, rfl⟩, net := [], selfBalance := uintOfNat 0, tx := {} }

theorem wide_length (n : Nat) (hn : n < 2 ^ 256) (k : Word) (r : HRef (wide n hn k).H Arr)
    (hr : (wide n hn k).heap.get r = (wide n hn k).heap.1) :
    (elems (wide n hn k).heap r).length = n := by
  rw [elems, hr, MObj.elems_dyn]; exact List.length_replicate ..

/-- **The overflow is reached** at a length the model admits, `2^255 + 1`, with different
references and equal lengths: the range hypothesis of `rotate_returns` cannot be dropped. -/
theorem overflow_reached : ∃ (σ : State Rotate Params) (xs r : HRef σ.H Arr) (k : Word),
    σ.env = params xs k r ∧ r.id ≠ xs.id ∧ (elems σ.heap xs).length = 2 ^ 255 + 1 ∧
      (elems σ.heap r).length = 2 ^ 255 + 1 ∧
      Stmt.run σ (.call "rotate" ownArgs .none body) = .error .revert := by
  have hn : 2 ^ 255 + 1 < 2 ^ 256 := by omega
  generalize hw : 2 ^ 255 + 1 = n at hn
  refine ⟨wide n hn (uintOfNat (2 ^ 255)), ⟨0, rfl⟩, ⟨1, rfl⟩, _, rfl, nofun,
    wide_length n hn _ _ rfl, wide_length n hn _ _ rfl,
    rotate_overflows _ (xs := ⟨0, rfl⟩) (r := ⟨1, rfl⟩) "rotate" rfl
      (wide_length n hn _ _ rfl) (wide_length n hn _ _ rfl) ?_⟩
  show 2 ^ 256 < n + (uintOfNat (2 ^ 255)).1.toNat % n
  rw [uintOfNat_val (by omega), Int.toNat_natCast, Nat.mod_eq_of_lt (by omega)]
  omega

/-- The port's target calls a `B` that runs as `body` does (their fresh names differ), its arguments
the parameters copied to locals. -/
theorem target_call : ∃ pre post x y z u v w hx hr p q s, ∃ B : Prog Rotate Params Locals,
    correctnessTarget = .bind .box x (.mem Arr) (.bind .box y (.val .uint) (.bind .box z (.mem Arr)
      (.imp pre (.modal .box
        (.cons (.declMem Arr u (some (.alias (.var (.there (.there .here)) rfl))) hx rfl)
        (.cons (.declLocal .uint v (some (.simple (.local (.there (.there .here))))))
        (.cons (.declMem Arr w (some (.alias (.var (.there (.there .here)) rfl))) hr rfl)
        (.cons (.call "rotate" (.snocMemory (.snoc (.snocMemory .nil Arr p
          (.var (.there (.there .here)) rfl)) .uint q (.simple (.local (.there .here)))) Arr s
          (.var .here rfl)) (.rets .nil) B) .nil)))) .nil post)))) ∧
    ∀ {Γ : Ctx} (σ : State Rotate Γ) f args,
      Stmt.run σ (.call f args (.rets .nil) B) = Stmt.run σ (.call f args .none body) :=
  ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, fun _ _ _ => rfl⟩

/-- The port's docstring: one array `1, 2, 3` in memory. -/
def aliased : State Rotate [] :=
  { storage := (State.init Rotate).storage, H := [Arr],
    heap := (⟨[uintOfNat 1, uintOfNat 2, uintOfNat 3], by decide⟩, ()), env := (), net := [],
    selfBalance := uintOfNat 0, tx := {} }
def one : HRef aliased.H Arr := ⟨0, rfl⟩

/-- `xs = r = one`, `k = 2`. -/
def aliasedFrame : State Rotate Params :=
  { aliased with env := params one (uintOfNat 2) one }

/-- `rotate(xs, 2, xs)` returns, and leaves `2, 1, 1`. -/
theorem aliased_run : ∃ hp : Heap aliased.H,
    Stmt.run aliasedFrame (.call "rotate" ownArgs .none body) =
      .ok ⟨aliasedFrame.withHeap hp, List.prefix_refl _⟩ ∧
    elems hp one = [uintOfNat 2, uintOfNat 1, uintOfNat 1] :=
  ⟨_, (call_run aliasedFrame "rotate" (xs := one) (r := one) (k := uintOfNat 2) rfl (n := 3)
    (by decide +kernel) fun _ => by decide +kernel).trans (if_pos (by decide +kernel)),
    by decide +kernel⟩

/-- **The port's clause fails** at `aliased` with `xs = r` and `k = 2`: its premises hold, its call
returns, and its `ensures` is false. -/
theorem clause_fails : ¬ holds aliased correctnessTarget := by
  intro h
  refine Fml.not_holds_imp_of_eval3 (Tools.poolDom []) ?_ ?_ (h (some one) (uintOfNat 2) (some one))
  · exact Fml.holds_and_intro (fun _ _ => trivial)
      (Fml.eval3_tt (dom := Tools.poolDom []) (by decide +kernel))
  · decide +kernel

/-- **The port's target is not valid**. -/
theorem target_not_valid : ¬ (⊨ᶠ correctnessTarget) := fun h => clause_fails (h aliased)
/-- …so it has no derivation. -/
theorem target_not_proved : ¬ (⊢ correctnessTarget) := Proves.not_of_not_valid target_not_valid

/-- **No contract** of the body, hence no total specification (`TotalSpec.box`), has the port's
`requires` and an `ensures` that puts element `j` of `xs`, read at the end as the port reads it, at
`(j + k % n) % n` of `r`, whatever the frame. -/
theorem no_contract {ens frame : Fml Rotate (Olds ++ Params)}
    (hens : ∀ (σ : State Rotate Params) (xs r : HRef σ.H Arr) (k : Word) nt st,
      σ.env = params xs k r → holds (σ.withOlds [] nt st) ens →
      ∀ j, j < (elems σ.heap xs).length → (elems σ.heap r)[(j + k.1.toNat %
        (elems σ.heap xs).length) % (elems σ.heap xs).length]? = (elems σ.heap xs)[j]?) :
    ¬ FunContract (CallRet.none (Γ := [])) body
      cdlIn![uint[] memory xs, uint k, uint[] memory r]{ xs.length > 0 ∧ r.length = xs.length }
      (.and ens frame) .box := by
  intro ht
  have h := ht aliasedFrame (Fml.eval3_tt (dom := Tools.poolDom []) (by decide +kernel))
  have hr := (body_run aliasedFrame.storage aliasedFrame.heap [] (uintOfNat 0) {} one one 3
    (uintOfNat 2) (by decide +kernel) fun _ => by decide +kernel).trans (if_pos (by decide +kernel))
  have h' := (congrArg (fun x => Modality.box.afterRunTR _ (Except.map _ x)) hr).mp h
  exact absurd (hens _ one one (uintOfNat 2) _ _ rfl h'.1.1 0 (by decide +kernel))
    (by decide +kernel)

/-- info: 'Solidity.Examples.TotalSpecs.Rotate.aliased_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aliased_run
/-- info: 'Solidity.Examples.TotalSpecs.Rotate.target_not_proved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms target_not_proved
/-- info: 'Solidity.Examples.TotalSpecs.Rotate.no_contract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms no_contract
/-- info: 'Solidity.Examples.TotalSpecs.Rotate.rotate_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rotate_returns
/-- info: 'Solidity.Examples.TotalSpecs.Rotate.rotate_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rotate_empty
/-- info: 'Solidity.Examples.TotalSpecs.Rotate.fits_of_length_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fits_of_length_le
/-- info: 'Solidity.Examples.TotalSpecs.Rotate.overflow_reached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms overflow_reached
/-- info: 'Solidity.Examples.TotalSpecs.Rotate.rotate_aliased_multiple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rotate_aliased_multiple

end Solidity.Examples.TotalSpecs.Rotate
