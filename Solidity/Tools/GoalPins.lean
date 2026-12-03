import Solidity.Goals.GoalPinsSpec
/-! Executable traversal of the goal-pin reference graph. -/

namespace Solidity.Hashes

/-- Stack-safe execution of block partitioning; the reference definition stays unchanged. -/
private def blocksRev : Nat → List Nat → List (List Nat) → List (List Nat)
  | 0, _, acc => acc.reverse
  | k + 1, data, acc => if data.isEmpty then acc.reverse
      else blocksRev k (data.drop 64) (data.take 64 :: acc)

private def blocksTR (k : Nat) (data : List Nat) : List (List Nat) := blocksRev k data []

private theorem blocksRev_eq (k : Nat) (data : List Nat) (acc : List (List Nat)) :
    blocksRev k data acc = acc.reverse ++ blocks k data := by
  induction k generalizing data acc with
  | zero => simp [blocksRev, blocks]
  | succ k ih =>
    by_cases h : data.isEmpty <;>
      simp [blocksRev, blocks, h, ih, List.reverse_cons, List.append_assoc]

/-- The compiler replacement preserves every block, hence both hash algorithms byte for byte. -/
@[csimp] private theorem blocks_eq_blocksTR : blocks = blocksTR := by
  funext k data
  simpa [blocksTR] using (blocksRev_eq k data []).symm
@[macro_inline] private def add32Word (a b : Nat) : Nat :=
  (UInt32.ofNat a + UInt32.ofNat b).toNat
@[macro_inline] private def not32Word (a : Nat) : Nat := (~~~UInt32.ofNat a).toNat
@[noinline] private def rotr32Reference (a n : Nat) : Nat := rotr32 a n
@[macro_inline] private def rotr32Word (a n : Nat) : Nat :=
  if a < 2^32 ∧ n < 32 then
    if n = 0 then a else
      ((UInt32.ofNat a >>> UInt32.ofNat n) |||
        (UInt32.ofNat a <<< UInt32.ofNat (32-n))).toNat
  else rotr32Reference a n
private theorem add32_eq_word : add32 = add32Word := by
  funext a b
  simp [add32, add32Word, Nat.add_mod]
private theorem not32_eq_word : not32 = not32Word := by
  funext a
  simp [not32, not32Word, mask32, UInt32.size]
private theorem rotr32_eq_word : rotr32 = rotr32Word := by
  funext a n
  by_cases h : a < 2^32 ∧ n < 32
  · by_cases hn : n = 0
    · simp [rotr32Word, rotr32, h, hn]
    · have hn32 : n < 2^32 := Nat.lt_trans h.2 (by decide)
      have hsub : 32-n < 32 := by omega
      have hsub32 : 32-n < 2^32 := Nat.lt_trans hsub (by decide)
      have hr : a >>> n < 2^32 := Nat.lt_of_le_of_lt (Nat.shiftRight_le a n) h.1
      simp only [rotr32Word, if_pos h, if_neg hn, UInt32.toNat_or,
        UInt32.toNat_shiftRight, UInt32.toNat_shiftLeft, UInt32.toNat_ofNat',
        Nat.mod_eq_of_lt h.1, Nat.mod_eq_of_lt hn32, Nat.mod_eq_of_lt hsub32,
        Nat.mod_eq_of_lt h.2, Nat.mod_eq_of_lt hsub]
      simp only [rotr32, if_neg hn, mask32, Nat.and_two_pow_sub_one_eq_mod,
        Nat.or_mod_two_pow, Nat.mod_eq_of_lt hr]
  · simp [rotr32Word, rotr32Reference, h]
end Solidity.Hashes


namespace Solidity.Hashes
private theorem add32Word_apply (a b : Nat) : add32Word a b = add32 a b := congrFun (congrFun (Eq.symm add32_eq_word) a) b
private theorem not32Word_apply (a : Nat) : not32Word a = not32 a := congrFun (Eq.symm not32_eq_word) a
private theorem rotr32Word_apply (a b : Nat) : rotr32Word a b = rotr32 a b := congrFun (congrFun (Eq.symm rotr32_eq_word) a) b
end Solidity.Hashes
namespace Solidity.Hashes.ShaRounds
private theorem getD_toList (w : Array Nat) (i : Nat) :
    w.toList.getD i 0 = w.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, Array.getElem?_toList,
    Array.getD_eq_getD_getElem?]
private theorem getD_toArray (w : List Nat) (i : Nat) :
    w.toArray.getD i 0 = w.getD i 0 := by
  exact (getD_toList w.toArray i).symm
private def stepList (w : List Nat) (t : Nat) : List Nat :=
  let i := t + 16
    let x := w.getD (i - 15) 0
    let y := w.getD (i - 2) 0
    let s0 := rotr32Word x 7 ^^^ rotr32Word x 18 ^^^ (x >>> 3)
    let s1 := rotr32Word y 17 ^^^ rotr32Word y 19 ^^^ (y >>> 10)
    w ++ [add32Word (add32Word (w.getD (i - 16) 0) s0) (add32Word (w.getD (i - 7) 0) s1)]
@[macro_inline] private def stepArray (w : Array Nat) (t : Nat) : Array Nat :=
  let i := t + 16
    let x := w.getD (i - 15) 0
    let y := w.getD (i - 2) 0
    let s0 := rotr32Word x 7 ^^^ rotr32Word x 18 ^^^ (x >>> 3)
    let s1 := rotr32Word y 17 ^^^ rotr32Word y 19 ^^^ (y >>> 10)
    w.push (add32Word (add32Word (w.getD (i - 16) 0) s0) (add32Word (w.getD (i - 7) 0) s1))
private theorem stepArray_toList (w : Array Nat) (t : Nat) :
    (stepArray w t).toList = stepList w.toList t := by
  simp only [stepArray, stepList, Array.toList_push, getD_toList]
private def scheduleArray (blk : List Nat) : Array Nat :=
  let w0 : List Nat := (List.range 16).map fun i => ofBytes ((blk.drop (4 * i)).take 4)
  (List.range 48).foldl stepArray w0.toArray
private theorem scheduleArray_toList (blk : List Nat) :
    (scheduleArray blk).toList = shaSchedule blk := by
  unfold scheduleArray shaSchedule
  have hom :=
    (List.foldl_hom Array.toList (g₁ := stepArray) (g₂ := stepList) (l := List.range 48)
      (init := ((List.range 16).map fun i => ofBytes ((blk.drop (4 * i)).take 4)).toArray)
      (fun w t => (stepArray_toList w t).symm)).symm
  unfold stepList at hom
  simp only [add32Word_apply, rotr32Word_apply] at hom
  simpa only [List.toList_toArray] using hom
private def kArray : Array Nat := shaK.toArray
private structure Work where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat
  g : Nat
  hh : Nat
private def Work.ofList (h : List Nat) : Work :=
  ⟨h.getD 0 0, h.getD 1 0, h.getD 2 0, h.getD 3 0,
    h.getD 4 0, h.getD 5 0, h.getD 6 0, h.getD 7 0⟩
private def Work.toList (v : Work) : List Nat :=
  [v.a, v.b, v.c, v.d, v.e, v.f, v.g, v.hh]
@[simp] private theorem Work.of_to (v : Work) : Work.ofList v.toList = v := by
  cases v; rfl
@[macro_inline] private def roundWork (w : Array Nat) (v : Work) (t : Nat) : Work :=
  let s1 := rotr32Word v.e 6 ^^^ rotr32Word v.e 11 ^^^ rotr32Word v.e 25
  let ch := (v.e &&& v.f) ^^^ (not32Word v.e &&& v.g)
  let t1 := add32Word (add32Word (add32Word v.hh s1) (add32Word ch (kArray.getD t 0))) (w.getD t 0)
  let s0 := rotr32Word v.a 2 ^^^ rotr32Word v.a 13 ^^^ rotr32Word v.a 22
  let maj := (v.a &&& v.b) ^^^ (v.a &&& v.c) ^^^ (v.b &&& v.c)
  let t2 := add32Word s0 maj
  ⟨add32Word t1 t2, v.a, v.b, v.c, add32Word v.d t1, v.e, v.f, v.g⟩
private def roundList (w : Array Nat) (v : List Nat) (t : Nat) : List Nat :=
  (roundWork w (Work.ofList v) t).toList
private theorem fold_normalized (w : Array Nat) (h xs : List Nat) (ne : xs ≠ []) :
    xs.foldl (roundList w) (Work.ofList h).toList = xs.foldl (roundList w) h := by
  cases xs with
  | nil => contradiction
  | cons t ts => simp only [List.foldl_cons, roundList, Work.of_to]
private theorem fold_work (w : Array Nat) (h : List Nat) :
    ((List.range 64).foldl (roundWork w) (Work.ofList h)).toList =
      (List.range 64).foldl (roundList w) h := by
  have hom := (List.foldl_hom Work.toList (l := List.range 64) (init := Work.ofList h)
    (g₁ := roundWork w) (g₂ := roundList w)
    (fun v t => by simp only [roundList, Work.of_to])).symm
  exact hom.trans (fold_normalized w h (List.range 64) (by decide))
private def blockWork (h blk : List Nat) : List Nat :=
  let w := scheduleArray blk
  let v := ((List.range 64).foldl (roundWork w) (Work.ofList h)).toList
  (List.range 8).map fun i => add32Word (h.getD i 0) (v.getD i 0)
private theorem blockWork_eq (h blk : List Nat) : blockWork h blk = shaBlock h blk := by
  unfold blockWork shaBlock
  dsimp only
  rw [← scheduleArray_toList blk, fold_work]
  unfold roundList roundWork Work.ofList Work.toList <;>
    simp only [kArray, getD_toList, getD_toArray, add32Word_apply, not32Word_apply, rotr32Word_apply]
private theorem blockWork_eq_fun : blockWork = shaBlock := by
  funext h blk
  exact blockWork_eq h blk
@[csimp] private theorem shaBlock_eq_work : shaBlock = blockWork := (Eq.symm blockWork_eq_fun)
end Solidity.Hashes.ShaRounds


namespace Solidity.Hashes.ShaStream

structure State where
  h : List Nat
  pendingRev : List Nat
  count : Nat

def start (h : List Nat) : State := ⟨h, [], 0⟩

def push (s : State) (byte : Nat) : State :=
  if s.count = 63 then start (shaBlock s.h (byte :: s.pendingRev).reverse)
  else ⟨s.h, byte :: s.pendingRev, s.count + 1⟩

def tail (n : Nat) : List Nat :=
  [128] ++ List.replicate ((119 - n % 64) % 64) 0 ++ beBytes 8 (8 * n)

def finish (n : Nat) (s : State) : List Nat :=
  let done := (tail n).foldl push s
  (done.h.map (beBytes 4)).flatten

private theorem fold_short (s : State) (xs : List Nat)
    (bound : s.count + xs.length < 64) :
    xs.foldl push s = ⟨s.h, xs.reverse ++ s.pendingRev, s.count + xs.length⟩ := by
  induction xs generalizing s with
  | nil => cases s; simp
  | cons b xs ih =>
    have hn : s.count ≠ 63 := by
      simp only [List.length_cons] at bound
      omega
    have ht : (push s b).count + xs.length < 64 := by
      simp only [push, if_neg hn]
      simp only [List.length_cons] at bound
      omega
    rw [List.foldl_cons, ih (push s b) ht]
    simp [push, hn, List.reverse_cons, List.append_assoc,
      Nat.add_comm, Nat.add_left_comm]

private theorem fold_block (xs h : List Nat) (len : xs.length = 64) :
    xs.foldl push (start h) = start (shaBlock h xs) := by
  have hd : (xs.drop 63).length = 1 := by simp [List.length_drop, len]
  obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp hd
  have hp : (xs.take 63).length = 63 := List.length_take_of_le (by omega)
  have he : xs.take 63 ++ [b] = xs := by
    simpa [hb] using List.take_append_drop 63 xs
  have hr : (b :: (xs.take 63).reverse).reverse = xs := by simpa using he
  calc
    xs.foldl push (start h) =
        [b].foldl push ((xs.take 63).foldl push (start h)) := by
      rw [← List.foldl_append, he]
    _ = start (shaBlock h xs) := by
      rw [fold_short (start h) (xs.take 63) (by simp [start, hp])]
      simp [push, start, hp, hr]

private theorem fold_aligned (k : Nat) (data h : List Nat)
    (len : data.length = k * 64) :
    data.foldl push (start h) = start ((blocks k data).foldl shaBlock h) := by
  induction k generalizing data h with
  | zero =>
    have hd : data = [] := List.eq_nil_of_length_eq_zero (by omega)
    simp [hd, blocks, start]
  | succ k ih =>
    have hn : ¬ data.isEmpty := by
      simp only [List.isEmpty_iff_length_eq_zero]
      omega
    have ht : (data.take 64).length = 64 := List.length_take_of_le (by omega)
    have hd : (data.drop 64).length = k * 64 := by
      simp only [List.length_drop]
      omega
    calc
      data.foldl push (start h) =
          (data.drop 64).foldl push ((data.take 64).foldl push (start h)) := by
        rw [← List.foldl_append, List.take_append_drop]
      _ = (data.drop 64).foldl push (start (shaBlock h (data.take 64))) := by
        rw [fold_block (data.take 64) h ht]
      _ = start ((blocks k (data.drop 64)).foldl shaBlock
          (shaBlock h (data.take 64))) := ih _ _ hd
      _ = start ((blocks (k + 1) data).foldl shaBlock h) := by
        simp [blocks, hn]

private theorem padded_aligned (msg : List Nat) :
    (pad false msg).length = ((pad false msg).length / 64) * 64 := by
  have hm : (pad false msg).length % 64 = 0 := by
    simp [pad, beBytes] <;> omega
  simpa [hm] using (Nat.mod_add_div' (pad false msg).length 64).symm

/-- Exact unrestricted-Nat agreement; there is no byte-range premise. -/
theorem finish_fold (msg : List Nat) :
    finish msg.length (msg.foldl push (start shaH0)) = sha256 msg := by
  have hp : msg ++ tail msg.length = pad false msg := by
    simp [tail, pad, List.append_assoc]
  change (((tail msg.length).foldl push (msg.foldl push (start shaH0))).h.map
    (beBytes 4)).flatten = sha256 msg
  rw [← List.foldl_append, hp,
    fold_aligned ((pad false msg).length / 64) (pad false msg) shaH0 (padded_aligned msg)]
  rfl

end Solidity.Hashes.ShaStream

namespace Solidity.Hashes
/-- Incremental execution; the reference message and padding stay unchanged. -/
private def sha256Stream (msg : List Nat) : List Nat :=
  ShaStream.finish msg.length (msg.foldl ShaStream.push (ShaStream.start shaH0))
@[csimp] private theorem sha256_eq_stream : sha256 = sha256Stream := by
  funext msg
  exact (ShaStream.finish_fold msg).symm
end Solidity.Hashes
namespace Solidity.GoalPins
open Lean
open Solidity.Goals.GoalPinSpecV2
/-- Evaluate the finite reference graph with an explicit depth bound. -/
def derive (env : Environment) : Nat → Task → Except Error Tree
  | 0, _ => .error .resource
  | fuel + 1, task => do
      let (label, tasks) ← step env fuel task
      let children ← collect (tasks.map (derive env fuel))
      pure (.node label children)
theorem propResult_mono (env : Environment) (fuel : Nat) :
    ∀ larger ty result, fuel ≤ larger →
      propResult env fuel ty = .ok result → propResult env larger ty = .ok result := by
  induction fuel with
  | zero =>
    intro larger ty result hle h
    simp [propResult] at h
  | succ fuel ih =>
    intro larger ty result hle h
    cases larger with
    | zero => omega
    | succ larger =>
      have hleSmall : fuel ≤ larger := Nat.le_of_succ_le_succ hle
      cases hw : Kernel.whnf env {} ty with
      | error err => simp only [propResult, hw, reduceCtorEq] at h
      | ok value =>
        cases value <;> simp only [propResult, hw] at h ⊢
        all_goals try exact h
        case forallE name domain body info => exact ih larger body result hleSmall h
        case sort level => cases level <;> simpa using h
theorem step_mono (env : Environment) (fuel larger : Nat) (task : Task)
    (result : Label × List Task) (hle : fuel ≤ larger)
    (h : step env fuel task = .ok result) : step env larger task = .ok result := by
  cases hr : raw task.params task.locals.length (erase task.expression) with
  | error err => simp only [step, hr, bind, Except.bind] at h; cases h
  | ok rawValue =>
    cases hi : inferred env task with
    | error err => simp only [step, hr, hi, bind, Except.bind] at h; cases h
    | ok ty =>
      cases hp : propResult env fuel ty with
      | error err => simp only [step, hr, hi, hp, bind, Except.bind] at h; cases h
      | ok family =>
        have hpLarge : propResult env larger ty = .ok family :=
          propResult_mono env fuel larger ty family hle hp
        simp only [step, hr, hi, hp, bind, Except.bind] at h
        simp only [step, hr, hi, hpLarge, bind, Except.bind]
        exact h
theorem collect_mono (f g : Task → Except Error Tree)
    (hm : ∀ task tree, f task = .ok tree → g task = .ok tree) :
    ∀ (tasks : List Task) (trees : List Tree), collect (tasks.map f) = .ok trees →
      collect (tasks.map g) = .ok trees := by
  intro tasks
  induction tasks with
  | nil =>
    intro trees h
    simpa [collect] using h
  | cons task tasks ih =>
    intro trees h
    cases hf : f task with
    | error err => simp [collect, hf] at h
    | ok tree =>
      cases hr : collect (tasks.map f) with
      | error err => simp [collect, hf, hr, Except.map] at h
      | ok rest =>
        have eq : tree :: rest = trees := by simpa [collect, hf, hr, Except.map] using h
        subst trees
        have hg := hm task tree hf
        have hgRest := ih rest hr
        simp [collect, hg, hgRest, Except.map]
theorem derive_mono (env : Environment) (fuel : Nat) :
    ∀ larger task tree, fuel ≤ larger → derive env fuel task = .ok tree →
      derive env larger task = .ok tree := by
  induction fuel with
  | zero =>
    intro larger task tree hle h
    simp [derive] at h
  | succ fuel ih =>
    intro larger task tree hle h
    cases larger with
    | zero => omega
    | succ larger =>
      have hleSmall : fuel ≤ larger := Nat.le_of_succ_le_succ hle
      cases hs : step env fuel task with
      | error err => simp [derive, hs, bind, Except.bind] at h
      | ok pair =>
        rcases pair with ⟨lab, tasks⟩
        cases hc : collect (tasks.map (derive env fuel)) with
        | error err => simp [derive, hs, hc, bind, Except.bind] at h
        | ok trees =>
          have eq : Tree.node lab trees = tree := by
            simpa [derive, hs, hc, bind, Except.bind, Functor.map, Except.map,
              Pure.pure, Except.pure] using h
          subst tree
          have hsLarge := step_mono env fuel larger task (lab, tasks) hleSmall hs
          have hcLarge := collect_mono (derive env fuel) (derive env larger)
            (fun task tree ht => ih larger task tree hleSmall ht) tasks trees hc
          simp [derive, hsLarge, hcLarge, bind, Except.bind, Pure.pure, Except.pure]
/-! The cache is only an optimization. Every entry carries a proof equating it to
`derive`; a hash selects candidates, and `sameTask` must produce an equality proof
before a result is reused. Unsupported equality cases merely miss the cache. -/
def sameLevel : (a b : Level) → Option (PLift (a = b))
  | .zero, .zero => some ⟨rfl⟩
  | .succ a, .succ b => do
    let ⟨h⟩ ← sameLevel a b
    pure ⟨congrArg Level.succ h⟩
  | .max a b, .max c d => do
    let ⟨h⟩ ← sameLevel a c
    let ⟨k⟩ ← sameLevel b d
    pure ⟨(congrArg (fun x => Level.max x b) h).trans (congrArg (Level.max c) k)⟩
  | .imax a b, .imax c d => do
    let ⟨h⟩ ← sameLevel a c
    let ⟨k⟩ ← sameLevel b d
    pure ⟨(congrArg (fun x => Level.imax x b) h).trans (congrArg (Level.imax c) k)⟩
  | .param a, .param b => if h : a = b then some ⟨congrArg Level.param h⟩ else none
  | _, _ => none
def sameLevels : (a b : List Level) → Option (PLift (a = b))
  | [], [] => some ⟨rfl⟩
  | a :: as, b :: bs => do
    let ⟨h⟩ ← sameLevel a b
    let ⟨k⟩ ← sameLevels as bs
    pure ⟨(congrArg (fun x => x :: as) h).trans (congrArg (List.cons b) k)⟩
  | _, _ => none
def sameBinder (a b : BinderInfo) : Option (PLift (a = b)) := by
  cases a <;> cases b <;> first | exact some ⟨rfl⟩ | exact none
def sameLiteral : (a b : Literal) → Option (PLift (a = b))
  | .natVal a, .natVal b => if h : a = b then some ⟨congrArg Literal.natVal h⟩ else none
  | .strVal a, .strVal b => if h : a = b then some ⟨congrArg Literal.strVal h⟩ else none
  | _, _ => none
def sameExpr : (a b : Expr) → Option (PLift (a = b))
  | .bvar a, .bvar b => if h : a = b then some ⟨congrArg Expr.bvar h⟩ else none
  | .sort a, .sort b => do
    let ⟨h⟩ ← sameLevel a b
    pure ⟨congrArg Expr.sort h⟩
  | .const a us, .const b vs => do
    if h : a = b then
      let ⟨k⟩ ← sameLevels us vs
      pure ⟨by cases h; cases k; rfl⟩
    else none
  | .app a b, .app c d => do
    let ⟨h⟩ ← sameExpr a c
    let ⟨k⟩ ← sameExpr b d
    pure ⟨by cases h; cases k; rfl⟩
  | .lam n t b i, .lam m u c j => do
    if hn : n = m then
      let ⟨ht⟩ ← sameExpr t u
      let ⟨hb⟩ ← sameExpr b c
      let ⟨hi⟩ ← sameBinder i j
      pure ⟨by cases hn; cases ht; cases hb; cases hi; rfl⟩
    else none
  | .forallE n t b i, .forallE m u c j => do
    if hn : n = m then
      let ⟨ht⟩ ← sameExpr t u
      let ⟨hb⟩ ← sameExpr b c
      let ⟨hi⟩ ← sameBinder i j
      pure ⟨by cases hn; cases ht; cases hb; cases hi; rfl⟩
    else none
  | .letE n t v b d, .letE m u w c e => do
    if hn : n = m then
      if hd : d = e then
        let ⟨ht⟩ ← sameExpr t u
        let ⟨hv⟩ ← sameExpr v w
        let ⟨hb⟩ ← sameExpr b c
        pure ⟨by cases hn; cases ht; cases hv; cases hb; cases hd; rfl⟩
      else none
    else none
  | .lit a, .lit b => do
    let ⟨h⟩ ← sameLiteral a b
    pure ⟨congrArg Expr.lit h⟩
  | .proj n i a, .proj m j b => do
    if hn : n = m then
      if hi : i = j then
        let ⟨h⟩ ← sameExpr a b
        pure ⟨by cases hn; cases hi; cases h; rfl⟩
      else none
    else none
  | _, _ => none
namespace EraseMemo
-- PRIVATE experiment: fresh per-call cache, bounded by entries, not bytes.
private abbrev Certified (e : Expr) :=
  { result : Expr // Solidity.Goals.GoalPinSpecV2.erase e = result }
private structure Entry where
  key : Expr
  value : Expr
  proof : Solidity.Goals.GoalPinSpecV2.erase key = value
private structure Cache where
  entries : Std.HashMap UInt64 (List Entry) := {}
  count : Nat := 0
private def find (e : Expr) : List Entry → Option (Certified e)
  | [] => none
  | entry :: rest => match sameExpr e entry.key with
    | none => find e rest
    | some ⟨h⟩ => some ⟨entry.value, by cases h; exact entry.proof⟩
private def save (e : Expr) (value : Certified e) (cache : Cache) : Cache :=
  let base : Cache := if cache.count < 1024 then cache else {}
  let key := hash e
  ⟨base.entries.insert key (⟨e, value.val, value.property⟩ :: base.entries.getD key []),
    base.count + 1⟩
private def visit (e : Expr) : StateM Cache (Certified e) := do
  let cache ← get
  if let some value := find e (cache.entries.getD (hash e) []) then return value
  let compute : StateM Cache (Certified e) := do
    match e with
    | .app f a => do
      let x ← visit f
      let y ← visit a
      pure ⟨.app x.val y.val, by simp [Solidity.Goals.GoalPinSpecV2.erase, x.property, y.property]⟩
    | .lam _ ty body info => do
      let x ← visit ty
      let y ← visit body
      pure ⟨.lam .anonymous x.val y.val info, by
        simp [Solidity.Goals.GoalPinSpecV2.erase, x.property, y.property]⟩
    | .forallE _ ty body info => do
      let x ← visit ty
      let y ← visit body
      pure ⟨.forallE .anonymous x.val y.val info, by
        simp [Solidity.Goals.GoalPinSpecV2.erase, x.property, y.property]⟩
    | .letE _ ty value body nondep => do
      let x ← visit ty
      let y ← visit value
      let z ← visit body
      pure ⟨.letE .anonymous x.val y.val z.val nondep, by
        simp [Solidity.Goals.GoalPinSpecV2.erase, x.property, y.property, z.property]⟩
    | .mdata _ inner => do
      let x ← visit inner
      pure ⟨x.val, by simpa [Solidity.Goals.GoalPinSpecV2.erase] using x.property⟩
    | .proj name index inner => do
      let x ← visit inner
      pure ⟨.proj name index x.val, by simp [Solidity.Goals.GoalPinSpecV2.erase, x.property]⟩
    | .bvar i => pure ⟨.bvar i, rfl⟩
    | .fvar i => pure ⟨.fvar i, rfl⟩
    | .mvar i => pure ⟨.mvar i, rfl⟩
    | .sort u => pure ⟨.sort u, rfl⟩
    | .const name levels => pure ⟨.const name levels, rfl⟩
    | .lit value => pure ⟨.lit value, rfl⟩
  let value ← compute
  modify (save e value)
  return value
termination_by structural e
private def run (e : Expr) : Expr := ((visit e).run {}).1.val
private theorem run_eq (e : Expr) : run e = Solidity.Goals.GoalPinSpecV2.erase e :=
  ((visit e).run {}).1.property.symm
end EraseMemo
-- Applies only to subsequently compiled calls, not precompiled Spec functions.
@[csimp] private theorem erase_eq_memo : Solidity.Goals.GoalPinSpecV2.erase = EraseMemo.run := by
  funext e
  exact (EraseMemo.run_eq e).symm
#print axioms erase_eq_memo

open Solidity.Goals.GoalPinSpecV2
def sameLocal : (a b : Local) → Option (PLift (a = b))
  | ⟨t, i⟩, ⟨u, j⟩ => do
    let ⟨ht⟩ ← sameExpr t u
    let ⟨hi⟩ ← sameBinder i j
    pure ⟨by cases ht; cases hi; rfl⟩
def sameLocals : (a b : List Local) → Option (PLift (a = b))
  | [], [] => some ⟨rfl⟩
  | a :: as, b :: bs => do
    let ⟨ha⟩ ← sameLocal a b
    let ⟨ht⟩ ← sameLocals as bs
    pure ⟨by cases ha; cases ht; rfl⟩
  | _, _ => none
def sameTask : (a b : Task) → Option (PLift (a = b))
  | ⟨ps, ls, active, e⟩, ⟨qs, ms, running, f⟩ => do
    if hp : ps = qs then
      if ha : active = running then
        let ⟨hl⟩ ← sameLocals ls ms
        let ⟨he⟩ ← sameExpr e f
        pure ⟨by cases hp; cases hl; cases ha; cases he; rfl⟩
      else none
    else none
structure CacheEntry (env : Environment) where
  fuel : Nat
  task : Task
  result : Except Error Tree
  proof : derive env fuel task = result
abbrev Cache (env : Environment) := Std.HashMap UInt64 (List (CacheEntry env))
abbrev Certified (env : Environment) (fuel : Nat) (task : Task) :=
  { result : Except Error Tree // derive env fuel task = result }

def taskHash (task : Task) : UInt64 :=
  let localsHash := task.locals.foldl
    (fun h l => mixHash h (mixHash (hash l.type) (hash l.info))) (hash task.params)
  mixHash (hash task.expression) (mixHash (hash task.active) localsHash)

def findEntry (env : Environment) (fuel : Nat) (task : Task) :
    List (CacheEntry env) → Option (Certified env fuel task)
  | [] => none
  | entry :: rest =>
    match sameTask task entry.task with
    | none => findEntry env fuel task rest
    | some ⟨ht⟩ =>
      if hf : fuel = entry.fuel then
        some ⟨entry.result, by cases hf; cases ht; exact entry.proof⟩
      else if hle : entry.fuel ≤ fuel then
        match hr : entry.result with
        | .error _ => findEntry env fuel task rest
        | .ok tree =>
          have old : derive env entry.fuel task = .ok tree := by
            rw [ht]
            exact entry.proof.trans hr
          some ⟨.ok tree, derive_mono env entry.fuel fuel task tree hle old⟩
      else findEntry env fuel task rest

def lookup (env : Environment) (fuel : Nat) (task : Task) (cache : Cache env) :
    Option (Certified env fuel task) :=
  findEntry env fuel task (cache.getD (taskHash task) [])

def save (env : Environment) (fuel : Nat) (task : Task) (value : Certified env fuel task)
    (cache : Cache env) : Cache env :=
  let key := taskHash task
  let entry : CacheEntry env := ⟨fuel, task, value.val, value.property⟩
  cache.insert key (entry :: cache.getD key [])

def deriveMemo (env : Environment) : (fuel : Nat) → (task : Task) →
    StateM (Cache env) (Certified env fuel task)
  | 0, task => pure ⟨.error .resource, rfl⟩
  | fuel + 1, task => do
    let cache ← get
    if let some value := lookup env (fuel + 1) task cache then
      return value
    let value ← match h : step env fuel task with
      | .error err =>
        pure ⟨.error err, by simp [derive, h, bind, Except.bind]⟩
      | .ok (lab, tasks) => do
        let rec children (tasks : List Task) : StateM (Cache env)
            { output : Except Error (List Tree) //
              collect (tasks.map (derive env fuel)) = output } := do
          match tasks with
          | [] => return ⟨.ok [], rfl⟩
          | t :: ts =>
            let a ← deriveMemo env fuel t
            match ha : a.val with
            | .error err =>
              return ⟨.error err, by simp [List.map_cons, a.property, ha, collect]⟩
            | .ok tree =>
              let b ← children ts
              return ⟨b.val.map (tree :: ·), by
                simp [List.map_cons, a.property, ha, collect, b.property]⟩
        let output ← children tasks
        let result := output.val.map (fun trees => Tree.node lab trees)
        pure ⟨result, by
          cases hc : output.val <;>
            simp [derive, h, output.property, result, bind, Except.bind, Except.map,
              Pure.pure, Except.pure, hc]⟩
    modify (save env (fuel + 1) task value)
    return value


/-- Inspect the actual goal declaration before traversing its statement. -/
def recompute (env : Environment) (fuel : Nat) (name : Lean.Name) : Except Error Tree := do
  let (label, task) ← root env name
  let certified := ((deriveMemo env fuel task).run {}).1
  let body ← certified.val
  pure (.node label [body])

/-! Exact closed-input certificates let inference results be reused across active paths.
The separate tree cache still checks the entire task and fuel. -/
private def inferClosed (env : Environment) (e : Expr) : Except Error Expr :=
  match Kernel.check env {} e with
  | .ok ty => .ok ty
  | .error err => .error (kernelFailure .illTyped err)
private structure InferEntry (env : Environment) where
  key : Expr
  result : Except Error Expr
  proof : inferClosed env key = result
private abbrev InferCache (env : Environment) := Std.HashMap UInt64 (List (InferEntry env))
private def findInference (env : Environment) (key : Expr) :
    List (InferEntry env) → Option { r : Except Error Expr // inferClosed env key = r }
  | [] => none
  | entry :: rest =>
    match sameExpr key entry.key with
    | none => findInference env key rest
    | some ⟨h⟩ => some ⟨entry.result, by cases h; exact entry.proof⟩
private def inferenceOracle (env : Environment) (cache : InferCache env) (task : Task) :
    { r : Except Error Expr // inferred env task = r } :=
  let key := close task.locals (erase task.expression)
  match findInference env key (cache.getD (hash key) []) with
  | some value => ⟨value.val, value.property⟩
  | none => ⟨inferred env task, rfl⟩
private structure QueryState (env : Environment) where
  trees : Cache env := {}
  types : InferCache env := {}
  typeCount : Nat := 0
private def rememberInference (env : Environment) (task : Task) :
    StateM (QueryState env) Unit := do
  let state ← get
  if state.typeCount ≥ 256 then return
  let key := close task.locals (erase task.expression)
  if (findInference env key (state.types.getD (hash key) [])).isSome then return
  let entry : InferEntry env := ⟨key, inferClosed env key, rfl⟩
  modify fun state => ⟨state.trees, state.types.insert (hash key) (entry :: state.types.getD (hash key) []), state.typeCount + 1⟩
private def stepWithInference (inferFn : Task → Except Error Expr) (env : Environment) (fuel : Nat) (t : Task) : Except Error (Label × List Task) := do
  let e := erase t.expression
  let _ ← raw t.params t.locals.length e
  let ty ← inferFn t
  let family ← propResult env fuel ty
  if let .const n levels := e.getAppFn then
    let some ci := env.toKernelEnv.find? n | throw (.definition .missing)
    if ci.levelParams.length != levels.length then throw .invalidUniverse
    if ci.isUnsafe then throw (.definition .unsafeDefinition)
    let args := argumentTasks t e
    match ci with
    | .defnInfo d =>
      if family && (`Solidity).isPrefixOf n && (env.getProjectionFnInfo? n).isNone then
        let dt ← raw d.levelParams 0 d.type
        let dv ← raw d.levelParams 0 d.value
        if t.active.contains n then
          return (← label t 4 (n :: d.levelParams) [d.levelParams.length] [dt, dv], args)
        let body := Expr.beta (d.value.instantiateLevelParams d.levelParams levels) e.getAppArgs
        let next := { t with active := n :: t.active, expression := body }
        return (← label t 2 (n :: d.levelParams) [d.levelParams.length] [dt, dv], args ++ [template next ci d.type, template next ci d.value, next])
      else
        return ← folded t ci args
    | .inductInfo d =>
      if family then
        let dt ← raw d.levelParams 0 d.type
        if t.active.contains n then
          return (← label t 4 (n :: d.levelParams) [d.numParams, d.numIndices] [dt], args)
        let (ctors, fields) ← signatureNames env d
        let projections := fields.zipIdx.filterMap fun (name, i) => if i % 2 == 1 then some name else none
        let names := ctors ++ projections
        let next := { t with active := n :: t.active }
        let sigs ← names.mapM (signature env next d levels e.getAppArgs.toList)
        return (← label t 3 (n :: d.levelParams ++ d.all ++ ctors ++ fields ++ sigs.flatMap (·.params))
          ([d.levelParams.length, d.all.length, ctors.length, fields.length,
           d.numParams, d.numIndices] ++ sigs.map (·.params.length) ++
            sigs.map (·.requestedIndices.length))
          (dt :: sigs.map (·.source) ++ sigs.flatMap (·.requestedIndices)),
          args ++ [template next ci d.type] ++ sigs.flatMap (fun s => [s.original, s.instantiated]))
      else
        return ← folded t ci args
    | _ => return ← folded t ci args
  else
    let children ← match e with
      | .app f a => pure [child t f, child t a]
      | .lam _ ty body bi | .forallE _ ty body bi =>
        pure [child t ty, { t with locals := ⟨ty, bi⟩ :: t.locals, expression := body }]
      | .letE _ ty value body _ =>
        pure [child t ty, child t value, child t (body.instantiate1 value)]
      | .proj _ _ target => do
        let targetType ← inferFn (child t target)
        let openType ← peel t.locals.length targetType
        pure [child t target, child t openType]
      | _ => pure []
    return (← label t 0, children)
private theorem stepWithInference_eq (env : Environment) (fuel : Nat) (task : Task)
    (inferFn : Task → Except Error Expr) (correct : ∀ t, inferFn t = inferred env t) :
    stepWithInference inferFn env fuel task = step env fuel task := by
  have h : inferFn = inferred env := funext correct
  subst inferFn
  rfl
private def queryStep (env : Environment) (fuel : Nat) (task : Task) :
    StateM (QueryState env)
      { r : Except Error (Label × List Task) // step env fuel task = r } := do
  match raw task.params task.locals.length (erase task.expression) with
  | .error _ => return ⟨step env fuel task, rfl⟩
  | .ok _ =>
    rememberInference env task
    let state ← get
    let oracle := fun t => (inferenceOracle env state.types t).val
    return ⟨stepWithInference oracle env fuel task,
      (stepWithInference_eq env fuel task oracle
        (fun t => (inferenceOracle env state.types t).property.symm)).symm⟩
private def deriveQueries (env : Environment) : (fuel : Nat) → (task : Task) →
    StateM (QueryState env) (Certified env fuel task)
  | 0, task => pure ⟨.error .resource, rfl⟩
  | fuel + 1, task => do
    let cache ← get
    if let some value := lookup env (fuel + 1) task cache.trees then
      return value
    let next ← queryStep env fuel task
    let value ← match h : next.val with
      | .error err =>
        pure ⟨.error err, by
          have hs := next.property.trans h
          simp [derive, hs, bind, Except.bind]⟩
      | .ok (lab, tasks) => do
        have hs := next.property.trans h
        let rec children (tasks : List Task) : StateM (QueryState env)
            { output : Except Error (List Tree) //
              collect (tasks.map (derive env fuel)) = output } := do
          match tasks with
          | [] => return ⟨.ok [], rfl⟩
          | t :: ts =>
            let a ← deriveQueries env fuel t
            match ha : a.val with
            | .error err =>
              return ⟨.error err, by simp [List.map_cons, a.property, ha, collect]⟩
            | .ok tree =>
              let b ← children ts
              return ⟨b.val.map (tree :: ·), by
                simp [List.map_cons, a.property, ha, collect, b.property]⟩
        let output ← children tasks
        let result := output.val.map (fun trees => Tree.node lab trees)
        pure ⟨result, by
          cases hc : output.val <;>
            simp [derive, hs, output.property, result, bind, Except.bind, Except.map,
              Pure.pure, Except.pure, hc]⟩
    modify fun state => { state with trees := save env (fuel + 1) task value state.trees }
    return value


private def recomputeQueries (env : Environment) (fuel : Nat) (name : Lean.Name) :
    Except Error Tree := do
  let (label, task) ← root env name
  let certified := ((deriveQueries env fuel task).run {}).1
  let body ← certified.val
  pure (.node label [body])
@[csimp] private theorem recompute_eq_queries : recompute = recomputeQueries := by
  funext env fuel name
  cases h : root env name with
  | error err => simp [recompute, recomputeQueries, h, bind, Except.bind]
  | ok pair =>
    rcases pair with ⟨lab, task⟩
    have same : ((deriveQueries env fuel task).run {}).1.val =
        ((deriveMemo env fuel task).run {}).1.val :=
      ((deriveQueries env fuel task).run {}).1.property.symm.trans
        ((deriveMemo env fuel task).run {}).1.property
    simp [recompute, recomputeQueries, h, bind, Except.bind, same]

/-- Digest the canonical graph; malformed encodings fail closed. -/
def digest (env : Environment) (fuel : Nat) (name : Lean.Name) : Except Error (List Nat) := do
  let tree ← recompute env fuel name
  let some bytes := EncodingV2.encode tree | throw .unsupported
  pure (Solidity.Hashes.sha256 bytes)

/-- The executable traversal produces a derivation in the reference graph. -/
theorem derive_sound (env : Environment) (fuel : Nat) :
    ∀ task, Derives env fuel task (derive env fuel task) := by
  induction fuel with
  | zero =>
    intro task
    exact .exhausted
  | succ fuel ih =>
    intro task
    cases h : step env fuel task with
    | error err =>
      simpa [derive, h] using (Derives.failed h)
    | ok pair =>
      rcases pair with ⟨lab, tasks⟩
      have children : DerivesList env fuel tasks (tasks.map (derive env fuel)) := by
        clear h
        induction tasks with
        | nil => exact .nil
        | cons t ts hts => exact .cons (ih t) hts
      cases hc : collect (tasks.map (derive env fuel)) with
      | error err =>
        simpa [derive, h, hc, Except.bind, Except.map, bind, Functor.map] using
          (Derives.childFailed h children hc)
      | ok trees =>
        simpa [derive, h, hc, Except.bind, Except.map, bind, Functor.map] using
          (Derives.node h children hc)

/-- Every reference derivation agrees with the executable traversal. -/
theorem derive_complete (env : Environment) (fuel : Nat) :
    ∀ {task output}, Derives env fuel task output → derive env fuel task = output := by
  induction fuel with
  | zero =>
    intro task output h
    cases h
    rfl
  | succ fuel ih =>
    have list_complete : ∀ {tasks outputs}, DerivesList env fuel tasks outputs →
        tasks.map (derive env fuel) = outputs := by
      intro tasks outputs h
      induction tasks generalizing outputs with
      | nil => cases h; rfl
      | cons t ts tail =>
        cases h with
        | cons first rest => simp only [List.map_cons, ih first, tail rest]
    intro task output h
    cases h with
    | failed hs => simp [derive, hs, bind, Except.bind]
    | node hs children hc =>
      have he := list_complete children
      simp [derive, hs, he, hc, Except.bind, bind, Pure.pure, Except.pure]
    | childFailed hs children hc =>
      have he := list_complete children
      simp [derive, hs, he, hc, Except.bind, bind]

/-- Root recomputation agrees exactly with the reference graph. -/
theorem recompute_exact (env : Environment) (fuel : Nat) (name : Lean.Name)
    (output : Except Error Tree) : recompute env fuel name = output ↔ RootGraph env fuel name output := by
  unfold RootGraph
  cases h : root env name with
  | error err => simp [recompute, h, bind, Except.bind, eq_comm]
  | ok pair =>
    rcases pair with ⟨lab, task⟩
    have memoEq : ((deriveMemo env fuel task).run {}).1.val = derive env fuel task :=
      ((deriveMemo env fuel task).run {}).1.property.symm
    constructor
    · intro he
      refine ⟨derive env fuel task, derive_sound env fuel task, ?_⟩
      simpa [recompute, h, memoEq, bind, Functor.map, Except.bind, Except.map,
        Pure.pure, Except.pure] using he.symm
    · rintro ⟨body, hd, he⟩
      have eq := derive_complete env fuel hd
      simpa [recompute, h, memoEq, eq, bind, Functor.map, Except.bind, Except.map,
        Pure.pure, Except.pure] using he.symm

/-- The reference traversal has at most one result for fixed fuel. -/
theorem graph_deterministic (env : Environment) (fuel : Nat) (name : Lean.Name)
    (a b : Except Error Tree) (ha : RootGraph env fuel name a)
    (hb : RootGraph env fuel name b) : a = b :=
  ((recompute_exact env fuel name a).2 ha).symm.trans
    ((recompute_exact env fuel name b).2 hb)

/-- A successful reference graph remains valid at every larger fuel bound. -/
theorem graph_budget_adequate (env : Environment) (name : Lean.Name) (fuel : Nat)
    (tree : Tree) (h : RootGraph env fuel name (.ok tree)) (larger : Nat)
    (hle : fuel ≤ larger) : RootGraph env larger name (.ok tree) := by
  unfold RootGraph at h ⊢
  cases hr : root env name with
  | error err => simp [hr] at h
  | ok pair =>
    rcases pair with ⟨lab, task⟩
    simp only [hr] at h ⊢
    obtain ⟨body, hd, he⟩ := h
    cases body with
    | error err => simp [Except.map] at he
    | ok bodyTree =>
      have old : derive env fuel task = .ok bodyTree := derive_complete env fuel hd
      have new := derive_mono env fuel larger task bodyTree hle old
      refine ⟨.ok bodyTree, ?_, he⟩
      rw [← new]
      exact derive_sound env larger task

/-- Every supported root has a bound after which recomputation succeeds. -/
theorem supported_complete (env : Environment) (name : Lean.Name)
    (h : Supported env name) :
    ∃ bound tree, ∀ fuel, bound ≤ fuel → recompute env fuel name = .ok tree := by
  obtain ⟨bound, tree, graph⟩ := h
  refine ⟨bound, tree, fun fuel hle => ?_⟩
  exact (recompute_exact env fuel name (.ok tree)).2
    (graph_budget_adequate env name bound tree graph fuel hle)

/-- Equal digests identify input bytes only under the stated collision boundary. -/
theorem collision_boundary (a b : List Nat)
    (h : Solidity.Goals.GoalPinSpec.CollisionFreeOn a b)
    (digestEq : Solidity.Hashes.sha256 a = Solidity.Hashes.sha256 b) : a = b :=
  h digestEq

open Lean Elab Command

/-- Report the failure class without treating an incomplete traversal as a digest. -/
def errorLabel : Error → String
  | .definition _ => "definition"
  | .notProposition => "notProposition"
  | .invalidUniverse => "invalidUniverse"
  | .freeVariable => "freeVariable"
  | .metavariable => "metavariable"
  | .illScoped => "illScoped"
  | .illTyped => "illTyped"
  | .unsupported => "unsupported"
  | .resource => "resource"
  | .recursion => "recursion"
  | .interrupted => "interrupted"
  | .coverage _ => "coverage"
  | .duplicatePin => "duplicatePin"
  | .malformedPin => "malformedPin"
  | .malformedManifest => "malformedManifest"
  | .unknownGoal => "unknownGoal"
  | .missingPin => "missingPin"
  | .missingDecision => "missingDecision"
  | .decisionMismatch => "decisionMismatch"
  | .digestMismatch => "digestMismatch"

/-- Checked rows are retained so the complete registry can be checked outward. -/
structure CheckedPin where
  goal : Lean.Name
  decision : String
  digest : List Nat
  deriving Inhabited

initialize pinExt : SimplePersistentEnvExtension CheckedPin (Array CheckedPin) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun arrays => arrays.foldl (· ++ ·) #[] }

namespace RawMemoProbe
/-! PRIVATE UNCHECKED fragment. Insert INSIDE Solidity.GoalPins in the original
module after sameExpr. This memoizes every recursive reify subexpression, not
only raw's top-level requests. The count is an entry bound, not an RSS bound. -/
private structure SyntaxEntry where
  key : Expr
  result : Option Solidity.Goals.GoalPinSpec.Canonical
  proof : Solidity.Goals.GoalPinSpec.reify key = result
private structure SyntaxCache where
  entries : Std.HashMap UInt64 (List SyntaxEntry) := {}
  count : Nat := 0
private abbrev Canon := Solidity.Goals.GoalPinSpec.Canonical
private abbrev RefCert (e : Expr) :=
  { result : Option Canon // Solidity.Goals.GoalPinSpec.reify e = result }
private def findSyntax (e : Expr) : List SyntaxEntry → Option (RefCert e)
  | [] => none
  | x :: xs => match sameExpr e x.key with
    | none => findSyntax e xs
    | some ⟨h⟩ => some ⟨x.result, by cases h; exact x.proof⟩
private def saveSyntax (e : Expr) (v : RefCert e) (s : SyntaxCache) : SyntaxCache :=
  let base : SyntaxCache := if s.count < 1024 then s else {}
  let key := hash e
  ⟨base.entries.insert key (⟨e, v.val, v.property⟩ :: base.entries.getD key []), base.count + 1⟩
private def reifyDAG (e : Expr) : StateM SyntaxCache (RefCert e) := do
  let cache ← get
  if let some v := findSyntax e (cache.entries.getD (hash e) []) then return v
  let compute : StateM SyntaxCache (RefCert e) := do
    match he : e with
    | .bvar i => pure ⟨some (.bvar i), by simp [Solidity.Goals.GoalPinSpec.reify]⟩
    | .fvar _ | .mvar _ => pure ⟨none, by simp [Solidity.Goals.GoalPinSpec.reify]⟩
    | .sort u => pure ⟨some (.sort u), by simp [Solidity.Goals.GoalPinSpec.reify]⟩
    | .const n us => pure ⟨some (.const n us), by simp [Solidity.Goals.GoalPinSpec.reify]⟩
    | .app f a => do
      let x ← reifyDAG f
      match hx : x.val with
      | none => pure ⟨none, by simp [Solidity.Goals.GoalPinSpec.reify, x.property, hx, bind, Pure.pure] <;> rfl⟩
      | some c =>
        let y ← reifyDAG a
        pure ⟨y.val.map (Solidity.Goals.GoalPinSpec.Canonical.app c), by
          simp [Solidity.Goals.GoalPinSpec.reify, x.property, hx, y.property, bind, Pure.pure, Option.map_eq_bind, Function.comp_def] <;> rfl⟩
    | .lam _ t b bi => do
      let x ← reifyDAG t
      match hx : x.val with
      | none => pure ⟨none, by simp [Solidity.Goals.GoalPinSpec.reify, x.property, hx, bind, Pure.pure] <;> rfl⟩
      | some c =>
        let y ← reifyDAG b
        pure ⟨y.val.map (fun d => Solidity.Goals.GoalPinSpec.Canonical.lam c d bi), by
          simp [Solidity.Goals.GoalPinSpec.reify, x.property, hx, y.property, bind, Pure.pure, Option.map_eq_bind, Function.comp_def] <;> rfl⟩
    | .forallE _ t b bi => do
      let x ← reifyDAG t
      match hx : x.val with
      | none => pure ⟨none, by simp [Solidity.Goals.GoalPinSpec.reify, x.property, hx, bind, Pure.pure] <;> rfl⟩
      | some c =>
        let y ← reifyDAG b
        pure ⟨y.val.map (fun d => Solidity.Goals.GoalPinSpec.Canonical.forallE c d bi), by
          simp [Solidity.Goals.GoalPinSpec.reify, x.property, hx, y.property, bind, Pure.pure, Option.map_eq_bind, Function.comp_def] <;> rfl⟩
    | .letE _ t value b nd => do
      let x ← reifyDAG t
      match hx : x.val with
      | none => pure ⟨none, by simp [Solidity.Goals.GoalPinSpec.reify, x.property, hx, bind, Pure.pure] <;> rfl⟩
      | some c =>
        let y ← reifyDAG value
        match hy : y.val with
        | none => pure ⟨none, by simp [Solidity.Goals.GoalPinSpec.reify, x.property, hx, y.property, hy, bind, Pure.pure] <;> rfl⟩
        | some d =>
          let z ← reifyDAG b
          pure ⟨z.val.map (fun f => Solidity.Goals.GoalPinSpec.Canonical.letE c d f nd), by
            simp [Solidity.Goals.GoalPinSpec.reify, x.property, hx, y.property, hy, z.property, bind, Pure.pure, Option.map_eq_bind, Function.comp_def] <;> rfl⟩
    | .lit (.natVal n) => pure ⟨some (.natLit n), by simp [Solidity.Goals.GoalPinSpec.reify]⟩
    | .lit (.strVal s) => pure ⟨some (.strLit s), by simp [Solidity.Goals.GoalPinSpec.reify]⟩
    | .mdata _ inner => do
      let x ← reifyDAG inner
      pure ⟨x.val, by simpa [he, Solidity.Goals.GoalPinSpec.reify] using x.property⟩
    | .proj n i inner => do
      let x ← reifyDAG inner
      pure ⟨x.val.map (Solidity.Goals.GoalPinSpec.Canonical.proj n i), by
        simp [Solidity.Goals.GoalPinSpec.reify, x.property, bind, Pure.pure, Option.map_eq_bind, Function.comp_def] <;> rfl⟩
  let v ← compute
  modify (saveSyntax e v)
  return v
termination_by structural e

-- Pure snapshot oracle: collisions and unsupported sameExpr cases only miss.
private def syntaxOracle (cache : SyntaxCache) (e : Expr) : RefCert e :=
  match findSyntax e (cache.entries.getD (hash e) []) with
  | some v => v
  | none => ⟨Solidity.Goals.GoalPinSpec.reify e, rfl⟩

private def rawUsing (oracle : Expr → Option Canon) (params : List Lean.Name)
    (depth : Nat) (e : Expr) : Except Error Canon := do
  if e.hasFVar then throw .freeVariable
  if e.hasMVar then throw .metavariable
  let some c := oracle e | throw (.definition .malformed)
  if !universesValid params c then throw .invalidUniverse
  if !c.sourceScoped params depth then throw .illScoped
  pure c
private theorem rawUsing_eq (oracle : Expr → Option Canon)
    (correct : ∀ e, oracle e = Solidity.Goals.GoalPinSpec.reify e) :
    rawUsing oracle = raw := by
  have h : oracle = Solidity.Goals.GoalPinSpec.reify := funext correct
  subst oracle
  rfl
private def rawOracle (cache : SyntaxCache) (params : List Lean.Name) (depth : Nat) (e : Expr) :
    { result : Except Error Canon // result = raw params depth e } :=
  ⟨rawUsing (fun e => (syntaxOracle cache e).val) params depth e,
    congrFun (congrFun (congrFun
      (rawUsing_eq _ (fun e => (syntaxOracle cache e).property.symm)) params) depth) e⟩

/-! Certified actual-call wrappers. Raw failures stop before reification; list
failures stop before later elements. No declaration is warmed speculatively. -/
private def rawM (params : List Lean.Name) (depth : Nat) (e : Expr) :
    StateM SyntaxCache { r : Except Error Canon // r = raw params depth e } := do
  if hf : e.hasFVar then
    return ⟨.error .freeVariable, by simp [raw, hf, bind, Except.bind] <;> rfl⟩
  else if hm : e.hasMVar then
    return ⟨.error .metavariable, by simp [raw, hf, hm, bind, Except.bind, Pure.pure, Except.pure] <;> rfl⟩
  else
    let canonResult ← reifyDAG e
    match hs : canonResult.val with
    | none =>
      return ⟨.error (.definition .malformed), by simp [raw, hf, hm, canonResult.property, hs, bind, Except.bind, Pure.pure, Except.pure] <;> rfl⟩
    | some c =>
      let result : Except Error Canon := do
        if !universesValid params c then throw .invalidUniverse
        if !c.sourceScoped params depth then throw .illScoped
        pure c
      return ⟨result, by simp [raw, hf, hm, canonResult.property, hs, result, bind, Except.bind, Pure.pure, Except.pure] <;> rfl⟩

private def labelM (t : Task) (tag : Nat) (names : List Lean.Name := [])
    (numbers : List Nat := []) (records : List Canon := []) :
    StateM SyntaxCache { r : Except Error Label // r = label t tag names numbers records } := do
  let source ← rawM t.params t.locals.length (erase t.expression)
  let result := source.val.map fun c =>
    (⟨tag, t.params ++ names, t.params.length :: t.locals.length :: numbers, c :: records⟩ : Label)
  return ⟨result, by
    dsimp only [result]
    rw [source.property]
    cases h : raw t.params t.locals.length (erase t.expression) <;>
      simp [label, h, bind, Except.bind, Except.map, bind, Except.bind, Pure.pure, Except.pure] <;> rfl⟩

private def rawListM (params : List Lean.Name) (depth : Nat) : (es : List Expr) →
    StateM SyntaxCache { r : Except Error (List Canon) // r = es.mapM (raw params depth) }
  | [] => pure ⟨.ok [], rfl⟩
  | e :: es => do
    let x ← rawM params depth e
    match hx : x.val with
    | .error err =>
      have he := x.property.symm.trans hx
      return ⟨.error err, by simp [List.mapM_cons, he, bind, Except.bind, bind, Except.bind] <;> rfl⟩
    | .ok c =>
      let xs ← rawListM params depth es
      have he := x.property.symm.trans hx
      return ⟨xs.val.map (c :: ·), by
        rw [xs.property]
        simp [List.mapM_cons, he, bind, Except.bind, Except.map, bind, Except.bind, Pure.pure, Except.pure] <;> rfl⟩

private def foldedM (t : Task) (ci : ConstantInfo) (args : List Task) :
    StateM SyntaxCache { r : Except Error (Label × List Task) // r = folded t ci args } := do
  let ty ← rawM ci.levelParams 0 ci.type
  match ht : ty.val with
  | .error err =>
    have he := ty.property.symm.trans ht
    return ⟨.error err, by simp [folded, he, bind, Except.bind, bind, Except.bind] <;> rfl⟩
  | .ok source =>
    let next := if t.active.contains ci.name then [] else [template t ci ci.type]
    let lab ← labelM t 1 (ci.name :: ci.levelParams) [ci.levelParams.length] [source]
    let result := lab.val.map fun l => (l, args ++ next)
    have he := ty.property.symm.trans ht
    return ⟨result, by
      dsimp only [result]
      rw [lab.property]
      cases hl : label t 1 (ci.name :: ci.levelParams) [ci.levelParams.length] [source] <;>
        simp [folded, he, hl, next, bind, Except.bind, Except.map, bind, Except.bind, Pure.pure, Except.pure] <;> rfl⟩

private def signatureM (env : Environment) (t : Task) (owner : InductiveVal)
    (levels : List Level) (args : List Expr) (n : Lean.Name) :
    StateM SyntaxCache { r : Except Error Signature // r = signature env t owner levels args n } := do
  match hc : env.toKernelEnv.find? n with
  | none => return ⟨.error (.definition .missing), by simp [signature, hc] <;> rfl⟩
  | some ci =>
    if hu : ci.isUnsafe then
      return ⟨.error (.definition .unsafeDefinition), by simp [signature, hc, hu, bind, Except.bind] <;> rfl⟩
    else if hl : ci.levelParams.length != levels.length then
      return ⟨.error .invalidUniverse, by simp [signature, hc, hu, hl, bind, Except.bind, Pure.pure, Except.pure] <;> rfl⟩
    else
      let source ← rawM ci.levelParams 0 ci.type
      match hs : source.val with
      | .error err =>
        have he := source.property.symm.trans hs
        return ⟨.error err, by simp [signature, hc, hu, hl, he, bind, Except.bind, bind, Except.bind, Pure.pure, Except.pure] <;> rfl⟩
      | .ok sourceSyntax =>
        let constructor := (fun x : ConstantInfo => x matches .ctorInfo _) ci
        let count := if constructor then owner.numParams else owner.numParams + owner.numIndices
        let instantiated := instantiateParameters
          (ci.type.instantiateLevelParams ci.levelParams levels) (args.take count)
        let indexArgs := (args.drop owner.numParams).take owner.numIndices
        let indices ← rawListM t.params t.locals.length indexArgs
        let result := indices.val.map fun indexValues =>
          (⟨ci.levelParams, sourceSyntax, template t ci ci.type,
            { t with expression := instantiated }, indexValues⟩ : Signature)
        have he := source.property.symm.trans hs
        return ⟨result, by
          dsimp only [result]
          rw [indices.property]
          cases hi : indexArgs.mapM (raw t.params t.locals.length) <;>
            simp [signature, hc, hu, hl, he, hi, constructor, count,
              instantiated, indexArgs, bind, Except.bind, Except.map, bind, Except.bind, Pure.pure, Except.pure] <;> rfl⟩

private abbrev Checked {α : Type} (spec : Except Error α) :=
  StateM SyntaxCache { r : Except Error α // r = spec }
private def checkedPure {α : Type} (spec : Except Error α) : Checked spec :=
  pure ⟨spec, rfl⟩
private def checkedBind {α β : Type} {spec : Except Error α} {next : α → Except Error β}
    (first : Checked spec) (rest : ∀ a, Checked (next a)) : Checked (spec >>= next) := do
  let a ← first
  match ha : a.val with
  | .error err =>
    have he := a.property.symm.trans ha
    return ⟨.error err, by simp [he, bind, Except.bind]⟩
  | .ok value =>
    let b ← rest value
    have he := a.property.symm.trans ha
    return ⟨b.val, by simpa [he, bind, Except.bind] using b.property⟩

private def nonConstSpec (inferFn : Task → Except Error Expr) (t : Task) (e : Expr) :
    Except Error (Label × List Task) := do
  let children ← match e with
    | .app f a => pure [child t f, child t a]
    | .lam _ ty body bi | .forallE _ ty body bi =>
      pure [child t ty, { t with locals := ⟨ty, bi⟩ :: t.locals, expression := body }]
    | .letE _ ty value body _ =>
      pure [child t ty, child t value, child t (body.instantiate1 value)]
    | .proj _ _ target => do
      let targetType ← inferFn (child t target)
      let openType ← peel t.locals.length targetType
      pure [child t target, child t openType]
    | _ => pure []
  return (← label t 0, children)
private def nonConstM (inferFn : Task → Except Error Expr) (t : Task) (e : Expr) :
    Checked (nonConstSpec inferFn t e) := by
  cases e <;> dsimp only [nonConstSpec]
  all_goals try (apply checkedBind (labelM t 0); intro lab; exact checkedPure _)
  apply checkedBind (checkedPure _)
  intro targetType
  apply checkedBind (checkedPure _)
  intro openType
  apply checkedBind (labelM t 0)
  intro lab
  exact checkedPure _

private def signatureListM (env : Environment) (t : Task) (owner : InductiveVal)
    (levels : List Level) (args : List Expr) : (names : List Lean.Name) →
    Checked (names.mapM (signature env t owner levels args))
  | [] => pure ⟨.ok [], rfl⟩
  | n :: ns => do
    let x ← signatureM env t owner levels args n
    match hx : x.val with
    | .error err =>
      have he := x.property.symm.trans hx
      return ⟨.error err, by simp [List.mapM_cons, he, bind, Except.bind]⟩
    | .ok v =>
      let xs ← signatureListM env t owner levels args ns
      have he := x.property.symm.trans hx
      return ⟨xs.val.map (v :: ·), by
        rw [xs.property]
        simp [List.mapM_cons, he, bind, Except.bind, Except.map, Pure.pure, Except.pure]⟩

private def constSpec (env : Environment) (t : Task) (e : Expr) (family : Bool)
    (n : Lean.Name) (levels : List Level) : Except Error (Label × List Task) := do
  let some ci := env.toKernelEnv.find? n | throw (.definition .missing)
  if ci.levelParams.length != levels.length then throw .invalidUniverse
  if ci.isUnsafe then throw (.definition .unsafeDefinition)
  let args := argumentTasks t e
  match ci with
  | .defnInfo d =>
    if family && (`Solidity).isPrefixOf n && (env.getProjectionFnInfo? n).isNone then
      let dt ← raw d.levelParams 0 d.type
      let dv ← raw d.levelParams 0 d.value
      if t.active.contains n then
        return (← label t 4 (n :: d.levelParams) [d.levelParams.length] [dt, dv], args)
      let body := Expr.beta (d.value.instantiateLevelParams d.levelParams levels) e.getAppArgs
      let next := { t with active := n :: t.active, expression := body }
      return (← label t 2 (n :: d.levelParams) [d.levelParams.length] [dt, dv], args ++ [template next ci d.type, template next ci d.value, next])
    else
      return ← folded t ci args
  | .inductInfo d =>
    if family then
      let dt ← raw d.levelParams 0 d.type
      if t.active.contains n then
        return (← label t 4 (n :: d.levelParams) [d.numParams, d.numIndices] [dt], args)
      let (ctors, fields) ← signatureNames env d
      let projections := fields.zipIdx.filterMap fun (name, i) => if i % 2 == 1 then some name else none
      let names := ctors ++ projections
      let next := { t with active := n :: t.active }
      let sigs ← names.mapM (signature env next d levels e.getAppArgs.toList)
      return (← label t 3 (n :: d.levelParams ++ d.all ++ ctors ++ fields ++ sigs.flatMap (·.params))
        ([d.levelParams.length, d.all.length, ctors.length, fields.length,
         d.numParams, d.numIndices] ++ sigs.map (·.params.length) ++
          sigs.map (·.requestedIndices.length))
        (dt :: sigs.map (·.source) ++ sigs.flatMap (·.requestedIndices)),
        args ++ [template next ci d.type] ++ sigs.flatMap (fun s => [s.original, s.instantiated]))
    else
      return ← folded t ci args
  | _ => return ← folded t ci args

private def constM (env : Environment) (t : Task) (e : Expr) (family : Bool)
    (n : Lean.Name) (levels : List Level) : Checked (constSpec env t e family n levels) := by
  cases hc : env.toKernelEnv.find? n with
  | none => simp only [constSpec, hc]; exact checkedPure _
  | some ci =>
    simp only [constSpec, hc]
    split
    · exact checkedPure _
    · split
      · exact checkedPure _
      · cases ci <;> dsimp only [bind, Except.bind, Pure.pure, Except.pure]
        all_goals try (apply checkedBind (foldedM _ _ _); intro result; exact checkedPure _)
        case defnInfo d =>
          split
          · apply checkedBind (rawM _ _ _)
            intro dt
            apply checkedBind (rawM _ _ _)
            intro dv
            split
            · apply checkedBind (labelM _ _ _ _ _)
              intro lab
              exact checkedPure _
            · apply checkedBind (labelM _ _ _ _ _)
              intro lab
              exact checkedPure _
          · apply checkedBind (foldedM _ _ _)
            intro result
            exact checkedPure _
        case inductInfo d =>
          split
          · apply checkedBind (rawM _ _ _)
            intro dt
            split
            · apply checkedBind (labelM _ _ _ _ _)
              intro lab
              exact checkedPure _
            · apply checkedBind (checkedPure _)
              intro signatures
              apply checkedBind (signatureListM _ _ _ _ _ _)
              intro sigs
              apply checkedBind (labelM _ _ _ _ _)
              intro lab
              exact checkedPure _
          · apply checkedBind (foldedM _ _ _)
            intro result
            exact checkedPure _

private def stepSpec (inferFn : Task → Except Error Expr) (env : Environment)
    (fuel : Nat) (t : Task) : Except Error (Label × List Task) := do
  let e := erase t.expression
  let _ ← raw t.params t.locals.length e
  let ty ← inferFn t
  let family ← propResult env fuel ty
  if let .const n levels := e.getAppFn then
    constSpec env t e family n levels
  else nonConstSpec inferFn t e
private theorem stepSpec_eq (inferFn : Task → Except Error Expr) (env : Environment)
    (fuel : Nat) (t : Task) (correct : ∀ task, inferFn task = inferred env task) :
    stepSpec inferFn env fuel t = step env fuel t := by
  have h : inferFn = inferred env := funext correct
  subst inferFn
  rfl
private def stepM (inferFn : Task → Except Error Expr) (env : Environment)
    (fuel : Nat) (t : Task) : Checked (stepSpec inferFn env fuel t) := by
  unfold stepSpec
  apply checkedBind (rawM _ _ _)
  intro rawSource
  apply checkedBind (checkedPure _)
  intro ty
  apply checkedBind (checkedPure _)
  intro family
  cases (erase t.expression).getAppFn
  all_goals first | exact constM _ _ _ _ _ _ | exact nonConstM _ _ _

private structure MemoState (env : Environment) where
  queries : QueryState env := {}
  syntaxCache : SyntaxCache := {}
private def memoStep (env : Environment) (fuel : Nat) (task : Task) :
    StateM (MemoState env) { r : Except Error (Label × List Task) // step env fuel task = r } := do
  let state ← get
  let (rawResult, syntaxCache) := (rawM task.params task.locals.length (erase task.expression)).run state.syntaxCache
  set { state with syntaxCache }
  match hs : rawResult.val with
  | .error err =>
    have hr := rawResult.property.symm.trans hs
    return ⟨.error err, by simp [step, hr, bind, Except.bind]⟩
  | .ok _ =>
    let (_, queries) := (rememberInference env task).run state.queries
    let oracle := fun t => (inferenceOracle env queries.types t).val
    let (result, syntaxCache) := (stepM oracle env fuel task).run syntaxCache
    set (⟨queries, syntaxCache⟩ : MemoState env)
    return ⟨result.val, (result.property.trans
      (stepSpec_eq oracle env fuel task
        (fun t => (inferenceOracle env queries.types t).property.symm))).symm⟩
private def deriveSyntax (env : Environment) : (fuel : Nat) → (task : Task) →
    StateM (MemoState env) (Certified env fuel task)
  | 0, task => pure ⟨.error .resource, rfl⟩
  | fuel + 1, task => do
    let cache ← get
    if let some value := lookup env (fuel + 1) task cache.queries.trees then
      return value
    let next ← memoStep env fuel task
    let value ← match h : next.val with
      | .error err =>
        pure ⟨.error err, by
          have hs := next.property.trans h
          simp [derive, hs, bind, Except.bind]⟩
      | .ok (lab, tasks) => do
        have hs := next.property.trans h
        let rec children (tasks : List Task) : StateM (MemoState env)
            { output : Except Error (List Tree) //
              collect (tasks.map (derive env fuel)) = output } := do
          match tasks with
          | [] => return ⟨.ok [], rfl⟩
          | t :: ts =>
            let a ← deriveSyntax env fuel t
            match ha : a.val with
            | .error err =>
              return ⟨.error err, by simp [List.map_cons, a.property, ha, collect]⟩
            | .ok tree =>
              let b ← children ts
              return ⟨b.val.map (tree :: ·), by
                simp [List.map_cons, a.property, ha, collect, b.property]⟩
        let output ← children tasks
        let result := output.val.map (fun trees => Tree.node lab trees)
        pure ⟨result, by
          cases hc : output.val <;>
            simp [derive, hs, output.property, result, bind, Except.bind, Except.map,
              Pure.pure, Except.pure, hc]⟩
    modify fun state => { state with queries := { state.queries with trees := save env (fuel + 1) task value state.queries.trees } }
    return value


private def recomputeSyntax (env : Environment) (fuel : Nat) (name : Lean.Name) : Except Error Tree := do
  let (lab, task) ← root env name
  let certified := ((deriveSyntax env fuel task).run {}).1
  let body ← certified.val
  pure (.node lab [body])
private theorem recomputeSyntax_eq : recomputeSyntax = recompute := by
  funext env fuel name
  cases h : root env name with
  | error err => simp [recomputeSyntax, recompute, h, bind, Except.bind]
  | ok pair =>
    rcases pair with ⟨lab, task⟩
    have same : ((deriveSyntax env fuel task).run {}).1.val =
        ((deriveMemo env fuel task).run {}).1.val :=
      ((deriveSyntax env fuel task).run {}).1.property.symm.trans
        ((deriveMemo env fuel task).run {}).1.property
    simp [recomputeSyntax, recompute, h, bind, Except.bind, same]
#print axioms recomputeSyntax_eq

end RawMemoProbe

namespace CompactPlan
open Solidity.Goals.GoalPinSpecV2 Solidity.Goals.GoalPinSpec
variable {α : Type}

private inductive Plan where
  | node (label : Label) (length : Nat) (children : List Plan)
private def planLength : Plan → Nat | .node _ n _ => n
private def forestLength : List Plan → Nat
  | [] => 1
  | p :: ps => 1 + (Encoding.number (planLength p)).length + planLength p + forestLength ps
mutual
  private def feedPlan (push : α → Nat → α) : Plan → α → α
    | .node lab _ ps, s => match EncodingV2.labelBytes lab with
      | none => s
      | some bs => feedForest push ps (bs.foldl push ((Encoding.number bs.length).foldl push s))
  private def feedForest (push : α → Nat → α) : List Plan → α → α
    | [], s => push s 0
    | p :: ps, s => feedForest push ps
        (feedPlan push p ((Encoding.number (planLength p)).foldl push (push s 1)))
end
private structure Stream (α : Type) where
  length : Nat
  feed : α → α
private def reify (push : α → Nat → α) (bs : List Nat) : Stream α :=
  ⟨bs.length, fun s => bs.foldl push s⟩
private def append (a b : Stream α) : Stream α :=
  ⟨a.length + b.length, fun s => b.feed (a.feed s)⟩
private def view (push : α → Nat → α) (p : Plan) : Stream α :=
  ⟨planLength p, feedPlan push p⟩
private def forestView (push : α → Nat → α) (ps : List Plan) : Stream α :=
  ⟨forestLength ps, feedForest push ps⟩
@[simp] private theorem reify_length (push : α → Nat → α) (bs : List Nat) :
    (reify push bs).length = bs.length := rfl
@[simp] private theorem view_length (push : α → Nat → α) (p : Plan) :
    (view push p).length = planLength p := rfl
@[simp] private theorem append_reify (push : α → Nat → α) (a b : List Nat) :
    append (reify push a) (reify push b) = reify push (a ++ b) := by
  simp [append, reify, List.foldl_append]
private theorem view_node (push : α → Nat → α) (lab : Label) (ps : List Plan)
    (bs : List Nat) (h : EncodingV2.labelBytes lab = some bs) :
    view push (.node lab ((Encoding.number bs.length).length + bs.length + forestLength ps) ps) =
      append (reify push (Encoding.number bs.length ++ bs)) (forestView push ps) := by
  simp [view, forestView, append, reify, planLength, feedPlan, h,
    List.foldl_append, List.length_append, Nat.add_assoc]
private theorem forestView_cons (push : α → Nat → α) (p : Plan) (ps : List Plan) :
    forestView push (p :: ps) = append (reify push ([1] ++ Encoding.number (planLength p)))
      (append (view push p) (forestView push ps)) := by
  simp [forestView, forestLength, view, append, reify, feedForest,
    List.foldl_append, Nat.add_assoc] <;> omega
mutual
  private def buildTree : (t : Tree) → {out : Option Plan //
      ∀ (α : Type) (push : α → Nat → α),
        out.map (view push) = (EncodingV2.treeBytes t).map (reify push)}
    | .node lab children =>
      match h : EncodingV2.labelBytes lab with
      | none => ⟨none, by intro α push; simp [EncodingV2.treeBytes, h]⟩
      | some bs =>
        let headLength := (Encoding.number bs.length).length + bs.length
        let f := buildForest children
        match hf : f.val with
        | none => ⟨none, by
            intro α push
            have q := f.property α push
            rw [hf] at q
            have he := Option.map_eq_none_iff.mp q.symm
            simp [EncodingV2.treeBytes, h, he]⟩
        | some ps =>
          let n := headLength + forestLength ps
          ⟨some (.node lab n ps), by
            intro α push
            have q := f.property α push
            rw [hf] at q
            cases hb : EncodingV2.forestBytes children <;>
              simp_all [EncodingV2.treeBytes, n, headLength,
                view_node push lab ps bs h, List.append_assoc]⟩
  private def buildForest : (ts : List Tree) → {out : Option (List Plan) //
      ∀ (α : Type) (push : α → Nat → α),
        out.map (forestView push) = (EncodingV2.forestBytes ts).map (reify push)}
    | [] => ⟨some [], by intro α push; rfl⟩
    | t :: ts =>
      let a := buildTree t
      match ha : a.val with
      | none => ⟨none, by
          intro α push
          have q := a.property α push
          rw [ha] at q
          have ht := Option.map_eq_none_iff.mp q.symm
          simp [EncodingV2.forestBytes, ht]⟩
      | some p =>
        let b := buildForest ts
        match hb : b.val with
        | none => ⟨none, by
            intro α push
            have q := b.property α push
            rw [hb] at q
            have ht := Option.map_eq_none_iff.mp q.symm
            cases hh : EncodingV2.treeBytes t <;> simp [EncodingV2.forestBytes, hh, ht]⟩
        | some ps => ⟨some (p :: ps), by
            intro α push
            have qa := a.property α push
            have qb := b.property α push
            rw [ha] at qa
            rw [hb] at qb
            cases ht : EncodingV2.treeBytes t with
            | none => simp [ht] at qa
            | some bs =>
              have hn : planLength p = bs.length :=
                congrArg Stream.length (Option.some.inj
                  (qa.trans (congrArg (Option.map (reify push)) ht)))
              cases hr : EncodingV2.forestBytes ts <;>
                simp_all [EncodingV2.forestBytes, forestView_cons, List.append_assoc]⟩
end
-- PRIVATE SOURCE PREPARATION ONLY: no Lean validation or RSS claim.
-- Label-bearing plans retain Canonical payloads. Bounds below count entries only.
private def nodePlan (lab : Label) (children : List Plan) : Option Plan := do
  let bs ← EncodingV2.labelBytes lab
  pure (.node lab ((Encoding.number bs.length).length + bs.length + forestLength children) children)
private def consPlan (head : Option Plan) (tail : Option (List Plan)) : Option (List Plan) := do
  let p ← head
  let ps ← tail
  pure (p :: ps)
private theorem buildTree_node (lab : Label) (trees : List Tree) :
    (buildTree (.node lab trees)).val = (buildForest trees).val.bind (nodePlan lab) := by
  conv => lhs; unfold buildTree; dsimp only
  split
  · rename_i h
    cases hf : (buildForest trees).val <;> simp [nodePlan, h, hf]
  · rename_i bs h
    split <;> rename_i hf <;> simp [nodePlan, h, hf]
private theorem buildForest_cons (tree : Tree) (trees : List Tree) :
    (buildForest (tree :: trees)).val =
      consPlan (buildTree tree).val (buildForest trees).val := by
  conv => lhs; unfold buildForest; dsimp only
  split
  · rename_i h
    simp [consPlan, h]
  · rename_i p h
    split <;> rename_i hf <;> simp [consPlan, h, hf]
private abbrev Planned (env : Environment) (fuel : Nat) (task : Task) :=
  { result : Except Error (Option Plan) //
    (derive env fuel task).map (fun tree => (buildTree tree).val) = result }
private structure PlanEntry (env : Environment) where
  fuel : Nat
  task : Task
  result : Except Error (Option Plan)
  proof : (derive env fuel task).map (fun tree => (buildTree tree).val) = result
private structure PlanCache (env : Environment) where
  entries : Std.HashMap UInt64 (List (PlanEntry env)) := {}
  count : Nat := 0
private def findPlan (env : Environment) (fuel : Nat) (task : Task) :
    List (PlanEntry env) → Option (Planned env fuel task)
  | [] => none
  | entry :: rest =>
    if hf : fuel = entry.fuel then
      match sameTask task entry.task with
      | none => findPlan env fuel task rest
      | some ⟨ht⟩ => some ⟨entry.result, by cases hf; cases ht; exact entry.proof⟩
    else findPlan env fuel task rest
private def savePlan (env : Environment) (fuel : Nat) (task : Task)
    (value : Planned env fuel task) (cache : PlanCache env) : PlanCache env :=
  let base : PlanCache env := if cache.count < 128 then cache else {}
  let key := taskHash task
  let entry : PlanEntry env := ⟨fuel, task, value.val, value.property⟩
  ⟨base.entries.insert key (entry :: base.entries.getD key []), base.count + 1⟩
private structure FusedState (env : Environment) where
  -- memoStep never populates queries.trees; no deriveSyntax/deriveQueries call occurs.
  raw : RawMemoProbe.MemoState env := {}
  plans : PlanCache env := {}
private def derivePlan (env : Environment) : (fuel : Nat) → (task : Task) →
    StateM (FusedState env) (Planned env fuel task)
  | 0, task => pure ⟨.error .resource, rfl⟩
  | fuel + 1, task => do
    let state ← get
    if let some value := findPlan env (fuel + 1) task
        (state.plans.entries.getD (taskHash task) []) then return value
    let (next, raw) := (RawMemoProbe.memoStep env fuel task).run state.raw
    set { state with raw }
    let value ← match h : next.val with
      | .error err => pure ⟨.error err, by
          have hs := next.property.trans h
          simp [derive, hs, bind, Except.bind, Except.map]⟩
      | .ok (lab, tasks) => do
        have hs := next.property.trans h
        let rec children (tasks : List Task) : StateM (FusedState env)
            { result : Except Error (Option (List Plan)) //
              (collect (tasks.map (derive env fuel))).map
                (fun trees => (buildForest trees).val) = result } := do
          match tasks with
          | [] => return ⟨.ok (some []), rfl⟩
          | t :: ts =>
            let a ← derivePlan env fuel t
            match ha : a.val with
            | .error err => return ⟨.error err, by
                have qa := a.property
                cases hd : derive env fuel t <;>
                  simp_all [List.map_cons, collect, Except.map, bind, Except.bind]⟩
            | .ok head =>
              -- Even head = none must evaluate the rest: later derive errors win.
              let b ← children ts
              return ⟨b.val.map (consPlan head), by
                have qa := a.property.trans ha
                rw [← b.property]
                clear b a ha
                cases hd : derive env fuel t <;>
                  cases ht : collect (ts.map (derive env fuel)) <;>
                  simp_all [List.map_cons, collect, Except.map, bind, Except.bind,
                    buildForest_cons]⟩
        let output ← children tasks
        let result := output.val.map (fun ps => ps.bind (nodePlan lab))
        pure ⟨result, by
          dsimp only [result]
          rw [← output.property]
          clear result output
          cases hc : collect (tasks.map (derive env fuel)) <;>
            simp [derive, hs, hc, Except.map, bind, Except.bind, Pure.pure,
              Except.pure, buildTree_node]⟩
    modify fun s => { s with plans := savePlan env (fuel + 1) task value s.plans }
    return value
private def recomputePlan (env : Environment) (fuel : Nat) (name : Lean.Name) :
    Except Error (Option Plan) := do
  let (lab, task) ← root env name
  let body ← ((derivePlan env fuel task).run {}).1.val
  pure (body.bind (fun p => nodePlan lab [p]))
private theorem recomputePlan_eq (env : Environment) (fuel : Nat) (name : Lean.Name) :
    recomputePlan env fuel name =
      (recompute env fuel name).map (fun tree => (buildTree tree).val) := by
  cases hr : root env name with
  | error err => simp [recomputePlan, recompute, hr, bind, Except.bind, Except.map]
  | ok pair =>
    rcases pair with ⟨lab, task⟩
    have hp := ((derivePlan env fuel task).run {}).1.property
    have ht := ((deriveMemo env fuel task).run {}).1.property
    simp only [recomputePlan, recompute, hr, bind, Except.bind]
    rw [← hp, ← ht]
    have hn : (buildForest []).val = some [] := rfl
    cases hd : derive env fuel task <;>
      simp [Except.map, bind, Except.bind, Pure.pure, Except.pure,
        buildTree_node, buildForest_cons, consPlan, hn, Option.bind_assoc]

private def framedView (push : α → Nat → α) (p : Plan) : Stream α :=
  append (reify push [71, 80, 2, 0]) (view push p)
private theorem encode_view (t : Tree) (push : α → Nat → α) :
    (buildTree t).val.map (framedView push) = (EncodingV2.encode t).map (reify push) := by
  have q := (buildTree t).property α push
  cases hp : (buildTree t).val <;> cases ht : EncodingV2.treeBytes t <;>
    simp_all [EncodingV2.encode, framedView]
/-- Private diagnostic only: strict result argument is evaluated before the marker. -/
@[noinline] private def phaseResultTrace {β : Type} (marker : String) (result : β) : β :=
  dbgTrace marker (fun _ => result)
private theorem phaseResultTrace_eq {β : Type} (marker : String) (result : β) :
    phaseResultTrace marker result = result := rfl
private def digestPlan (env : Lean.Environment) (fuel : Nat) (name : Lean.Name) :
    Except Error (List Nat) := do
  let tracedName := phaseResultTrace "gp-pins-phase recompute:begin" name
  let tree ← phaseResultTrace "gp-pins-phase recompute:return" (RawMemoProbe.recomputeSyntax env fuel tracedName)
  let some p := phaseResultTrace "gp-pins-phase plan:return" ((buildTree tree).val)
    | throw .unsupported
  let start := Solidity.Hashes.ShaStream.start Solidity.Hashes.shaH0
  let afterPrefix := [71, 80, 2, 0].foldl Solidity.Hashes.ShaStream.push start
  let fed := phaseResultTrace "gp-pins-phase feed:return"
    (feedPlan Solidity.Hashes.ShaStream.push p afterPrefix)
  pure (phaseResultTrace "gp-pins-phase finish:return"
    (Solidity.Hashes.ShaStream.finish (4 + planLength p) fed))
private theorem digest_eq_plan : Solidity.GoalPins.digest = digestPlan := by
  funext env fuel name
  cases hr : recompute env fuel name with
  | error err => simp [RawMemoProbe.recomputeSyntax_eq, phaseResultTrace_eq, digest, digestPlan, hr, bind, Except.bind]
  | ok tree =>
    have q := encode_view tree Solidity.Hashes.ShaStream.push
    cases hp : (buildTree tree).val with
    | none =>
      have he : EncodingV2.encode tree = none := by
        simpa [hp] using q.symm
      simp [RawMemoProbe.recomputeSyntax_eq, phaseResultTrace_eq, digest, digestPlan, hr, hp, he, bind, Except.bind]
    | some p =>
      cases he : EncodingV2.encode tree with
      | none => simp [hp, he] at q
      | some bs =>
        have eq : framedView Solidity.Hashes.ShaStream.push p =
            reify Solidity.Hashes.ShaStream.push bs := by simpa [hp, he] using q
        have hn : 4 + planLength p = bs.length := congrArg Stream.length eq
        have hs : feedPlan Solidity.Hashes.ShaStream.push p
            ([71, 80, 2, 0].foldl Solidity.Hashes.ShaStream.push
              (Solidity.Hashes.ShaStream.start Solidity.Hashes.shaH0)) =
            bs.foldl Solidity.Hashes.ShaStream.push
              (Solidity.Hashes.ShaStream.start Solidity.Hashes.shaH0) :=
          congrFun (congrArg Stream.feed eq)
            (Solidity.Hashes.ShaStream.start Solidity.Hashes.shaH0)
        simp only [RawMemoProbe.recomputeSyntax_eq, phaseResultTrace_eq, digest, digestPlan, hr, hp, he, bind, Except.bind]
        rw [hn, hs, Solidity.Hashes.ShaStream.finish_fold]
#print axioms digest_eq_plan
private def digestFused (env : Environment) (fuel : Nat) (name : Lean.Name) :
    Except Error (List Nat) := do
  let tracedName := phaseResultTrace "gp-pins-phase fused:begin" name
  let some p ← phaseResultTrace "gp-pins-phase fused:return" (recomputePlan env fuel tracedName)
    | throw .unsupported
  let start := Solidity.Hashes.ShaStream.start Solidity.Hashes.shaH0
  let afterPrefix := [71, 80, 2, 0].foldl Solidity.Hashes.ShaStream.push start
  let fed := phaseResultTrace "gp-pins-phase feed:return"
    (feedPlan Solidity.Hashes.ShaStream.push p afterPrefix)
  pure (Solidity.Hashes.ShaStream.finish (4 + planLength p) fed)
private theorem digestFused_eq_plan : digestFused = digestPlan := by
  funext env fuel name
  cases hr : recompute env fuel name with
  | error err =>
    simp [digestFused, digestPlan, recomputePlan_eq, RawMemoProbe.recomputeSyntax_eq,
      phaseResultTrace_eq, hr, bind, Except.bind, Except.map]
  | ok tree =>
    cases hp : (buildTree tree).val <;>
      simp [digestFused, digestPlan, recomputePlan_eq, RawMemoProbe.recomputeSyntax_eq,
        phaseResultTrace_eq, hr, hp, bind, Except.bind, Except.map]
@[csimp] private theorem digest_eq_fused : Solidity.GoalPins.digest = digestFused :=
  digest_eq_plan.trans digestFused_eq_plan.symm
#print axioms digest_eq_fused
end CompactPlan

/-- Print a digest for a registered goal, for preparing a reviewed pin. -/
elab "#goal_pin_digest " id:ident " gp_fuel " fuel:num : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let env ← getEnv
  unless (Solidity.Goal.goalExt.getState env).any (·.decl == name) do
    throwError "goal pin: {name} is not a registered goal"
  match digest env fuel.getNat name with
  | .error err => throwError "goal pin: recomputation failed for {name}: {errorLabel err}"
  | .ok bytes => logInfo m!"{name}: {bytes}"

/-- Check one explicit goal/digest/decision triple against the current environment. -/
elab "#goal_pin " id:ident decision:str " gp_bytes " bytes:num+ " end " " gp_fuel " budget:num : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let env ← getEnv
  unless (Solidity.Goal.goalExt.getState env).any (·.decl == name) do
    throwError "goal pin: {name} is not a registered goal"
  let decisionId := decision.getString
  let some number := (String.mk (decisionId.toList.drop 1)).toNat?
    | throwError "goal pin: malformed decision identifier"
  unless decisionId == "H" ++ toString number do
    throwError "goal pin: malformed decision identifier"
  let expected := bytes.toList.map (·.getNat)
  unless expected.length == 32 && expected.all (· < 256) do
    throwError "goal pin: digest must contain 32 bytes"
  match digest env budget.getNat name with
  | .error err => throwError "goal pin: recomputation failed for {name}: {errorLabel err}"
  | .ok actual =>
    unless actual == expected do
      throwError "goal pin: digest mismatch for {name}"
    if (pinExt.getState env).any (·.goal == name) then
      throwError "goal pin: duplicate entry for {name}"
    modifyEnv (pinExt.addEntry · ⟨name, decisionId, expected⟩)

/-- Fail if any finish-line component or proved roadmap goal is missing. -/
elab "#goal_pins_complete" : command => do
  let required ← liftTermElabM Solidity.Goals.GoalPinSpec.required
  let .ok names := required | throwError "goal pin: could not determine required coverage"
  let pins := pinExt.getState (← getEnv)
  let pinnedNames := pins.toList.map (·.goal)
  unless pinnedNames.eraseDups.length == pinnedNames.length do
    throwError "goal pin: duplicate entries in imported pin tables"
  for name in names do
    unless pins.any (·.goal == name) do
      throwError "goal pin: missing required entry for {name}"

end Solidity.GoalPins
