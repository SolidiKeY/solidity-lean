import Solidity.Tools.GoalPins.EncodingPlan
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
@[noinline] private def wordLimit : Nat := 2^32
@[macro_inline] private def rotr32UInt (a n : Nat) : UInt32 :=
  if a < wordLimit ∧ n < 32 then
    if n = 0 then UInt32.ofNat a else
      (UInt32.ofNat a >>> UInt32.ofNat n) |||
        (UInt32.ofNat a <<< UInt32.ofNat (32-n))
  else UInt32.ofNat (rotr32Reference a n)
@[macro_inline] private def rotr32Word (a n : Nat) : Nat :=
  if a < wordLimit ∧ n < 32 then (rotr32UInt a n).toNat else rotr32Reference a n
private theorem rotr32UInt_eq (a n : Nat) :
    rotr32UInt a n = UInt32.ofNat (rotr32Word a n) := by
  by_cases h : a < wordLimit ∧ n < 32
  · simp only [rotr32Word, if_pos h, UInt32.ofNat_toNat]
  · simp only [rotr32Word, rotr32UInt, if_neg h]
private theorem add32_eq_word : add32 = add32Word := by
  funext a b
  simp [add32, add32Word, Nat.add_mod]
private theorem not32_eq_word : not32 = not32Word := by
  funext a
  simp [not32, not32Word, mask32, UInt32.size]
private theorem rotr32_eq_word : rotr32 = rotr32Word := by
  funext a n
  unfold rotr32Word rotr32UInt wordLimit
  by_cases h : a < 2^32 ∧ n < 32
  · by_cases hn : n = 0
    · simp only [rotr32, if_pos h, if_pos hn, UInt32.toNat_ofNat', Nat.mod_eq_of_lt h.1]
    · have hn32 : n < 2^32 := Nat.lt_trans h.2 (by decide)
      have hsub : 32-n < 32 := Nat.sub_lt (by decide : 0 < 32) (Nat.pos_of_ne_zero hn)
      have hr : a >>> n < 2^32 := Nat.lt_of_le_of_lt (Nat.shiftRight_le a n) h.1
      have shift : UInt32.ofNat a >>> UInt32.ofNat n = UInt32.ofNat (a >>> n) := by
        apply UInt32.toNat_inj.mp
        simp only [UInt32.toNat_shiftRight, UInt32.toNat_ofNat',
          Nat.mod_eq_of_lt h.1, Nat.mod_eq_of_lt hn32, Nat.mod_eq_of_lt h.2, Nat.mod_eq_of_lt hr]
      simp only [if_pos h, if_neg hn]
      rw [shift, ← UInt32.ofNat_shiftLeft a (32-n) hsub, ← UInt32.ofNat_or]
      simp only [UInt32.toNat_ofNat', rotr32, if_neg hn, mask32, Nat.and_two_pow_sub_one_eq_mod]
  · simp only [if_neg h, rotr32Reference]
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
    w.toArray.getD i 0 = w.getD i 0 := (getD_toList w.toArray i).symm
@[macro_inline] private def scheduleWord (get : Nat → Nat) (t : Nat) : Nat :=
  let i := t + 16
  let x := get (i - 15)
  let y := get (i - 2)
  let s0 := rotr32Word x 7 ^^^ rotr32Word x 18 ^^^ (x >>> 3)
  let s1 := rotr32Word y 17 ^^^ rotr32Word y 19 ^^^ (y >>> 10)
  add32Word (add32Word (get (i - 16)) s0) (add32Word (get (i - 7)) s1)
private def stepList (w : List Nat) (t : Nat) : List Nat :=
  w ++ [scheduleWord (fun i => w.getD i 0) t]
@[macro_inline] private def stepArray (w : Array Nat) (t : Nat) : Array Nat :=
  w.push (scheduleWord (fun i => w.getD i 0) t)
private theorem stepArray_toList (w : Array Nat) (t : Nat) :
    (stepArray w t).toList = stepList w.toList t := by
  simp only [stepArray, stepList, scheduleWord, Array.toList_push, getD_toList]
private def initialWords : Nat → List Nat → List Nat
  | 0, _ => []
  | n + 1, a :: b :: c :: d :: rest => ofBytes [a, b, c, d] :: initialWords n rest
  | n + 1, blk => ofBytes (blk.take 4) :: initialWords n (blk.drop 4)
private theorem initialWords_eq (n : Nat) (blk : List Nat) :
    initialWords n blk = (List.range n).map (fun i => ofBytes ((blk.drop (4 * i)).take 4)) := by
  induction n generalizing blk with
  | zero => rfl
  | succ n ih =>
      have hs : initialWords (n + 1) blk = ofBytes (blk.take 4) :: initialWords n (blk.drop 4) := by
        rcases blk with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> rfl
      rw [hs, ih]
      simp only [List.range_succ_eq_map, List.map_cons, List.map_map, Function.comp_def,
        Nat.mul_zero, List.drop_zero, Nat.succ_eq_add_one, Nat.mul_succ,
        List.drop_drop, Nat.add_comm]
private def scheduleArray (blk : List Nat) : Array Nat :=
  let w0 := initialWords 16 blk
  (List.range 48).foldl stepArray w0.toArray
private theorem scheduleArray_toList (blk : List Nat) :
    (scheduleArray blk).toList = shaSchedule blk := by
  simp only [scheduleArray, initialWords_eq, shaSchedule]
  have hom :=
    (List.foldl_hom Array.toList (g₁ := stepArray) (g₂ := stepList) (l := List.range 48)
      (init := ((List.range 16).map fun i => ofBytes ((blk.drop (4 * i)).take 4)).toArray)
      (fun w t => (stepArray_toList w t).symm)).symm
  unfold stepList scheduleWord at hom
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
@[inline] private def roundWork (w : Array Nat) (v : Work) (t : Nat) : Work :=
  let s1 := rotr32Word v.e 6 ^^^ rotr32Word v.e 11 ^^^ rotr32Word v.e 25
  let ch := (v.e &&& v.f) ^^^ (not32Word v.e &&& v.g)
  let t1 := add32Word (add32Word (add32Word v.hh s1) (add32Word ch (kArray.getD t 0))) (w.getD t 0)
  let s0 := rotr32Word v.a 2 ^^^ rotr32Word v.a 13 ^^^ rotr32Word v.a 22
  let maj := (v.a &&& v.b) ^^^ (v.a &&& v.c) ^^^ (v.b &&& v.c)
  let t2 := add32Word s0 maj
  ⟨add32Word t1 t2, v.a, v.b, v.c, add32Word v.d t1, v.e, v.f, v.g⟩
@[inline] private def roundWorkFast (w : Array Nat) (v : Work) (t : Nat) : Work :=
  let u := UInt32.ofNat
  let s1 := rotr32UInt v.e 6 ^^^ rotr32UInt v.e 11 ^^^ rotr32UInt v.e 25
  let ch := (u v.e &&& u v.f) ^^^ (~~~(u v.e) &&& u v.g)
  let t1 := ((u v.hh + s1) + (ch + u (kArray.getD t 0))) + u (w.getD t 0)
  let s0 := rotr32UInt v.a 2 ^^^ rotr32UInt v.a 13 ^^^ rotr32UInt v.a 22
  let maj := (u v.a &&& u v.b) ^^^ (u v.a &&& u v.c) ^^^ (u v.b &&& u v.c)
  let t2 := s0 + maj
  ⟨(t1 + t2).toNat, v.a, v.b, v.c, (u v.d + t1).toNat, v.e, v.f, v.g⟩
@[csimp] private theorem roundWork_eq_fast : roundWork = roundWorkFast := by
  funext w v t
  simp only [roundWork, roundWorkFast, rotr32UInt_eq, add32Word, not32Word,
    UInt32.ofNat_xor, UInt32.ofNat_and, UInt32.ofNat_toNat]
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
private theorem blockWork_eq_fun : blockWork = shaBlock :=
  funext fun h => funext (blockWork_eq h)
@[csimp] private theorem shaBlock_eq_work : shaBlock = blockWork := (Eq.symm blockWork_eq_fun)
/-! One block read straight from a 64-byte buffer: words built from the array, the schedule
in one preallocated array and the eight words returned without intermediate lists. -/
@[inline] private def bufWord (buf : Array Nat) (i : Nat) : Nat :=
  256 * (256 * (256 * (256 * 0 + buf.getD (4 * i) 0) + buf.getD (4 * i + 1) 0) +
    buf.getD (4 * i + 2) 0) + buf.getD (4 * i + 3) 0
private def scheduleBuf (buf : Array Nat) : Array Nat :=
  let w0 := (List.range 16).foldl (fun a i => a.push (bufWord buf i)) (Array.mkEmpty 64)
  (List.range 48).foldl stepArray w0
private def blockBuf (h : List Nat) (buf : Array Nat) : List Nat :=
  let w := scheduleBuf buf
  let v := (List.range 64).foldl (roundWork w) (Work.ofList h)
  [add32Word (h.getD 0 0) v.a, add32Word (h.getD 1 0) v.b, add32Word (h.getD 2 0) v.c,
    add32Word (h.getD 3 0) v.d, add32Word (h.getD 4 0) v.e, add32Word (h.getD 5 0) v.f,
    add32Word (h.getD 6 0) v.g, add32Word (h.getD 7 0) v.hh]
private theorem drop_take_four (l : List Nat) (k : Nat) (hk : k + 4 ≤ l.length) :
    (l.drop k).take 4 = [l.getD k 0, l.getD (k + 1) 0, l.getD (k + 2) 0, l.getD (k + 3) 0] := by
  induction k generalizing l with
  | zero =>
    match l, hk with
    | _ :: _ :: _ :: _ :: _, _ => rfl
  | succ k ih =>
    match l, hk with
    | x :: l', hk =>
      have e := ih l' (by simp only [List.length_cons] at hk; omega)
      simpa only [List.drop_succ_cons, List.getD_cons_succ, Nat.add_right_comm k 1] using e
private theorem bufWord_eq (buf : Array Nat) (i : Nat) (hi : 4 * i + 4 ≤ buf.size) :
    bufWord buf i = ofBytes ((buf.toList.drop (4 * i)).take 4) := by
  rw [drop_take_four _ _ (by simpa only [Array.length_toList] using hi)]
  simp only [bufWord, ofBytes, List.foldl, getD_toList]
private theorem pushWords_toList (buf acc : Array Nat) (l : List Nat) :
    (l.foldl (fun a i => a.push (bufWord buf i)) acc).toList = acc.toList ++ l.map (bufWord buf) := by
  induction l generalizing acc with
  | nil => simp
  | cons i l ih =>
    simp only [List.foldl_cons, ih, Array.toList_push, List.map_cons, List.append_assoc,
      List.singleton_append]
private theorem scheduleBuf_eq (buf : Array Nat) (hs : buf.size = 64) :
    scheduleBuf buf = scheduleArray buf.toList := by
  have hw : (List.range 16).foldl (fun a i => a.push (bufWord buf i)) (Array.mkEmpty 64) =
      (initialWords 16 buf.toList).toArray := by
    apply Array.toList_inj.mp
    rw [pushWords_toList, initialWords_eq]
    have he : (Array.mkEmpty 64 : Array Nat).toList = [] := rfl
    simp only [he, List.nil_append]
    apply List.map_congr_left
    intro i hi
    rw [List.mem_range] at hi
    exact bufWord_eq buf i (by omega)
  simp only [scheduleBuf, scheduleArray, hw]
private theorem blockBuf_eq (h : List Nat) (buf : Array Nat) (hs : buf.size = 64) :
    blockBuf h buf = shaBlock h buf.toList := by
  rw [← blockWork_eq]
  unfold blockBuf blockWork
  rw [scheduleBuf_eq buf hs]
  generalize (List.range 64).foldl (roundWork (scheduleArray buf.toList)) (Work.ofList h) = v
  simp only [Work.toList, List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.map_cons, List.map_nil, List.getD_cons_zero, List.getD_cons_succ]
end Solidity.Hashes.ShaRounds

namespace Solidity.Hashes.ShaStream

structure State where
  h : List Nat
  pendingRev : List Nat
  count : Nat

def start (h : List Nat) : State := ⟨h, [], 0⟩
@[inline] def push (s : State) (byte : Nat) : State :=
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
  | nil => cases s; rfl
  | cons b xs ih =>
    have hn : s.count ≠ 63 := by
      simp only [List.length_cons] at bound
      omega
    have ht : (push s b).count + xs.length < 64 := by
      simpa only [push, if_neg hn, List.length_cons, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using bound
    rw [List.foldl_cons, ih (push s b) ht]
    simp only [push, if_neg hn, List.reverse_cons, List.append_assoc,
      List.singleton_append, List.length_cons, Nat.add_assoc, Nat.add_comm 1 xs.length]
private theorem fold_block (xs h : List Nat) (len : xs.length = 64) :
    xs.foldl push (start h) = start (shaBlock h xs) := by
  have hd : (xs.drop 63).length = 1 := by simp only [List.length_drop, len]
  obtain ⟨b, hb⟩ := List.length_eq_one_iff.mp hd
  have hp : (xs.take 63).length = 63 := List.length_take_of_le (by omega)
  have he : xs.take 63 ++ [b] = xs := by
    simpa only [hb] using List.take_append_drop 63 xs
  have hr : (b :: (xs.take 63).reverse).reverse = xs := by simpa only [List.reverse_cons, List.reverse_reverse] using he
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
    have hd : data = [] := List.eq_nil_of_length_eq_zero (by simpa only [Nat.zero_mul] using len)
    simp [hd, blocks, start]
  | succ k ih =>
    have hn : ¬ data.isEmpty := by
      simp only [List.isEmpty_iff_length_eq_zero]
      omega
    have ht : (data.take 64).length = 64 := List.length_take_of_le (by
      rw [len, Nat.succ_mul]; exact Nat.le_add_left _ _)
    have hd : (data.drop 64).length = k * 64 := by
      simp only [List.length_drop, len, Nat.succ_mul, Nat.add_sub_cancel]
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
    simp only [pad, beBytes, Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_cons, List.length_nil,
      List.length_replicate, List.length_map, List.length_reverse, List.length_range]
    have hr : msg.length % 64 ≤ 119 :=
      Nat.le_trans (Nat.le_of_lt (Nat.mod_lt _ (by decide))) (by decide)
    have hz : (msg.length + (119 - msg.length % 64) % 64) % 64 = 119 % 64 := by
      rw [Nat.add_mod_mod, ← Nat.mod_add_mod, Nat.add_sub_of_le hr]
    rw [Nat.add_right_comm msg.length 1 ((119 - msg.length % 64) % 64)]
    change ((msg.length + (119 - msg.length % 64) % 64) + 9) % 64 = 0
    rw [← Nat.mod_add_mod (msg.length + (119 - msg.length % 64) % 64) 64 9, hz]
  simpa only [hm, Nat.zero_add] using (Nat.mod_add_div' (pad false msg).length 64).symm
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
namespace Solidity.Hashes.ShaBuf
/-! The same stream over a fixed 64-slot buffer updated in place: no list cell per byte and
no reversal per block. `toState` maps it onto `ShaStream.State`, step for step. -/
structure Raw where
  h : List Nat
  buf : Array Nat
  count : Nat
def Raw.toState (r : Raw) : ShaStream.State := ⟨r.h, (r.buf.toList.take r.count).reverse, r.count⟩
def Good (r : Raw) : Prop := r.buf.size = 64 ∧ r.count < 64
abbrev Buf := { r : Raw // Good r }
@[inline] def pushRaw (r : Raw) (byte : Nat) : Raw :=
  let buf := r.buf.set! r.count byte
  if r.count = 63 then ⟨ShaRounds.blockBuf r.h buf, buf, 0⟩ else ⟨r.h, buf, r.count + 1⟩
private theorem pushRaw_good (r : Raw) (byte : Nat) (g : Good r) : Good (pushRaw r byte) := by
  obtain ⟨hs, hc⟩ := g
  unfold pushRaw
  by_cases h63 : r.count = 63
  · simp only [h63, ↓reduceIte, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, Good]
    exact ⟨hs, by decide⟩
  · simp only [h63, ↓reduceIte, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, Good]
    exact ⟨hs, by omega⟩
@[inline] def push (b : Buf) (byte : Nat) : Buf := ⟨pushRaw b.1 byte, pushRaw_good b.1 byte b.2⟩
def start : Buf := ⟨⟨shaH0, Array.replicate 64 0, 0⟩, by simp [Good]⟩
def finish (n : Nat) (b : Buf) : List Nat := ShaStream.finish n b.1.toState
private theorem take_set_succ (l : List Nat) (i x : Nat) (h : i < l.length) :
    (l.set i x).take (i + 1) = l.take i ++ [x] := by
  induction l generalizing i with
  | nil => simp at h
  | cons a l ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.set_cons_succ, List.take_succ_cons, List.cons_append]
      rw [ih i (by simpa using h)]
theorem push_toState (b : Buf) (byte : Nat) :
    (push b byte).1.toState = ShaStream.push b.1.toState byte := by
  obtain ⟨⟨h, buf, c⟩, hs, hc⟩ := b
  simp only at hs hc
  have hl : buf.toList.length = 64 := by simpa using hs
  have hset := take_set_succ buf.toList c byte (by omega)
  by_cases h63 : c = 63
  · subst h63
    have hall : (buf.toList.set 63 byte).take 64 = buf.toList.set 63 byte :=
      List.take_of_length_le (by simp [hl])
    simp only [push, pushRaw, Raw.toState, ShaStream.push, ShaStream.start, ↓reduceIte,
      Array.set!_eq_setIfInBounds]
    rw [ShaRounds.blockBuf_eq _ _ (by simp only [Array.size_setIfInBounds, hs])]
    simp only [Array.toList_setIfInBounds, List.take_zero, List.reverse_nil]
    rw [← hall, hset, List.reverse_cons, List.reverse_reverse]
  · simp only [push, pushRaw, Raw.toState, ShaStream.push, h63, ↓reduceIte,
      Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds, hset, List.reverse_append,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append]
theorem fold_toState (msg : List Nat) (b : Buf) :
    (msg.foldl push b).1.toState = msg.foldl ShaStream.push b.1.toState := by
  induction msg generalizing b with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons, ih, push_toState]
theorem finish_fold (msg : List Nat) : finish msg.length (msg.foldl push start) = sha256 msg := by
  simp only [finish, fold_toState]
  exact ShaStream.finish_fold msg
end Solidity.Hashes.ShaBuf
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
private def forgetTask : Task → Task := ActiveMembership.normalizeTask
private theorem step_forget_active (env : Environment) (fuel : Nat) (t : Task) :
    step env fuel (forgetTask t) = step env fuel t := by
  apply Eq.trans _ (ActiveMembership.step_erase env fuel t)
  cases t with | mk ps ls active e =>
    unfold forgetTask ActiveMembership.normalizeTask
    generalize he : erase e = erased
    cases erased <;> rfl
private theorem derive_forget_active (env : Environment) (fuel : Nat) (t : Task) :
    derive env fuel (forgetTask t) = derive env fuel t := by
  cases fuel <;> simp only [derive, step_forget_active]
open ActiveMembership in
private theorem derive_eq_of_active_membership (env : Environment) :
    ∀ fuel a b, TaskRel a b → derive env fuel a = derive env fuel b := by
  intro fuel
  induction fuel with
  | zero => intro a b h; rfl
  | succ fuel ih =>
    intro a b h
    have related := step_simulation env fuel h
    cases ha : step env fuel a with
    | error ea =>
      cases hb : step env fuel b with
      | error eb =>
        have same : ea = eb := by simpa [ResultRel, ha, hb] using related
        cases same
        simp [derive, ha, hb, bind, Except.bind]
      | ok pair => simp [ResultRel, ha, hb] at related
    | ok pa =>
      cases hb : step env fuel b with
      | error eb => simp [ResultRel, ha, hb] at related
      | ok pb =>
        have payload : PayloadRel pa pb := by simpa [ResultRel, ha, hb] using related
        rcases pa with ⟨la, as⟩
        rcases pb with ⟨lb, bs⟩
        rcases payload with ⟨labels, children⟩
        have outputs := pointwise_map_eq children (derive env fuel) (derive env fuel)
          (fun x y hxy => ih x y hxy)
        cases labels
        simp only [derive, ha, hb, bind, Except.bind, outputs]
open ActiveMembership in
private theorem count_eq_of_active_membership
    (env : Environment) (fuel : Nat) (a b : Task)
    (h : TaskRel (forgetTask a) (forgetTask b)) :
    (derive env fuel a).map (fun tree => (EncodingV2.treeBytes tree).map List.length) =
      (derive env fuel b).map (fun tree => (EncodingV2.treeBytes tree).map List.length) :=
  congrArg (fun result : Except Error Tree =>
    result.map (fun tree => (EncodingV2.treeBytes tree).map List.length))
    ((derive_forget_active env fuel a).symm.trans
      ((derive_eq_of_active_membership env fuel (forgetTask a) (forgetTask b) h).trans
        (derive_forget_active env fuel b)))
theorem propResult_mono (env : Environment) (fuel : Nat) :
    ∀ larger ty result, fuel ≤ larger →
      propResult env fuel ty = .ok result → propResult env larger ty = .ok result := by
  induction fuel with
  | zero =>
    intro larger ty result hle h
    cases h
  | succ fuel ih =>
    intro larger ty result hle h
    cases larger with
    | zero => omega
    | succ larger =>
      have hleSmall : fuel ≤ larger := Nat.le_of_succ_le_succ hle
      rw [propResult] at h ⊢
      cases hw : Kernel.whnf env {} ty with
      | error err => rw [hw] at h; cases h
      | ok value =>
        rw [hw] at h
        cases value
        all_goals try exact h
        case forallE name domain body info => exact ih larger body result hleSmall h
        case sort level => cases level <;> exact h
private theorem bind_success_mono
    {ε α β : Type} {x y : Except ε α}
    {f g : α → Except ε β} {b : β}
    (hx : ∀ a, x = .ok a → y = .ok a)
    (hf : ∀ a, f a = .ok b → g a = .ok b)
    (h : x.bind f = .ok b) : y.bind g = .ok b := by
  cases x with
  | error err => cases h
  | ok a =>
    have hy := hx a rfl
    rw [hy]
    exact hf a h
theorem step_mono (env : Environment) (fuel larger : Nat) (task : Task)
    (result : Label × List Task) (hle : fuel ≤ larger)
    (h : step env fuel task = .ok result) : step env larger task = .ok result := by
  unfold step at h ⊢
  refine bind_success_mono
    (x := raw task.params task.locals.length (erase task.expression))
    (y := raw task.params task.locals.length (erase task.expression))
    (fun _ hx => hx) ?_ h
  intro rawValue h
  refine bind_success_mono
    (x := inferred env task) (y := inferred env task)
    (fun _ hx => hx) ?_ h
  intro ty h
  exact bind_success_mono
    (x := propResult env fuel ty) (y := propResult env larger ty)
    (fun family hp => propResult_mono env fuel larger ty family hle hp)
    (fun _ hk => hk) h
theorem collect_mono (f g : Task → Except Error Tree)
    (hm : ∀ task tree, f task = .ok tree → g task = .ok tree) :
    ∀ (tasks : List Task) (trees : List Tree), collect (tasks.map f) = .ok trees →
      collect (tasks.map g) = .ok trees := by
  intro tasks
  induction tasks with
  | nil => exact fun _ h => h
  | cons task tasks ih =>
    intro trees h
    cases hf : f task with
    | error err => simp [collect, hf] at h
    | ok tree =>
      have hg := hm task tree hf
      simp only [List.map_cons, hf, hg, collect] at h ⊢
      exact bind_success_mono
        (x := collect (tasks.map f)) (y := collect (tasks.map g))
        (f := fun rest => .ok (tree :: rest))
        (g := fun rest => .ok (tree :: rest))
        (fun rest hr => ih rest hr) (fun _ hx => hx) h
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
      simp only [derive] at h ⊢
      refine bind_success_mono
        (x := step env fuel task) (y := step env larger task)
        (fun pair hs => step_mono env fuel larger task pair hleSmall hs) ?_ h
      rintro ⟨lab, tasks⟩ h
      exact bind_success_mono
        (x := collect (tasks.map (derive env fuel)))
        (y := collect (tasks.map (derive env larger)))
        (fun trees hc => collect_mono (derive env fuel) (derive env larger)
          (fun task tree ht => ih larger task tree hleSmall ht) tasks trees hc)
        (fun _ hx => hx) h
/-! The cache is only an optimization. Every entry carries a proof equating it to
`derive`; a hash selects candidates, and `sameTask` must produce an equality proof
before a result is reused. Unsupported equality cases merely miss the cache. -/
def sameLevel : (a b : Level) → Option (PLift (a = b))
  | .zero, .zero => some ⟨rfl⟩
  | .succ a, .succ b =>
    (sameLevel a b).bind fun ⟨h⟩ =>
    some ⟨congrArg Level.succ h⟩
  | .max a b, .max c d =>
    (sameLevel a c).bind fun ⟨h⟩ =>
    (sameLevel b d).bind fun ⟨k⟩ =>
    some ⟨congr (congrArg Level.max h) k⟩
  | .imax a b, .imax c d =>
    (sameLevel a c).bind fun ⟨h⟩ =>
    (sameLevel b d).bind fun ⟨k⟩ =>
    some ⟨congr (congrArg Level.imax h) k⟩
  | .param a, .param b => if h : a = b then some ⟨congrArg Level.param h⟩ else none
  | _, _ => none
def sameLevels : (a b : List Level) → Option (PLift (a = b))
  | [], [] => some ⟨rfl⟩
  | a :: as, b :: bs =>
    (sameLevel a b).bind fun ⟨h⟩ =>
    (sameLevels as bs).bind fun ⟨k⟩ =>
    some ⟨congr (congrArg List.cons h) k⟩
  | _, _ => none
def sameBinder : (a b : BinderInfo) → Option (PLift (a = b))
  | .default, .default | .implicit, .implicit | .strictImplicit, .strictImplicit
    | .instImplicit, .instImplicit => some ⟨rfl⟩
  | _, _ => none
def sameLiteral : (a b : Literal) → Option (PLift (a = b))
  | .natVal a, .natVal b => if h : a = b then some ⟨congrArg Literal.natVal h⟩ else none
  | .strVal a, .strVal b => if h : a = b then some ⟨congrArg Literal.strVal h⟩ else none
  | _, _ => none
@[inline] private def recursiveLeaves : RecursiveComparator.Leaves :=
  ⟨sameLevel, sameLevels, sameBinder, sameLiteral⟩
def sameExpr (a b : Expr) : Option (PLift (a = b)) :=
  RecursiveComparator.layer recursiveLeaves a b (fun x y _ => sameExpr x y)
termination_by sizeOf b
decreasing_by exact RecursiveComparator.child_size ‹_›
private theorem recursive_unfolds : RecursiveComparator.Unfolds recursiveLeaves sameExpr := by
  intro a b
  symm
  rw [sameExpr]
private def selfExprSupport (e : Expr) : Bool :=
  RecursiveComparator.selfSupport recursiveLeaves e
private theorem selfExprSupport_eq (e : Expr) :
    selfExprSupport e = (sameExpr e e).isSome :=
  RecursiveComparator.selfSupport_eq recursiveLeaves sameExpr recursive_unfolds e
private def recursiveSameExpr (a b : Expr) (self : (sameExpr b b).isSome = true) :
    { r // r = sameExpr a b } :=
  RecursiveComparator.recursive recursiveLeaves sameExpr recursive_unfolds b a self
open Solidity.Goals.GoalPinSpecV2
def sameLocal : (a b : Local) → Option (PLift (a = b))
  | ⟨t, i⟩, ⟨u, j⟩ =>
    (sameExpr t u).bind fun ⟨ht⟩ =>
    (sameBinder i j).bind fun ⟨hi⟩ =>
    some ⟨congr (congrArg Local.mk ht) hi⟩
def sameLocals : (a b : List Local) → Option (PLift (a = b))
  | [], [] => some ⟨rfl⟩
  | a :: as, b :: bs =>
    (sameLocal a b).bind fun ⟨ha⟩ =>
    (sameLocals as bs).bind fun ⟨ht⟩ =>
    some ⟨congr (congrArg List.cons ha) ht⟩
  | _, _ => none
private def selfLocalsSupport : List Local → Bool
  | [] => true
  | ⟨t, _⟩ :: rest => selfExprSupport t && selfLocalsSupport rest
private theorem selfLocalsSupport_eq (locals : List Local) :
    selfLocalsSupport locals = (sameLocals locals locals).isSome := by
  induction locals with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨t, i⟩
    simp only [selfLocalsSupport, selfExprSupport_eq, ih, sameLocals, sameLocal]
    cases sameExpr t t <;> cases sameLocals rest rest <;> cases i <;> rfl
section
open RecursiveComparator
private theorem recursiveLocal_exact (a b : Local) :
    localCmp sameExpr sameBinder a b = sameLocal a b := by
  cases a; cases b; rfl
private theorem recursiveList_exact (a b : List Local) :
    listCmp (localCmp sameExpr sameBinder) a b = sameLocals a b := by
  induction b generalizing a with
  | nil => cases a <;> rfl
  | cons b bs ih =>
    cases a with
    | nil => rfl
    | cons a as =>
      change ((localCmp sameExpr sameBinder a b).bind fun hh =>
        (listCmp (localCmp sameExpr sameBinder) as bs).bind fun ht =>
          some (⟨congr (congrArg List.cons hh.down) ht.down⟩ : PLift ((a :: as) = (b :: bs)))) =
        ((sameLocal a b).bind fun hh => (sameLocals as bs).bind fun ht =>
          some (⟨congr (congrArg List.cons hh.down) ht.down⟩ : PLift ((a :: as) = (b :: bs))))
      rw [recursiveLocal_exact, ih]
private def recursiveSameLocals (a b : List Local) (self : (sameLocals b b).isSome = true) :
    { r // r = sameLocals a b } :=
  let localFast : ∀ x y : Local, (localCmp sameExpr sameBinder y y).isSome = true →
      { r // r = localCmp sameExpr sameBinder x y } :=
    fastLocal sameExpr sameBinder recursiveSameExpr
  let out : { r // r = listCmp (localCmp sameExpr sameBinder) a b } :=
    fastList (localCmp sameExpr sameBinder) localFast b a (by rw [recursiveList_exact]; exact self)
  ⟨out.val, out.property.trans (recursiveList_exact a b)⟩
end
def sameTask : (a b : Task) → Option (PLift (a = b))
  | ⟨ps, ls, active, e⟩, ⟨qs, ms, running, f⟩ => do
    if hp : ps = qs then
      if ha : active = running then
        let ⟨hl⟩ ← sameLocals ls ms
        let ⟨he⟩ ← sameExpr e f
        pure ⟨congr (congr (congr (congrArg Task.mk hp) hl) ha) he⟩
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
/-- Shared left-to-right traversal retains the exact reference collect certificate. -/
private def collectCertified [Monad m] (env : Environment) (fuel : Nat)
    (visit : (task : Task) → m (Certified env fuel task)) (tasks : List Task) :
    m { output : Except Error (List Tree) //
      collect (tasks.map (derive env fuel)) = output } :=
  match tasks with
  | [] => pure ⟨.ok [], rfl⟩
  | t :: ts =>
    (visit t) >>= fun a =>
    match ha : a.val with
    | .error err =>
      pure ⟨.error err, by
        exact congrArg (fun x => collect (x :: ts.map (derive env fuel)))
          (a.property.trans ha)⟩
    | .ok tree =>
      (collectCertified env fuel visit ts) >>= fun b =>
      pure ⟨b.val.map (tree :: ·), by
        exact (congrArg (fun x => collect (x :: ts.map (derive env fuel)))
          (a.property.trans ha)).trans
          (congrArg (Except.map (tree :: ·)) b.property)⟩
private def deriveCached {σ : Type} (env : Environment)
    (readCache : σ → Cache env) (writeCache : Cache env → σ → σ)
    (nextStep : (fuel : Nat) → (task : Task) → StateM σ
      { r : Except Error (Label × List Task) // step env fuel task = r }) :
    (fuel : Nat) → (task : Task) → StateM σ (Certified env fuel task)
  | 0, task => pure ⟨.error .resource, rfl⟩
  | fuel + 1, task => get >>= fun state => do
    if let some value := lookup env (fuel + 1) task (readCache state) then return value
    let next ← nextStep fuel task
    let value ← match h : next.val with
      | .error err => pure ⟨.error err, by rw [derive, next.property.trans h]; rfl⟩
      | .ok (lab, tasks) => do
        let output ← collectCertified env fuel (deriveCached env readCache writeCache nextStep fuel) tasks
        let result := output.val.map (fun trees => Tree.node lab trees)
        pure ⟨result, by
          rw [derive, next.property.trans h]
          exact congrArg (Except.map (Tree.node lab)) output.property⟩
    modify fun state => writeCache (save env (fuel + 1) task value (readCache state)) state
    return value
def deriveMemo (env : Environment) : (fuel : Nat) → (task : Task) →
    StateM (Cache env) (Certified env fuel task) :=
  deriveCached env id (fun cache _ => cache) (fun fuel task => pure ⟨step env fuel task, rfl⟩)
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
  key : List Local × Expr
  result : Except Error Expr
  proof : inferClosed env (close key.1 key.2) = result
private abbrev InferCache (env : Environment) := Std.HashMap UInt64 (List (InferEntry env))
private def findInference (env : Environment) (key : Expr) :
    List (InferEntry env) → Option { r : Except Error Expr // inferClosed env key = r }
  | [] => none
  | entry :: rest =>
    match sameExpr key (close entry.key.1 entry.key.2) with
    | none => findInference env key rest
    | some ⟨h⟩ => some ⟨entry.result, by cases h; exact entry.proof⟩
private def inferenceOracle (env : Environment) (cache : InferCache env) (task : Task) :
    { r : Except Error Expr // inferred env task = r } :=
  let key := close task.locals (erase task.expression)
  match findInference env key (cache.getD (hash key) []) with
  | some value => ⟨value.val, value.property⟩
  | none => ⟨inferClosed env key, rfl⟩
private structure QueryState (env : Environment) where
  trees : Cache env := {}
  types : InferCache env := {}
  typeCount : Nat := 0
private theorem inferenceLeaf_eq (e : Expr) :
    (let x := e.consumeMData; x.isBVar || x.isSort || x.isLit) =
      (let x := erase e; x.isBVar || x.isSort || x.isLit) := by
  induction e <;> first | rfl | assumption
private def rememberInference (env : Environment) (task : Task) :
    StateM (QueryState env) { r : Except Error Expr // inferred env task = r } := do
  let state ← get
  if state.typeCount ≥ 65536 ∨ (!task.locals.isEmpty && (let e := task.expression.consumeMData; e.isBVar || e.isSort || e.isLit)) then
    return inferenceOracle env state.types task
  let input := (task.locals, erase task.expression)
  let key := close input.1 input.2
  match findInference env key (state.types.getD (hash key) []) with
  | some value => return ⟨value.val, value.property⟩
  | none =>
    let entry : InferEntry env := ⟨input, inferClosed env key, rfl⟩
    modify fun state => ⟨state.trees, state.types.insert (hash key) (entry :: state.types.getD (hash key) []), state.typeCount + 1⟩
    return ⟨entry.result, rfl⟩
private abbrev LabelMaker := Nat → List Lean.Name → List Nat → List Solidity.Goals.GoalPinSpec.Canonical → Except Error Label
private def foldedWithLabel
    (mkLabel : LabelMaker)
    (t : Task) (ci : ConstantInfo) (args : List Task) : Except Error (Label × List Task) :=
  (raw ci.levelParams 0 ci.type).bind fun ty =>
  let next := if t.active.contains ci.name then [] else [template t ci ci.type]
  (mkLabel 1 (ci.name :: ci.levelParams) [ci.levelParams.length] [ty]).bind fun lab => pure (lab, args ++ next)
private def stepWithInferenceCore (initial : Except Error Expr) (inferFn : Task → Except Error Expr)
    (mkLabel : LabelMaker) (env : Environment) (fuel : Nat) (t : Task) (e : Expr) : Except Error (Label × List Task) := do
  let ty ← initial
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
          return (← mkLabel 4 (n :: d.levelParams) [d.levelParams.length] [dt, dv], args)
        let body := Expr.beta (d.value.instantiateLevelParams d.levelParams levels) e.getAppArgs
        let next := { t with active := n :: t.active, expression := body }
        return (← mkLabel 2 (n :: d.levelParams) [d.levelParams.length] [dt, dv], args ++ [template next ci d.type, template next ci d.value, next])
      else
        return ← foldedWithLabel mkLabel t ci args
    | .inductInfo d =>
      if family then
        let dt ← raw d.levelParams 0 d.type
        if t.active.contains n then
          return (← mkLabel 4 (n :: d.levelParams) [d.numParams, d.numIndices] [dt], args)
        let (ctors, fields) ← signatureNames env d
        let projections := fields.zipIdx.filterMap fun (name, i) => if i % 2 == 1 then some name else none
        let names := ctors ++ projections
        let next := { t with active := n :: t.active }
        let sigs ← names.mapM (signature env next d levels e.getAppArgs.toList)
        return (← mkLabel 3 (n :: d.levelParams ++ d.all ++ ctors ++ fields ++ sigs.flatMap (·.params))
          ([d.levelParams.length, d.all.length, ctors.length, fields.length,
           d.numParams, d.numIndices] ++ sigs.map (·.params.length) ++
            sigs.map (·.requestedIndices.length))
          (dt :: sigs.map (·.source) ++ sigs.flatMap (·.requestedIndices)),
          args ++ [template next ci d.type] ++ sigs.flatMap (fun s => [s.original, s.instantiated]))
      else
        return ← foldedWithLabel mkLabel t ci args
    | _ => return ← foldedWithLabel mkLabel t ci args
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
    return (← mkLabel 0 [] [] [], children)
private def queryStep (env : Environment) (fuel : Nat) (task : Task) :
    StateM (QueryState env)
      { r : Except Error (Label × List Task) // step env fuel task = r } := do
  let erased := erase task.expression
  match hr : raw task.params task.locals.length erased with
  | .error _ => return ⟨step env fuel task, rfl⟩
  | .ok source =>
    let initial ← rememberInference env task
    let state ← get
    let oracle := fun t => (inferenceOracle env state.types t).val
    let mkLabel : LabelMaker :=
      fun tag names numbers extras => .ok ⟨tag, task.params ++ names,
        task.params.length :: task.locals.length :: numbers, source :: extras⟩
    return ⟨stepWithInferenceCore initial.val oracle mkLabel env fuel task erased, by
      have hLabel : mkLabel = (fun tag names numbers extras => label task tag names numbers extras) := by
        funext tag names numbers extras
        rw [label, hr]
        rfl
      have hOracle : oracle = inferred env :=
        funext fun t => (inferenceOracle env state.types t).property.symm
      have hCore : step env fuel task = (do
          let _ ← raw task.params task.locals.length (erase task.expression)
          stepWithInferenceCore (inferred env task) (inferred env)
            (fun tag names numbers extras => label task tag names numbers extras) env fuel task
            (erase task.expression)) := rfl
      rw [hCore, hr]
      simp only [erased, bind, Except.bind, ← initial.property, hOracle, hLabel]⟩
private def deriveQueries (env : Environment) : (fuel : Nat) → (task : Task) →
    StateM (QueryState env) (Certified env fuel task) :=
  deriveCached env (·.trees) (fun cache state => { state with trees := cache }) (queryStep env)
private def recomputeQueries (env : Environment) (fuel : Nat) (name : Lean.Name) :
    Except Error Tree := do
  let (label, task) ← root env name
  let certified := ((deriveQueries env fuel task).run {}).1
  let body ← certified.val
  pure (.node label [body])
@[csimp] private theorem recompute_eq_queries : recompute = recomputeQueries := by
  funext env fuel name
  cases h : root env name with
  | error err => simp only [recompute, recomputeQueries, h, bind, Except.bind]
  | ok pair =>
    rcases pair with ⟨lab, task⟩
    have same : ((deriveQueries env fuel task).run {}).1.val =
        ((deriveMemo env fuel task).run {}).1.val :=
      ((deriveQueries env fuel task).run {}).1.property.symm.trans
        ((deriveMemo env fuel task).run {}).1.property
    simp only [recompute, recomputeQueries, h, bind, Except.bind, same]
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
      simpa only [derive, h, bind, Except.bind] using (Derives.failed h)
    | ok pair =>
      rcases pair with ⟨lab, tasks⟩
      have children : DerivesList env fuel tasks (tasks.map (derive env fuel)) := by
        clear h
        induction tasks with
        | nil => exact .nil
        | cons t ts hts => exact .cons (ih t) hts
      cases hc : collect (tasks.map (derive env fuel)) with
      | error err =>
        simpa only [derive, h, hc, Except.bind, bind, Pure.pure, Except.pure] using
          (Derives.childFailed h children hc)
      | ok trees =>
        simpa only [derive, h, hc, Except.bind, bind, Pure.pure, Except.pure] using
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
    | failed hs => simp only [derive, hs, bind, Except.bind]
    | node hs children hc =>
      have he := list_complete children
      simp only [derive, hs, he, hc, Except.bind, bind, Pure.pure, Except.pure]
    | childFailed hs children hc =>
      have he := list_complete children
      simp only [derive, hs, he, hc, Except.bind, bind]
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
      simpa only [Except.map, recompute, bind, Except.bind, h, memoEq,
        Pure.pure, Except.pure] using he.symm
    · rintro ⟨body, hd, he⟩
      have eq := derive_complete env fuel hd
      simpa only [recompute, bind, Except.bind, h, memoEq, eq, Pure.pure,
        Except.pure, Except.map] using he.symm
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
namespace CountStreamV2
open Solidity.Goals.GoalPinSpec
/-! Count-first execution with no retained Tree/Plan/Label cache. -/
private theorem utf8Size_eq (s : String) :
    s.toUTF8.data.size = s.utf8ByteSize := String.size_toUTF8 s
private def numberLength (n : Nat) : Nat := (toString n).utf8ByteSize + 1
private theorem numberLength_eq (n : Nat) :
    numberLength n = (Encoding.number n).length := by
  simp only [numberLength, Encoding.number, List.length_append, List.length_map,
    Array.length_toList, utf8Size_eq, List.length_cons, List.length_nil]
private def bytesLength (s : String) : Nat :=
  numberLength s.utf8ByteSize + s.utf8ByteSize
private theorem bytesLength_eq (s : String) :
    bytesLength s = (Encoding.bytes s).length := by
  simp only [bytesLength, Encoding.bytes, List.length_append, List.length_map,
    Array.length_toList, utf8Size_eq, ← numberLength_eq]
private def nameLength : Lean.Name → Nat
  | .anonymous => 1
  | .str p s => 1 + nameLength p + bytesLength s
  | .num p n => 1 + nameLength p + numberLength n
private theorem nameLength_eq (n : Lean.Name) :
    nameLength n = (Encoding.name n).length := by
  induction n <;>
    simp_all only [nameLength, Encoding.name, List.length_cons, List.length_nil, Nat.zero_add,
      bytesLength_eq, Nat.add_comm, Nat.add_left_comm, List.cons_append, List.nil_append,
      List.length_append, numberLength_eq, Nat.add_assoc]
private def headerLength (lab : Label) : Option Nat :=
  (EncodingV2.labelBytes lab).map fun bs => (Encoding.number bs.length).length + bs.length
private def termLength (depth : Nat) : Canonical → Option Nat
  | .bvar i => if i < depth then some (1 + (numberLength i)) else none
  | .sort u => (Streaming.levelLength nameLength u).map (fun n => 1 + n)
  | .const n us => (Streaming.levelsLength nameLength us).map (fun k => 1 + (nameLength n) + k)
  | .app f a => (termLength depth f).bind fun nf => (termLength depth a).bind fun na => some (1 + nf + na)
  | .lam t b _ => (termLength depth t).bind fun nt => (termLength (depth+1) b).bind fun nb => some (2 + nt + nb)
  | .forallE t b _ => (termLength depth t).bind fun nt => (termLength (depth+1) b).bind fun nb => some (2 + nt + nb)
  | .letE t v b _ => (termLength depth t).bind fun nt => (termLength depth v).bind fun nv =>
      (termLength (depth+1) b).bind fun nb => some (2 + nt + nv + nb)
  | .natLit n => some (1 + (numberLength n))
  | .strLit s => some (1 + (bytesLength s))
  | .proj n i e => (termLength depth e).map
      (fun k => 1 + (nameLength n) + (numberLength i) + k)
  | .unfolded e spine b => (termLength depth e).bind fun ne => (termLength depth spine).bind fun ns =>
      (termLength depth b).bind fun nb => some (1 + ne + ns + nb)
private theorem termLength_eq (e : Canonical) (depth : Nat) :
    termLength depth e = (Encoding.term depth e).map List.length := by
  induction e generalizing depth
  case bvar i =>
    by_cases h : i < depth <;>
      simp only [termLength, Encoding.term, h, ↓reduceIte, numberLength_eq, Option.map_some, Option.map_none,
      List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
  case natLit n =>
    simp only [termLength, Encoding.term, Option.map_some, numberLength_eq, List.length_append, List.length_cons, List.length_nil]
  case strLit str =>
    simp only [termLength, Encoding.term, Option.map_some, bytesLength_eq, List.length_append, List.length_cons, List.length_nil]
  all_goals
    simp only [termLength, Streaming.levelLength_eq nameLength nameLength_eq,
      Streaming.levelsLength_eq nameLength nameLength_eq, Encoding.term, numberLength_eq, nameLength_eq, *,
      Option.bind_eq_bind, Option.pure_def, Option.bind_map, Option.map_bind, Option.map_map,
      Option.map_some, Function.comp_def, List.length_append, List.length_cons,
      List.length_nil, Nat.zero_add] <;> exact Option.map_eq_bind
private def framedLength (size : α → Option Nat) : List α → Option Nat
  | [] => some 1
  | a :: rest => (size a).bind fun n =>
      (framedLength size rest).bind fun tail =>
        some (1 + (numberLength n) + n + tail)
private theorem framedLength_eq (encode : α → Option (List Nat))
    (size : α → Option Nat) (correct : ∀ a, size a = (encode a).map List.length)
    (xs : List α) : framedLength size xs =
      (EncodingV2.listOf encode xs).map List.length := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    rw [framedLength, correct a, ih, EncodingV2.listOf]; cases encode a <;> cases EncodingV2.listOf encode rest
    case some.some =>
      simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some,
        numberLength_eq, List.length_append, List.length_cons, List.length_nil, Nat.add_assoc, Nat.zero_add]
    all_goals rfl
private def labelLength (lab : Label) : Option Nat :=
  (framedLength (fun n => some (nameLength n)) lab.names).bind fun names =>
  (framedLength (fun n => some (numberLength n)) lab.numbers).bind fun numbers =>
  (framedLength (termLength ((lab.numbers[1]?).getD 0)) lab.rawSyntax).bind fun terms =>
  some ((numberLength lab.tag) + names + numbers + terms)
private theorem labelLength_eq (lab : Label) :
    labelLength lab = (EncodingV2.labelBytes lab).map List.length := by
  have names := framedLength_eq (fun n => some (Encoding.name n))
    (fun n => some (Encoding.name n).length) (by intro n; rfl) lab.names
  have numbers := framedLength_eq (fun n => some (Encoding.number n))
    (fun n => some (Encoding.number n).length) (by intro n; rfl) lab.numbers
  have terms := framedLength_eq (Encoding.term ((lab.numbers[1]?).getD 0))
    (termLength ((lab.numbers[1]?).getD 0)) (fun e => termLength_eq e _) lab.rawSyntax
  simp only [labelLength, nameLength_eq, numberLength_eq, names, numbers, terms]
  simp only [EncodingV2.labelBytes, Option.bind_eq_bind, Option.pure_def,
    Option.map_eq_bind, Option.bind_assoc, Option.bind_some, Function.comp_def,
    List.length_append, Nat.add_assoc]
private def headerLengthFast (lab : Label) : Option Nat :=
  (labelLength lab).map fun n => (numberLength n) + n
private theorem headerLengthFast_eq (lab : Label) :
    headerLengthFast lab = (EncodingV2.labelBytes lab).map
      (fun bs => (Encoding.number bs.length).length + bs.length) := by
  simp only [headerLengthFast, numberLength_eq, labelLength_eq, Option.map_map, Function.comp_def]
@[csimp] private theorem headerLength_eq_fast : headerLength = headerLengthFast := by
  funext lab
  exact Eq.symm (headerLengthFast_eq lab)
private def nodeLength (head forest : Option Nat) : Option Nat :=
  head.bind fun n => forest.bind fun m => some (n + m)
private def consLength (head rest : Option Nat) : Option Nat :=
  head.bind fun n => rest.bind fun m => some (1 + (numberLength n) + n + m)
private theorem node_length (lab : Label) (ts : List Tree) :
    (EncodingV2.treeBytes (.node lab ts)).map List.length =
      nodeLength (headerLength lab) ((EncodingV2.forestBytes ts).map List.length) := by
  cases hl : EncodingV2.labelBytes lab <;> cases ht : EncodingV2.forestBytes ts <;>
    simp only [EncodingV2.treeBytes, headerLength, nodeLength, hl, ht,
      Option.bind_eq_bind, Option.bind_none, Option.bind_some, Option.pure_def,
      Option.map_none, Option.map_some, List.length_append, Nat.add_assoc]
private theorem forest_length (t : Tree) (ts : List Tree) :
    (EncodingV2.forestBytes (t :: ts)).map List.length =
      consLength ((EncodingV2.treeBytes t).map List.length)
        ((EncodingV2.forestBytes ts).map List.length) := by
  cases ht : EncodingV2.treeBytes t <;> cases hs : EncodingV2.forestBytes ts <;>
    simp only [EncodingV2.forestBytes, consLength, numberLength_eq, ht, hs,
      Option.bind_eq_bind, Option.bind_none, Option.bind_some, Option.pure_def,
      Option.map_none, Option.map_some, List.length_append, List.length_cons,
      List.length_nil, Nat.add_assoc, Nat.zero_add]
-- The reference expression occurs only in erased certificate/proof positions.
private abbrev countSpec (env : Environment) (fuel : Nat) (task : Task) :=
  (derive env fuel task).map (fun tree => (EncodingV2.treeBytes tree).map List.length)
private theorem countSpec_mono (env : Environment) (lower upper : Nat) (task : Task) (n : Nat)
    (hle : lower ≤ upper) (h : countSpec env lower task = .ok (some n)) :
    countSpec env upper task = .ok (some n) := by
  cases hd : derive env lower task with
  | error err => simp [countSpec, hd, Except.map] at h
  | ok tree =>
    have hu := derive_mono env lower upper task tree hle hd
    simpa only [countSpec, Except.map, hu, Except.ok.injEq, Option.map_eq_some_iff, hd] using h
private def Counted (env : Environment) (fuel : Nat) (task : Task) :=
  { result : Except Error (Option Nat) // countSpec env fuel task = result }
private structure Entry (env : Environment) where
  fuel : Nat
  task : Task
  selfSupport : { flag : Bool // flag = true →
    (sameLocals (forgetTask task).locals (forgetTask task).locals).isSome = true ∧
    (sameExpr (forgetTask task).expression (forgetTask task).expression).isSome = true }
  result : Except Error (Option Nat)
  proof : countSpec env fuel task = result
  normalized : forgetTask task = task
private structure Cache (env : Environment) where
  entries : Std.HashMap UInt64 (List (Entry env)) := {}
  count : Nat := 0
  previous : Std.HashMap UInt64 (List (Entry env)) := {}
private def sameTaskModulo : (a b : Task) →
    { flag : Bool // flag = true → (sameLocals b.locals b.locals).isSome = true ∧
      (sameExpr b.expression b.expression).isSome = true } → Option (PLift (ActiveMembership.TaskRel a b))
  | ⟨ps, ls, active, e⟩, ⟨qs, ms, running, f⟩, support => letI := ActiveMembership.decideSameMembers active running; do
    if hp : ps = qs then
      if ha : active ⊆ running ∧ running ⊆ active then
        let ⟨hl⟩ ← if h : support.val = true then
          (recursiveSameLocals ls ms (support.property h).1).val else sameLocals ls ms
        let ⟨he⟩ ← if h : support.val = true then
          (recursiveSameExpr e f (support.property h).2).val else sameExpr e f
        pure ⟨⟨hp, hl, he, fun n => by
          apply Bool.eq_iff_iff.mpr
          simpa only [List.contains_iff] using
            (show n ∈ active ↔ n ∈ running from ⟨fun h => ha.1 h, fun h => ha.2 h⟩)⟩⟩
      else none
    else none
private def find (env : Environment) (fuel : Nat) (task : Task)
    (prepared : { t // t = forgetTask task }) :
    List (Entry env) → Option (Counted env fuel task)
  | [] => none
  | entry :: rest =>
    let support : { flag : Bool // flag = true →
        (sameLocals entry.task.locals entry.task.locals).isSome = true ∧
        (sameExpr entry.task.expression entry.task.expression).isSome = true } :=
      ⟨entry.selfSupport.val, fun h => entry.normalized ▸ entry.selfSupport.property h⟩
    if hf : fuel = entry.fuel then
      match sameTaskModulo prepared.val entry.task support with
      | none => find env fuel task prepared rest
      | some ⟨ht⟩ => some ⟨entry.result, by
          rw [prepared.property] at ht
          cases hf
          exact (count_eq_of_active_membership env entry.fuel task entry.task
            (entry.normalized.symm ▸ ht)).trans entry.proof⟩
    else if hle : entry.fuel ≤ fuel then
      match hr : entry.result with
      | .ok (some n) =>
        match sameTaskModulo prepared.val entry.task support with
        | none => find env fuel task prepared rest
        | some ⟨ht⟩ => some ⟨.ok (some n), by
            rw [prepared.property] at ht
            have hs := countSpec_mono env entry.fuel fuel entry.task n hle (entry.proof.trans hr)
            exact (count_eq_of_active_membership env fuel task entry.task
              (entry.normalized.symm ▸ ht)).trans hs⟩
      | _ => find env fuel task prepared rest
    else find env fuel task prepared rest
private def save (env : Environment) (fuel : Nat) (task : Task) (key : UInt64)
    (prepared : { t : Task // t = forgetTask task })
    (value : Counted env fuel task) (cache : Cache env) : Cache env :=
  let saved := prepared.val
  have stable : forgetTask saved = saved := by
    simpa only [saved, prepared.property] using ActiveMembership.normalizeTask_idem task
  if !saved.locals.isEmpty && (saved.expression.isBVar || saved.expression.isSort || saved.expression.isLit) then cache else
  let normalized := saved
  let supported := selfLocalsSupport normalized.locals &&
    selfExprSupport normalized.expression
  let base : Cache env := if cache.count < 131072 then cache
    else { previous := cache.entries }
  { base with
    entries := base.entries.insert key (⟨fuel, saved, ⟨supported, fun h => by
      rw [show forgetTask saved = normalized from stable]
      rw [← selfLocalsSupport_eq, ← selfExprSupport_eq]
      exact Bool.and_eq_true_iff.mp h⟩, value.val, by
      simpa only [saved, prepared.property, countSpec, derive_forget_active] using value.property,
      stable⟩ ::
      base.entries.getD key [])
    count := base.count + 1 }
private structure State (env : Environment) where
  -- queryStep updates types only; trees stays empty and is never read here.
  queries : QueryState env := {}
  counts : Cache env := {}
private def query (env : Environment) (fuel : Nat) (task : Task) :
    StateM (State env) { result // step env fuel task = result } := do
  let s ← get
  let (result, queries) := (queryStep env fuel task).run s.queries
  set { s with queries }
  return result
private def sized (pair : Label × α) : Option Nat × α :=
  (headerLength pair.1, pair.2)
-- Explicit plain-data producer boundaries prevent Label retention in callers.
@[noinline] private def queryHeader (env : Environment) (fuel : Nat) (task : Task)
    (s : State env) :
    { result : Except Error (Option Nat × List Task) //
      (step env fuel task).map sized = result } × State env :=
  let (next, updated) := (query env fuel task).run s
  (⟨next.val.map sized, congrArg (Except.map sized) next.property⟩, updated)
@[noinline] private def rootHeader (env : Environment) (name : Lean.Name) :
    { result : Except Error (Option Nat × Task) // (root env name).map sized = result } :=
  ⟨(root env name).map sized, rfl⟩
private theorem header_error (h : (step env fuel task).map sized = .error err) :
    step env fuel task = .error err := by
  cases hs : step env fuel task with
  | error err => simpa [Except.map, hs] using h
  | ok pair => simp [Except.map, hs] at h
private theorem header_success (h : (step env fuel task).map sized = .ok (head, tasks)) :
    ∃ lab, step env fuel task = .ok (lab, tasks) ∧ headerLength lab = head := by
  cases hs : step env fuel task with
  | error err => simp [Except.map, hs] at h
  | ok pair =>
    rcases pair with ⟨lab, more⟩
    have he : (headerLength lab, more) = (head, tasks) := by
      simpa [Except.map, hs, sized] using h
    cases he
    exact ⟨lab, rfl, rfl⟩
@[specialize] private def countChildren (env : Environment) (fuel : Nat)
    (recur : (t : Task) → StateM (State env) (Counted env fuel t))
    (tasks : List Task) : StateM (State env)
    { result : Except Error (Option Nat) //
      (collect (tasks.map (derive env fuel))).map
        (fun ts => (EncodingV2.forestBytes ts).map List.length) = result } := fun state =>
  match tasks with
  | [] => (⟨.ok (some 1), rfl⟩, state)
  | t :: ts =>
    have equation := Streaming.collect_map_cons
      (fun tree => (EncodingV2.treeBytes tree).map List.length)
      (fun trees => (EncodingV2.forestBytes trees).map List.length)
      consLength forest_length (derive env fuel t) (ts.map (derive env fuel))
    let (a, state) := recur t state
    have qa : (derive env fuel t).map
        (fun tree => (EncodingV2.treeBytes tree).map List.length) = a.val := a.property
    match ha : a.val with
    | .error err => (⟨.error err, by
        rw [List.map_cons, equation, qa, ha]; rfl⟩, state)
    | .ok n =>
      -- Encoding none is not a derivation error: still visit all siblings.
      let (b, state) := countChildren env fuel recur ts state
      (⟨b.val.map (consLength n), by
        rw [List.map_cons, equation, qa, ha]
        exact congrArg (fun r : Except Error (Option Nat) => r.map (consLength n)) b.property⟩, state)
termination_by structural tasks
private def count (env : Environment) : (fuel : Nat) → (task : Task) →
    StateM (State env) (Counted env fuel task)
  | 0, task => pure ⟨.error .resource, rfl⟩
  | fuel + 1, task => do
    let s ← get
    let cacheTask := forgetTask task
    let key := taskHash { cacheTask with active := (cacheTask.active.mergeSort Name.quickLt).eraseReps }
    if let some value := find env (fuel + 1) task ⟨cacheTask, rfl⟩
        (s.counts.entries.getD key []) then return value
    if let some value := find env (fuel + 1) task ⟨cacheTask, rfl⟩
        (s.counts.previous.getD key []) then return value
    let (next, updated) := queryHeader env fuel task s
    set updated
    let value ← match hn : next.val with
      | .error err => pure ⟨.error err, by
          have hs := header_error (next.property.trans hn)
          rw [countSpec, derive, hs]; rfl⟩
      | .ok (head, tasks) => do
        -- Only the producer's optional Nat and tasks cross this boundary.
        let output ← countChildren env fuel (fun t => count env fuel t) tasks
        let result := output.val.map (nodeLength head)
        pure ⟨result, by
          obtain ⟨lab, hs, hhead⟩ := header_success (next.property.trans hn)
          dsimp only [result]
          rw [← output.property]
          clear result output
          rw [countSpec, derive, hs]
          dsimp only [bind, Except.bind, Pure.pure, Except.pure, Except.map]
          cases collect (tasks.map (derive env fuel)) with
          | error err => rfl
          | ok ts => exact congrArg Except.ok (by rw [node_length, hhead])⟩
    modify fun s => { s with counts := save env (fuel + 1) task key ⟨cacheTask, rfl⟩ value s.counts }
    return value
termination_by structural fuel _ => fuel
private theorem counted_bytes (value : Counted env fuel task) (tree : Tree) (bs : List Nat)
    (hd : derive env fuel task = .ok tree) (hb : EncodingV2.treeBytes tree = some bs) :
    value.val = .ok (some bs.length) := by
  rw [← value.property]
  simp [countSpec, hd, hb, Except.map]
-- All witnesses below live in Prop, never in the execution state or cache.
private theorem node_success (hs : step env fuel task = .ok (lab, tasks))
    (hd : derive env (fuel + 1) task = .ok tree)
    (hb : EncodingV2.treeBytes tree = some bs) :
    ∃ (ts : List Tree) (head tail : List Nat),
      collect (tasks.map (derive env fuel)) = .ok ts ∧
      EncodingV2.labelBytes lab = some head ∧ EncodingV2.forestBytes ts = some tail ∧
      bs = Encoding.number head.length ++ head ++ tail := by
  cases hc : collect (tasks.map (derive env fuel)) with
  | error err => simp [derive, hs, hc, bind, Except.bind] at hd
  | ok children =>
    simp [derive, hs, hc, bind, Except.bind, Pure.pure, Except.pure] at hd; subst tree
    simp only [EncodingV2.treeBytes, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at hb
    rcases hb with ⟨head, hl, tail, ht, he⟩
    exact ⟨children, head, tail, rfl, hl, ht, he.symm⟩
private theorem forest_success
    (hd : collect ((t :: ts).map (derive env fuel)) = .ok trees)
    (hb : EncodingV2.forestBytes trees = some bs) :
    ∃ (tree : Tree) (rest : List Tree) (head tail : List Nat),
      derive env fuel t = .ok tree ∧ collect (ts.map (derive env fuel)) = .ok rest ∧
      EncodingV2.treeBytes tree = some head ∧ EncodingV2.forestBytes rest = some tail ∧
      bs = [1] ++ Encoding.number head.length ++ head ++ tail := by
  cases ha : derive env fuel t with
  | error err => simp [collect, ha] at hd
  | ok tree =>
    cases ht : collect (ts.map (derive env fuel)) with
    | error err => simp [collect, ha, ht, Except.map] at hd
    | ok rest =>
      simp [collect, ha, ht, Except.map] at hd; subst trees
      simp only [EncodingV2.forestBytes, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at hb
      rcases hb with ⟨head, hh, tail, hr, he⟩
      exact ⟨tree, rest, head, tail, rfl, rfl, hh, hr, he.symm⟩
private def Fed (env : Environment) (fuel : Nat) (task : Task)
    (push : α → Nat → α) (initial : α) :=
  { result : Except Error α // ∀ tree bs, derive env fuel task = .ok tree →
      EncodingV2.treeBytes tree = some bs → result = .ok (bs.foldl push initial) }
@[specialize] private def feedChildrenRaw (env : Environment) (push : α → Nat → α)
    (fuel : Nat) (recur : (t : Task) → (s : α) → StateM (State env) (Fed env fuel t push s))
    (tasks : List Task) (s : α) : StateM (State env) (Except Error α) := fun state =>
  match tasks with
  | [] => (.ok (push s 0), state)
  | t :: ts =>
    let amount := count env fuel t state
    match amount.1.val with
    | .error err => (.error err, amount.2)
    | .ok none => (.error .unsupported, amount.2)
    | .ok (some n) =>
      let before := (Encoding.number n).foldl push (push s 1)
      let child := recur t before amount.2
      match child.1.val with
      | .error err => (.error err, child.2)
      | .ok after => feedChildrenRaw env push fuel recur ts after child.2
termination_by structural tasks
private theorem feedChildrenRaw_correct (env : Environment) (push : α → Nat → α)
    (fuel : Nat) (recur : (t : Task) → (s : α) → StateM (State env) (Fed env fuel t push s))
    (tasks : List Task) : ∀ s state trees bs,
    collect (tasks.map (derive env fuel)) = .ok trees →
    EncodingV2.forestBytes trees = some bs →
    (feedChildrenRaw env push fuel recur tasks s state).1 = .ok (bs.foldl push s) := by
  induction tasks with
  | nil =>
    intro s state trees bs hd hb
    have ht : trees = [] := (Except.ok.inj hd).symm
    subst trees
    have he : [0] = bs := Option.some.inj hb
    subst bs
    rfl
  | cons t ts ih =>
    intro s state trees bs hd hb
    obtain ⟨tree, tailTrees, head, tail, ht, hr, hh, htail, he⟩ := forest_success hd hb
    let amount := count env fuel t state
    have qn := counted_bytes amount.1 tree head ht hh
    let before := (Encoding.number head.length).foldl push (push s 1)
    let child := recur t before amount.2
    have qf := child.1.property tree head ht hh
    rw [feedChildrenRaw, qn]
    dsimp only
    rw [qf]
    have qr := ih (head.foldl push before) child.2 tailTrees tail hr htail
    have hfold : bs.foldl push s = tail.foldl push (head.foldl push before) := by
      simp only [he, before, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact qr.trans (congrArg Except.ok hfold.symm)
@[specialize] private def feedChildren (env : Environment) (push : α → Nat → α)
    (fuel : Nat) (recur : (t : Task) → (s : α) → StateM (State env) (Fed env fuel t push s))
    (tasks : List Task) (s : α) : StateM (State env)
    { result : Except Error α // ∀ trees bs,
      collect (tasks.map (derive env fuel)) = .ok trees →
      EncodingV2.forestBytes trees = some bs → result = .ok (bs.foldl push s) } := fun state =>
  let out := feedChildrenRaw env push fuel recur tasks s state
  (⟨out.1, feedChildrenRaw_correct env push fuel recur tasks s state⟩, out.2)
@[specialize] private def feed (env : Environment) (push : α → Nat → α) :
    (fuel : Nat) → (task : Task) → (initial : α) → StateM (State env) (Fed env fuel task push initial)
  | 0, task, initial => pure ⟨.error .resource, by
      intro tree bs hd hb
      exact Except.noConfusion hd⟩
  | fuel + 1, task, initial => do
    let next ← query env fuel task
    match hn : next.val with
    | .error err => return ⟨.error err, by
        intro tree bs hd hb
        have hs := next.property.trans hn
        rw [derive, hs] at hd
        exact Except.noConfusion hd⟩
    | .ok (lab, tasks) =>
      have hs := next.property.trans hn
      match hl : Streaming.framedLabel termLength (fun d e => termLength_eq e d)
          labelLength labelLength_eq push lab initial with
      | none => return ⟨.error .unsupported, by
          intro tree bs hd hb
          obtain ⟨trees, head, tail, hc, hh, ht, he⟩ := node_success hs hd hb
          rw [Streaming.framedLabel, hh] at hl
          exact Option.noConfusion hl⟩
      | some start => do
        let output ← feedChildren env push fuel (fun t before => feed env push fuel t before) tasks start
        return ⟨output.val, by
          intro tree bs hd hb
          obtain ⟨trees, head, tail, hc, hh, ht, he⟩ := node_success hs hd hb
          have same : (Encoding.number head.length ++ head).foldl push initial = start :=
            Option.some.inj (by simpa only [Streaming.framedLabel, hh, Option.map_some] using hl)
          have hfold : bs.foldl push initial = tail.foldl push start := by
            simp only [he, ← same, List.foldl_append]
          exact (output.property trees tail hc ht).trans (congrArg Except.ok hfold.symm)⟩
termination_by structural fuel _ _ => fuel
-- Root labels contain Canonicals too: return only lengths/state across body count.
private def prepareRoot (env : Environment) (fuel : Nat) (name : Lean.Name) :
    Except Error (Nat × Nat × State env) := do
  let (head, task) ← (rootHeader env name).val
  let result := (count env fuel task).run {}
  let some n ← result.1.val | throw .unsupported
  let some h := head | throw .unsupported
  pure (n, h, result.2)
-- Generic in the hash stream: `push`, its start state `s0` and `fin`, which must finish a
-- fold of any message to its SHA-256 (`executeWith_eq`).
@[specialize] private def executeWith {α : Type} (push : α → Nat → α) (s0 : α)
    (fin : Nat → α → List Nat) (env : Environment) (fuel : Nat) (name : Lean.Name) :
    Except Error (List Nat) :=
  (prepareRoot env fuel name).bind fun (n, h, s) =>
  -- Regenerate the same pure root inspection instead of retaining its Label.
  (root env name).bind fun (lab, task) =>
  match Streaming.framedLabel termLength (fun d e => termLength_eq e d) labelLength labelLength_eq push lab
    ([71, 80, 2, 0].foldl push s0) with
  | none => .error .unsupported
  | some headerState =>
    let start := (([1] ++ Encoding.number n) : List Nat).foldl push headerState
    (((feed env push fuel task start).run s).1.val).bind fun after =>
    .ok (fin (4 + h + 1 + (Encoding.number n).length + n + 1) (push after 0))
private theorem executeWith_eq {α : Type} (push : α → Nat → α) (s0 : α)
    (fin : Nat → α → List Nat)
    (hfin : ∀ msg : List Nat, fin msg.length (msg.foldl push s0) = Solidity.Hashes.sha256 msg) :
    executeWith push s0 fin = digest := by
  funext env fuel name
  cases hr : root env name with
  | error err => simp only [executeWith, prepareRoot, rootHeader, digest, recompute, hr, bind, Except.bind, Except.map]
  | ok pair =>
    rcases pair with ⟨lab, task⟩
    have hm := ((deriveMemo env fuel task).run {}).1.property.symm
    have hc := ((count env fuel task).run {}).1.property.symm
    cases hd : derive env fuel task with
    | error err =>
      simp only [executeWith, bind, Except.bind, prepareRoot, Except.map, sized, rootHeader, hr,
        countSpec, hc, hd, digest, recompute, hm]
    | ok tree =>
      cases hb : EncodingV2.treeBytes tree <;> cases hl : EncodingV2.labelBytes lab
      all_goals simp only [executeWith, Streaming.framedLabel, prepareRoot, rootHeader, sized, digest, recompute, hr, hm, hc,
        countSpec, hd, Except.map, bind, Except.bind, EncodingV2.encode,
        EncodingV2.treeBytes, EncodingV2.forestBytes, Pure.pure, Except.pure, Option.map, Option.bind,
        headerLength, hl, hb]
      case none.none => rfl
      case none.some => rfl
      case some.none => rfl
      case some.some body header =>
        let s := ((count env fuel task).run {}).2
        let start := (([1] ++ Encoding.number body.length) : List Nat).foldl push
          (((Encoding.number header.length ++ header) : List Nat).foldl push ([71, 80, 2, 0].foldl push s0))
        have hf := ((feed env push fuel task start).run s).1.property tree body hd hb
        let message := [71, 80, 2, 0] ++ Encoding.number header.length ++ header ++
          [1] ++ Encoding.number body.length ++ body ++ [0]
        have hn : message.length = 4 + ((Encoding.number header.length).length + header.length) +
            1 + (Encoding.number body.length).length + body.length + 1 := by
          simp only [message, List.length_append, List.length_cons, List.length_nil,
            Nat.zero_add, ← Nat.add_assoc]
        have hs : push (body.foldl push start) 0 = message.foldl push s0 := by
          simp only [message, start, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [hf]
        dsimp only
        rw [hs, ← hn, hfin]
        simp only [message, List.append_assoc]
/-- The executed digest streams through the in-place buffer (`ShaBuf`). -/
private def execute : Environment → Nat → Lean.Name → Except Error (List Nat) :=
  executeWith Solidity.Hashes.ShaBuf.push Solidity.Hashes.ShaBuf.start Solidity.Hashes.ShaBuf.finish
private theorem execute_eq : execute = digest :=
  executeWith_eq _ _ _ Solidity.Hashes.ShaBuf.finish_fold
end CountStreamV2
@[csimp] private theorem digest_eq_countStreamV2 : digest = CountStreamV2.execute :=
  Eq.symm CountStreamV2.execute_eq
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
private def registeredGoalEnvironment (id : TSyntax `ident) : CommandElabM (Lean.Name × Environment) := do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let env ← getEnv
  unless (Solidity.Goal.goalExt.getState env).any (·.decl == name) do
    throwError "goal pin: {name} is not a registered goal"
  pure (name, env)
/-- Print a digest for a registered goal, for preparing a reviewed pin. -/
elab "#goal_pin_digest " id:ident " gp_fuel " fuel:num : command => do
  let (name, env) ← registeredGoalEnvironment id
  match digest env (Lean.TSyntax.getNat fuel) name with
  | .error err => throwError "goal pin: recomputation failed for {name}: {errorLabel err}"
  | .ok bytes => logInfo m!"{name}: {bytes}"
/-- Check one explicit goal/digest/decision triple against the current environment. -/
elab "#goal_pin " id:ident decision:str " gp_bytes " bytes:num+ " end " " gp_fuel " budget:num : command => do
  let (name, env) ← registeredGoalEnvironment id
  let decisionId := decision.getString
  let some number := (String.mk (decisionId.toList.drop 1)).toNat?
    | throwError "goal pin: malformed decision identifier"
  unless decisionId == "H" ++ toString number do
    throwError "goal pin: malformed decision identifier"
  let expected := bytes.toList.map Lean.TSyntax.getNat
  unless expected.length == 32 && expected.all (· < 256) do
    throwError "goal pin: digest must contain 32 bytes"
  match digest env (Lean.TSyntax.getNat budget) name with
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
  names.forM fun name => do
    unless pins.any (·.goal == name) do
      throwError "goal pin: missing required entry for {name}"
end Solidity.GoalPins
