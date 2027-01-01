import Solidity.Calculus.TailMode
import Solidity.Examples.SolkeyOpen.SolcArrayMembers
import Solidity.Examples.TotalSpecs.Support
import Solidity.Optimizer.Loads
import Solidity.Taclets.Loops.LoopRun

/-!
# `copyIncludingArray`: copies of fixed arrays inside a dynamic array

**Verdict: `copyIncludingArray_obligation` is not valid** (`not_valid`), as
stated over every starting storage, so no sound calculus derives it.  An empty
`push()` of a reference element exposes what the slot past the end holds
(`pushSlot`), and the obligation has no premise on those slots.  From
`witness`, both arrays empty, `copySmall`'s third slot past the end holding
`7` at `[2][0]`, the seven pushes expose that row, `copySmall[1] =
copySmall[2]` copies it, `r` is `0x02070202` and `assert` panics
(`run_witness`).  `witness`'s storage passes `wt(storage)` (`dirty_wt`).

**Under clean tails it is valid** (`valid_clean`, semantic validity
`ValidTail .clean`; no calculus derivation is given), and at every state whose
stale `copySmall[2][2][0]` is `0` (`holds_of_stale`).

From states where an array is not empty the `require` reverts, which the box
accepts (`empty_or_revert`).

The 90 rows of `copyLarge` are never evaluated: an array is its lists of live
and past-the-end elements (`Arr`), read at the indices the program reads.
-/

namespace Solidity.Examples.TotalSpecs.OpenArrayCopy

variable {C : Contract} {Γ Γ₁ Γ₂ : Ctx} {E : Ty} {st st' : Storage C} {n : Name} {m : Nat}
  {r : SRef C (.ref (.array E))} {L L' S S' : List (SVal E)} {σ : State C Γ}

theorem array_congr (hL : L = L') (hS : S = S') (h : L.length < 2 ^ 256) (h' : L'.length < 2 ^ 256) :
    SVal.array (SVec.ofList L) (SList.ofList S) h =
      SVal.array (SVec.ofList L') (SList.ofList S') h' := by subst hL hS; rfl

/-- What the `i`-th push onto an empty array exposes, `S` the slots past its
end: the default at a primitive type; at a reference type the old slot as it
is, the default only where there is none. -/
def slotAt (E : Ty) (S : List (SVal E)) (i : Nat) : SVal E :=
  if E.isPrimitive then SVal.dflt E else (S[i]?).getD (SVal.dflt E)

/-- The array at `r` has the live elements `L` and the slots `S` past its end. -/
def Arr (st : Storage C) (r : SRef C (.ref (.array E))) (L S : List (SVal E)) : Prop :=
  ∃ h, st.find r = some (.array (SVec.ofList L) (SList.ofList S) h)

/-- Every state variable but `n` reads as before. -/
def Frame (st st' : Storage C) (n : Name) : Prop :=
  ∀ (W : Ty) (q : SRef C W), q.root ≠ n → st'.find q = st.find q

theorem Arr.frame (h : Arr st r L S) (hf : Frame st st' n) (hn : r.root ≠ n) : Arr st' r L S := by
  obtain ⟨hl, h⟩ := h; exact ⟨hl, (hf _ r hn).trans h⟩

theorem pushSlot_eq (S : List (SVal E)) : pushSlot E S = (slotAt E S 0, S.drop 1) := by
  cases S <;> simp [pushSlot, slotAt]

theorem Arr.find_at (h : Arr st r L S) {i : PrimTy.uint.Denote} {x : SVal E}
    (hi : L[i.1.toNat]? = some x) {U : Ty} (q : Path E U) : st.find (r.append (.at i q)) = x.find q := by
  obtain ⟨hn, h⟩ := h
  rw [Storage.find_append, h, Option.bind_some, SVal.find_at, SVec.toList_ofList,
    List.getElem?_append_left (List.getElem?_eq_some_iff.1 hi).1, hi]

theorem Arr.len (h : Arr st r L S) : ∃ hn, st.len r = some (lenU L.length hn) := by
  obtain ⟨hn, h⟩ := h
  exact ⟨hn, by simp only [Storage.len, h, Option.bind_eq_bind, Option.bind_some, SVal.view_array]⟩

theorem Arr.save_at (h : Arr st r L S) {i : PrimTy.uint.Denote} {x x' : SVal E}
    (hi : L[i.1.toNat]? = some x) {U : Ty} {q : Path E U} {v : SVal U} (hv : x.save q v = some x') :
    ∃ st', st.save (r.append (.at i q)) v = some st' ∧ Arr st' r (L.set i.1.toNat x') S := by
  obtain ⟨hn, h⟩ := h
  have hl := (List.getElem?_eq_some_iff.1 hi).1
  have hb : (L.set i.1.toNat x').length < 2 ^ 256 := by simpa using hn
  obtain ⟨st', hs⟩ := Storage.save_of_find h
    (.array (SVec.ofList (L.set i.1.toNat x')) (SList.ofList S) hb)
  refine ⟨st', ?_, hb, Storage.find_save_same hs⟩
  rw [Storage.save_append, h, Option.bind_some, ← SVal.save_eq_saveM]
  show ((match ((SVec.ofList L).toList ++ (SList.ofList S).toList)[i.1.toNat]? with
      | some x => do
        let x' ← x.save q v
        let slots := ((SVec.ofList L).toList ++ (SList.ofList S).toList).set i.1.toNat x'
        some (SVal.array (SVec.ofList (slots.take L.length)) (.ofList (slots.drop L.length))
          (SVal.take_lt_bound slots hn))
      | none => none : Option (SVal (.ref (.array E))))).bind _ = _
  rw [← hs]
  simp only [SVec.toList_ofList, SList.toList_ofList, List.getElem?_append_left hl, hi, hv,
    Option.bind_eq_bind, Option.bind_some, List.set_append_left _ _ hl]
  exact congrArg _ (array_congr (by simp [List.set_append_left _ _ hl])
    (by simp) _ hb)

/-! ## Pushes -/

/-- The `k + 1`-st push from an empty array. -/
theorem Arr.push {k : Nat} (h : Arr st r ((List.range k).map (slotAt E S)) (S.drop k))
    (hc : k + 1 < 2 ^ 256) : ∃ st' v, st.push r some = some st' ∧ st.save r v = some st' ∧
      Arr st' r ((List.range (k + 1)).map (slotAt E S)) (S.drop (k + 1)) := by
  obtain ⟨hn, h⟩ := h
  have hb : ((List.range (k + 1)).map (slotAt E S)).length < 2 ^ 256 := by simpa using hc
  obtain ⟨st', hs⟩ := Storage.save_of_find h (.array (SVec.ofList _) (SList.ofList (S.drop (k + 1))) hb)
  refine ⟨st', _, ?_, hs, hb, Storage.find_save_same hs⟩
  rw [← hs]
  simp only [Storage.push, h, Option.bind_eq_bind, Option.bind_some, SVal.view_array,
    pushSlot_eq, dif_pos (show ((List.range k).map (slotAt E S)).length + 1 < 2 ^ 256 by simpa using hc)]
  exact congrArg _ (array_congr (by simp [slotAt, List.range_succ]) (by simp) _ _)

/-- `n` times `r.push()`. -/
def pushN (st : Storage C) (r : SRef C (.ref (.array E))) : Nat → Option (Storage C)
  | 0 => some st
  | n + 1 => (pushN st r n).bind (·.push r some)

theorem pushN_of_empty (h : Arr st r [] S) : (n : Nat) → n < 2 ^ 256 → ∃ st', pushN st r n = some st' ∧
      Arr st' r ((List.range n).map (slotAt E S)) (S.drop n)
  | 0, _ => ⟨st, rfl, h⟩
  | n + 1, hn => by
    obtain ⟨st₁, h₁, ha⟩ := pushN_of_empty h n (by omega)
    obtain ⟨st', _, hp, -, ha'⟩ := ha.push hn
    exact ⟨st', by rw [pushN, h₁, Option.bind_some, hp], ha'⟩

/-- **`n` pushes in a row** (`pushN`): from an empty array they give length `n`, and
element `i` is what `slotAt` says: at a reference type an old slot past the
end reappears. -/
theorem push_loop (h : Arr st r [] S) {n : Nat} (hn : n < 2 ^ 256) : ∃ st', pushN st r n = some st' ∧
      st'.len r = some (lenU n hn) ∧ ∀ i : PrimTy.uint.Denote, i.1.toNat < n →
        st'.find (r.append (.at i .nil)) = some (slotAt E S i.1.toNat) := by
  obtain ⟨st', hs, ha⟩ := pushN_of_empty h n hn
  refine ⟨st', hs, ?_, fun i hi => ?_⟩
  · obtain ⟨_, hl⟩ := ha.len
    simpa using hl
  · exact (ha.find_at (x := slotAt E S i.1.toNat) (by simp [hi]) .nil).trans (SVal.find_nil _)

/-! ## Statements -/

/-- A copy over a fixed array is the new value where it is at the elements. -/
theorem overlay_fixed_eq {m : Nat} (hE : ∀ o v : SVal E, o.overlay v = v)
    (o v : SVal (.ref (.fixed E m))) : o.overlay v = v := by
  cases o with | fixed o => cases v with | fixed v =>
  rw [SVal.overlay_fixed]
  refine congrArg _ (SVec.eq_of_toList_eq _ _ (List.ext_getElem? fun j => ?_))
  rw [SVec.getElem?_overlayOn]
  by_cases hj : j < m
  · rw [List.getElem?_eq_getElem (by rw [SVec.length_toList]; exact hj),
      List.getElem?_eq_getElem (l := v.toList) (by rw [SVec.length_toList]; exact hj),
      SVal.overlayOpt_some_some, hE]
  · rw [List.getElem?_eq_none (l := v.toList) (by rw [SVec.length_toList]; omega),
      SVal.overlayOpt_none]

/-- `uint[3][m]`. -/
abbrev Row (m : Nat) : Ty := .ref (.fixed (.ref (.fixed (.prim .uint) 3)) m)

/-- A `uint` literal's value. -/
abbrev u (k : Int) (hk : PrimTy.uint.inRange k = true := by rfl) : PrimTy.uint.Denote :=
  PrimTy.ofLit .uint k hk

/-- `[2][0]` in a row. -/
def cellPath (m : Nat) : Path (Row m) (.prim .uint) := .atF (u 2) (.atF (u 0) .nil)

/-- The `uint` at `[2][0]`. -/
def cell {m : Nat} (x : SVal (Row m)) : PrimTy.uint.Denote :=
  SVal.wordOf (x.find (cellPath m))

theorem find_atF_lt (x : SVal (.ref (.fixed E m))) {i : PrimTy.uint.Denote}
    (hi : i.1.toNat < m) : ∃ y : SVal E, ∀ {U : Ty} (q : Path E U), x.find (.atF i q) = y.find q := by
  cases x with | fixed e =>
  have hl : i.1.toNat < e.toList.length := by rw [SVec.length_toList]; exact hi
  exact ⟨e.toList[i.1.toNat], fun {U} q => by rw [SVal.find_atF, List.getElem?_eq_getElem hl]⟩

theorem find_cell {m : Nat} (hm : 2 < m) (x : SVal (Row m)) :
    x.find (cellPath m) = some (.prim (cell x)) := by
  obtain ⟨y, hy⟩ := find_atF_lt x (i := u 2) hm
  obtain ⟨z, hz⟩ := find_atF_lt y (i := u 0) (by decide)
  rw [cell, show x.find (cellPath m) = some z by rw [cellPath, hy, hz, SVal.find_nil]]
  cases z; rfl

theorem save_cell {m : Nat} (hm : 2 < m) (x : SVal (Row m)) (v : PrimTy.uint.Denote) :
    ∃ x', x.save (cellPath m) (.prim v) = some x' ∧ cell x' = v := by
  have h := find_cell hm x
  rw [SVal.find_eq_findM] at h
  obtain ⟨x', hx⟩ := SVal.saveM_of_findM _ _ h (.prim v)
  rw [← SVal.save_eq_saveM] at hx
  refine ⟨x', hx, ?_⟩
  rw [cell, SVal.find_save_same _ _ _ hx]; rfl

theorem check_fixed {r : SRef C (.ref (.fixed E m))} {x} (h : st.find r = some x)
    {i : PrimTy.uint.Denote} (hi : i.1.toNat < m) : st.checkIndex r (.arr .fixed) i = some () := by
  rw [Storage.checkIndex, h]; exact if_pos hi

/-- A `uint` literal. -/
abbrev lit (k : Int) (hk : PrimTy.uint.inRange k = true := by rfl) : Val C Γ .uint :=
  .simple (.lit k hk)

/-- `a[i]`. -/
abbrev elemLoc (hr : C.rootType n = some (.ref (.array E))) (i : Val C Γ .uint) : Loc C Γ E :=
  .index (.arr .dyn) (.loc (.root n hr)) i

/-- `a[i][2][0]`. -/
abbrev cellLoc (hr : C.rootType n = some (.ref (.array (Row m)))) (i : Val C Γ .uint) :
    Loc C Γ (.prim .uint) :=
  .index (.arr .fixed) (.loc (.index (.arr .fixed) (.loc (elemLoc hr i)) (lit 2))) (lit 0)

theorem resolve_elem {b : SPath C Γ (.array E)} (hb : b.resolveT σ = .ok r) (h : Arr σ.storage r L S)
    {iv : Val C Γ .uint} {i : PrimTy.uint.Denote} (hv : iv.evalT σ = .ok i) (hi : i.1.toNat < L.length) :
    (Loc.index (.arr .dyn) b iv).resolveT σ = .ok (r.append (.at i .nil)) := by
  obtain ⟨hn, h⟩ := h
  have hc : σ.storage.checkIndex r (.arr .dyn) i = some () := by
    rw [Storage.checkIndex, h]; exact if_pos hi
  simp only [Loc.resolveT, hb, hv, hc, TRes.ofOpt, bind, Except.bind]
  exact congrArg (fun p => Except.ok (r.append p)) (Path.index_dyn i)

theorem index_fixed_eq {k : Nat} (r : SRef C (.ref (.fixed E k))) (i : PrimTy.uint.Denote) :
    r.index (.arr .fixed) i = r.append (.atF i .nil) := congrArg r.append (Path.index_fixed i)

theorem resolve_cell (hr : C.rootType n = some (.ref (.array (Row m))))
    {L S : List (SVal (Row m))} (h : Arr σ.storage (.ofRoot n hr) L S) (hm : 2 < m)
    {iv : Val C Γ .uint} {i : PrimTy.uint.Denote} (hv : iv.evalT σ = .ok i) (hi : i.1.toNat < L.length) :
    (cellLoc hr iv).resolveT σ = .ok ((SRef.ofRoot n hr).append (.at i (cellPath m))) := by
  have h1 := h.find_at (List.getElem?_eq_getElem hi) .nil
  obtain ⟨y, hy⟩ := find_atF_lt L[i.1.toNat] (i := u 2) hm
  have h2 := (h.find_at (List.getElem?_eq_getElem hi) (.atF (u 2) .nil)).trans (hy .nil)
  rw [SVal.find_nil] at h1 h2
  rw [Loc.resolveT, SPath.resolveT, Loc.resolveT, SPath.resolveT,
    resolve_elem (r := .ofRoot n hr) rfl h hv hi]
  simp only [bind, Except.bind, Val.evalT, Simple.evalT]
  rw [check_fixed h1 (i := u 2) hm]
  simp only [TRes.ofOpt, pure, Except.pure, index_fixed_eq]
  rw [show ((SRef.ofRoot n hr).append (.at i .nil)).append (.atF (u 2) .nil) =
    (SRef.ofRoot n hr).append (.at i (.atF (u 2) .nil)) by
      simp only [SRef.append, SRef.ofRoot, Path.append_nil, Path.append_at],
    check_fixed h2 (i := u 0) (by decide)]
  simp only [SRef.append, SRef.ofRoot, Path.append_nil, Path.append_at, Path.append_atF, cellPath]

theorem run_push {b : SPath C Γ (.array E)} (hb : b.resolveT σ = .ok r) {k : Nat}
    (h : Arr σ.storage r ((List.range k).map (slotAt E S)) (S.drop k)) (hc : k + 1 < 2 ^ 256) {hp} :
    ∃ st', Stmt.run σ (.push b none hp) = .ok ⟨σ.withStorage st', List.prefix_refl _⟩ ∧
      Arr st' r ((List.range (k + 1)).map (slotAt E S)) (S.drop (k + 1)) ∧
      Frame σ.storage st' r.root := by
  obtain ⟨st', _, hs, hv, ha⟩ := h.push hc
  refine ⟨st', ?_, ha, fun _ q hq => Optimizer.ConstFold.Storage.find_save_other hv q hq⟩
  obtain ⟨hn, h⟩ := h
  have hf : σ.storage.full r = false := by
    rw [Storage.full, h]
    rw [Bool.not_eq_false', decide_eq_true_eq]
    show ((List.range k).map (slotAt E S)).length + 1 < 2 ^ 256
    simpa using hc
  show TRun.push b none σ = _
  simp only [TRun.push, hb, bind, Except.bind, pure, Except.pure, hf, Option.getD_none, hs, TRes.ofOpt]
  rfl

/-- **`b[i] = b[j];`** between elements whose copies are plain values (`hE`; by
`overlay_fixed_eq` fixed arrays of primitives, nested or not): element `i`
reads as element `j` did, every other element and state variable as before. -/
theorem copy_elements {R : RefTy} {b : SPath C Γ (.array (.ref R))} {r : SRef C (.ref (.array (.ref R)))}
    {L S : List (SVal (.ref R))} (hb : b.resolveT σ = .ok r) (h : Arr σ.storage r L S)
    (hE : ∀ o v : SVal (.ref R), o.overlay v = v) {iv jv : Val C Γ .uint} {i j : PrimTy.uint.Denote}
    (hi : iv.evalT σ = .ok i) (hj : jv.evalT σ = .ok j) (hil : i.1.toNat < L.length)
    {x : SVal (.ref R)} (hx : L[j.1.toNat]? = some x) {hc} :
    ∃ st', Stmt.run σ (.assign (.index (.arr .dyn) b iv) (.copy (.loc (.index (.arr .dyn) b jv)) hc)) =
        .ok ⟨σ.withStorage st', List.prefix_refl _⟩ ∧
      st'.find (r.append (.at i .nil)) = σ.storage.find (r.append (.at j .nil)) ∧
      (∀ k : PrimTy.uint.Denote, k.1.toNat < L.length → k.1.toNat ≠ i.1.toNat →
        st'.find (r.append (.at k .nil)) = σ.storage.find (r.append (.at k .nil))) ∧
      Arr st' r (L.set i.1.toNat x) S ∧ Frame σ.storage st' r.root := by
  have hi' := List.getElem?_eq_getElem hil
  obtain ⟨st', hs, ha⟩ := h.save_at (q := .nil) (v := x) hi' (x' := x) (by cases x <;> rfl)
  have hw : σ.storage.write (r.append (.at i .nil)) x = some st' := by
    unfold Storage.write
    split
    · exact hs
    · rw [h.find_at hi', SVal.find_nil, Option.bind_eq_bind, Option.bind_some, hE, hs]
  refine ⟨st', ?_, ?_, fun k hk hne => ?_, ha, fun _ q hq =>
    Optimizer.ConstFold.Storage.find_save_other hs q hq⟩
  · show TRun.assign _ _ σ = _
    simp only [TRun.assign, Src.valueT, SPath.resolveT, bind, Except.bind, pure, Except.pure,
      resolve_elem hb h hj (List.getElem?_eq_some_iff.1 hx).1, resolve_elem hb h hi hil,
      h.find_at hx, SVal.find_nil, hw, TRes.ofOpt]
  · rw [ha.find_at (List.getElem?_set_self hil), h.find_at hx]
  · have hk' := List.getElem?_eq_getElem hk
    rw [ha.find_at ((List.getElem?_set_ne (Ne.symm hne)).trans hk'), h.find_at hk']

/-- `a[i][2][0] = v;`: row `i` replaced by one with `v` there. -/
theorem run_cell (hr : C.rootType n = some (.ref (.array (Row m))))
    {L S : List (SVal (Row m))} (h : Arr σ.storage (.ofRoot n hr) L S) (hm : 2 < m)
    {iv vv : Val C Γ .uint} {i v : PrimTy.uint.Denote} (hi : iv.evalT σ = .ok i)
    (hv : vv.evalT σ = .ok v) (hil : i.1.toNat < L.length) :
    ∃ st' x', Stmt.run σ (.assign (cellLoc hr iv) (.val vv)) =
        .ok ⟨σ.withStorage st', List.prefix_refl _⟩ ∧ cell x' = v ∧
      Arr st' (.ofRoot n hr) (L.set i.1.toNat x') S ∧
      Frame σ.storage st' n := by
  obtain ⟨x', hx, hcell⟩ := save_cell hm L[i.1.toNat] v
  obtain ⟨st', hs, ha⟩ := h.save_at (List.getElem?_eq_getElem hil) hx
  refine ⟨st', x', ?_, hcell, ha, fun _ q hq => Optimizer.ConstFold.Storage.find_save_other hs q hq⟩
  show TRun.assign _ _ σ = _
  simp only [TRun.assign, Src.valueT, bind, Except.bind, pure, Except.pure, hv,
    resolve_cell hr h hm hi hil, Storage.write, SVal.isPrim, Ty.isPrimitive, if_true, hs, TRes.ofOpt]

/-- `a[i][2][0]` read. -/
theorem read_cell (hr : C.rootType n = some (.ref (.array (Row m))))
    {L S : List (SVal (Row m))} (h : Arr σ.storage (.ofRoot n hr) L S) (hm : 2 < m)
    {iv : Val C Γ .uint} {i : PrimTy.uint.Denote} (hi : iv.evalT σ = .ok i)
    {x : SVal (Row m)} (hx : L[i.1.toNat]? = some x) :
    (Val.read (cellLoc hr iv)).evalT σ = .ok (cell x) := by
  simp only [Val.evalT, resolve_cell hr h hm hi (List.getElem?_eq_some_iff.1 hx).1, bind, Except.bind,
    h.find_at hx, find_cell hm, TRes.ofOpt, pure, Except.pure]
  rfl

/-- `delete a;`: no live element left, the old ones reset past the end. -/
theorem run_delete (hr : C.rootType n = some (.ref (.array E))) (h : Arr σ.storage (.ofRoot n hr) L S) :
    ∃ st', Stmt.run σ (.delete (.root n hr)) = .ok ⟨σ.withStorage st', List.prefix_refl _⟩ ∧
      Arr st' (.ofRoot n hr) [] (L.map SVal.defaultOf ++ S) ∧ Frame σ.storage st' n := by
  obtain ⟨hn, h⟩ := h
  obtain ⟨st', hs⟩ := Storage.save_of_find h (SVal.defaultOf (.array (SVec.ofList L) (SList.ofList S) hn))
  refine ⟨st', ?_, ⟨SVal.zero_lt_bound, ?_⟩, fun _ q hq =>
    Optimizer.ConstFold.Storage.find_save_other hs q hq⟩
  · show TRun.delete _ σ = _
    simp only [TRun.delete, Loc.resolveT, Storage.delete, h, Option.bind_some, bind, Except.bind,
      hs, TRes.ofOpt, pure, Except.pure]
  · rw [Storage.find_save_same hs, SVal.defaultOf_array, SVec.toList_defaultOf, SVec.toList_ofList,
      SList.toList_ofList]
    rfl

/-! ## Runs -/

/-- The run returns a state with `Q`, or panics and `P`. -/
def Res {H : HTy} (r : TRes (Out C H Γ)) (Q : State C Γ → Prop) (P : Prop) : Prop :=
  match r with
  | .ok o => Q o.st
  | .error e => e = .panic ∧ P

/-- The run returns a state with `Q`. -/
abbrev Ends {H : HTy} (r : TRes (Out C H Γ)) (Q : State C Γ → Prop) : Prop := Res r Q False

theorem Ends.out {H : HTy} {r : TRes (Out C H Γ)} {Q : State C Γ → Prop} (h : Ends r Q) :
    ∃ o, r = .ok o ∧ Q o.st := by
  cases r with
  | ok o => exact ⟨o, rfl, h⟩
  | error e => exact h.2.elim

theorem Res.step {s : Stmt C Γ Γ₁} {p : Prog C Γ₁ Γ₂} {Q : State C Γ₂ → Prop} {P : Prop} {o}
    (h : Stmt.run σ s = .ok o) (hk : Res (Prog.run o.st p) Q P) : Res (Prog.run σ (.cons s p)) Q P := by
  rw [Prog.run_cons_ok h]
  cases hp : Prog.run o.st p <;> rw [hp] at hk <;> exact hk

theorem iterN_count {α : Type} {body : α → TRes α} {c : α → TRes Bool} {P : Nat → α → Prop}
    {N : Nat} (hs : ∀ k a, k < N → P k a → ∃ a', TLoop.step body c a = .inl a' ∧ P (k + 1) a')
    (he : ∀ a, P N a → TLoop.step body c a = .inr (.ok a)) (d : Nat) :
    ∀ k a, k + d = N → P k a → ∃ a', TLoop.iterN body c (d + 1) a = .inr (.ok a') ∧ P N a' := by
  induction d with
  | zero => intro k a hk ha; obtain rfl : k = N := hk; exact ⟨a, by rw [TLoop.iterN, he a ha], ha⟩
  | succ d ih =>
    intro k a hk ha
    obtain ⟨a₁, h₁, ha₁⟩ := hs k a (by omega) ha
    obtain ⟨a', h', hP⟩ := ih (k + 1) a₁ (by omega) ha₁
    exact ⟨a', by rw [TLoop.iterN, h₁]; exact h', hP⟩

/-- A loop that goes on for `N` iterations, `P k` at the head of the `k`-th. -/
theorem run_loop_count {a : LoopAnn C Γ} {c : Val C Γ .bool}
    {body : Prog C Γ Γ₁} {P : Nat → State C Γ → Prop} {N : Nat} (h0 : P 0 σ)
    (hc : ∀ k τ, P k τ → c.evalT τ = .ok (decide (k < N) : Bool))
    (hb : ∀ k τ, k < N → P k τ → Ends (Prog.run τ body) fun τ' => P (k + 1) (τ'.drop body.ext)) :
    Ends (Stmt.run σ (.loop a c body)) (P N) := by
  have key := iterN_count (N := N) (P := fun k (o : Out C σ.H Γ) => P k o.st)
    (c := fun o : Out C σ.H Γ => c.evalT o.st)
    (body := fun o : Out C σ.H Γ => (Prog.run o.st body).map fun o' =>
      ⟨o'.st.drop body.ext, o.ext.trans o'.ext⟩)
    (fun k o hk hP => by
      obtain ⟨o', ho', hP'⟩ := (hb k o.st hk hP).out
      refine ⟨⟨o'.st.drop body.ext, o.ext.trans o'.ext⟩, ?_, hP'⟩
      simp only [TLoop.step, hc k o.st hP, hk, decide_true, ho', Except.map])
    (fun o hP => by simp only [TLoop.step, hc N o.st hP, Nat.lt_irrefl, decide_false])
    N 0 ⟨σ, List.prefix_refl _⟩ (Nat.zero_add _) h0
  obtain ⟨o, ho, hP⟩ := key
  rw [Stmt.run_loop, TLoop.run_of_iterN ho]
  exact hP

/-- `uint[3][m]` copies are plain values. -/
theorem overlay_row (o v : SVal (Row m)) : o.overlay v = v :=
  overlay_fixed_eq (overlay_fixed_eq SVal.overlay_prim') o v

/-- **Control**: after `a[1] = a[3];` a write to `a[3][2][0]` leaves
`a[1][2][0]`: the copy is a value, not an alias. -/
theorem write_after_copy (hr : C.rootType n = some (.ref (.array (Row m)))) (hm : 2 < m)
    {L S : List (SVal (Row m))} (h : Arr σ.storage (.ofRoot n hr) L S) (hl : 3 < L.length)
    (v : Int) (hv : PrimTy.uint.inRange v = true) {hc} :
    Ends (Prog.run σ (.cons (.assign (elemLoc hr (lit 1)) (.copy (.loc (elemLoc hr (lit 3))) hc))
      (.cons (.assign (cellLoc hr (lit 3)) (.val (lit v hv))) .nil))) fun τ =>
        (Val.read (cellLoc hr (lit 3))).evalT τ = .ok (u v hv) ∧
        (Val.read (cellLoc hr (lit 1))).evalT τ = (Val.read (cellLoc hr (lit 3))).evalT σ := by
  have hx := List.getElem?_eq_getElem hl
  have h1 : 1 < L.length := Nat.lt_trans (by decide) hl
  obtain ⟨st₁, h₁, -, -, ha₁, -⟩ := copy_elements (r := .ofRoot n hr) (b := .loc (.root n hr)) rfl h
    overlay_row (iv := lit 1) (i := u 1) (jv := lit 3) (j := u 3) rfl rfl h1 hx (hc := hc)
  obtain ⟨st₂, y, h₂, hy, ha₂, -⟩ := run_cell (σ := σ.withStorage st₁) hr ha₁ hm (iv := lit 3)
    (i := u 3) (vv := lit v hv) (v := u v hv) rfl rfl (by rw [List.length_set]; exact hl)
  refine Res.step h₁ (Res.step h₂ ⟨?_, ?_⟩)
  · exact hy ▸ read_cell (σ := σ.withStorage st₂) hr ha₂ hm (i := u 3) rfl
      (List.getElem?_set_self (by rw [List.length_set]; exact hl))
  · exact (read_cell (σ := σ.withStorage st₂) hr ha₂ hm (i := u 1) rfl
      ((List.getElem?_set_ne (by decide)).trans (List.getElem?_set_self h1))).trans
      (read_cell hr h hm (i := u 3) rfl hx).symm

/-! ## The contract -/

open SolkeyOpen.SolcArrayMembers

abbrev large : SRef SolcArrayMembers (.ref (.array (Row 90))) := .ofRoot "copyLarge" rfl
abbrev small : SRef SolcArrayMembers (.ref (.array (Row 3))) := .ofRoot "copySmall" rfl

theorem rootNe : ("copyLarge" : Name) ≠ "copySmall" := by decide

/-- The head of the push loop after `k` rounds from two empty arrays, `S` and
`S'` their slots past the end at the start. -/
def Head (S : List (SVal (Row 90))) (S' : List (SVal (Row 3))) (k : Nat)
    (τ : State SolcArrayMembers [.val .uint]) : Prop :=
  k ≤ 7 ∧ (TEnv.get .here τ.env : PrimTy.uint.Denote).1 = (k : Int) ∧
    Arr τ.storage large ((List.range k).map (slotAt _ S)) (S.drop k) ∧
    Arr τ.storage small ((List.range k).map (slotAt _ S')) (S'.drop k)

/-- `for (uint i = 0; i < 7; i++) { copyLarge.push(); copySmall.push(); }` from two empty arrays. -/
theorem run_pushes {a} {hl hs h₁ h₂ h₃ h₄ h₅} {σ : State SolcArrayMembers [.val .uint]}
    {S : List (SVal (Row 90))} {S' : List (SVal (Row 3))} (h : Head S S' 0 σ) :
    Ends (Stmt.run σ (.loop a (.binop .lt h₁ h₂ (.simple (.local .here)) (lit 7))
      (.cons (.push (.loc (.root "copyLarge" hl)) (none (α := Src _ _ (Row 90))) h₃)
        (.cons (.push (.loc (.root "copySmall" hs)) (none (α := Src _ _ (Row 3))) h₄)
          (.cons (.incDec .postInc h₅ (.local .here)) .nil))))) (Head S S' 7) := by
  refine run_loop_count (P := Head S S') h (fun k τ ⟨_, hv, _⟩ => ?_) fun k τ hk ⟨_, hv, hL, hS⟩ => ?_
  · show Except.ok (decide ((TEnv.get .here τ.env : PrimTy.uint.Denote).1 < 7)) = _
    rw [hv]
    simp only [Except.ok.injEq, decide_eq_decide]
    omega
  · obtain ⟨st₁, h₁, hL₁, hf₁⟩ := run_push (hp := h₃) (b := .loc (.root "copyLarge" hl)) rfl hL (by omega)
    obtain ⟨st₂, h₂, hS₂, hf₂⟩ := run_push (hp := h₄) (σ := τ.withStorage st₁)
      (b := .loc (.root "copySmall" hs)) rfl (hS.frame hf₁ rootNe.symm) (by omega)
    have hr : PrimTy.uint.inRange ((k + 1 : Nat) : Int) = true := lenU_inRange (by omega)
    refine Res.step h₁ (Res.step h₂ (Res.step (o := ⟨(τ.withStorage st₂).setLocal .here
      (⟨((k + 1 : Nat) : Int), hr⟩ : PrimTy.uint.Denote), List.prefix_refl _⟩) ?_
      ⟨by omega, rfl, hL₁.frame hf₂ rootNe, hS₂⟩))
    show TRun.incDec .postInc _ (τ.withStorage st₂) = _
    have hb : bumpT .postInc .uint (PrimTy.key (TEnv.get .here (τ.withStorage st₂).env : PrimTy.uint.Denote)) =
        some (⟨((k + 1 : Nat) : Int), hr⟩ : PrimTy.uint.Denote) := by
      show PrimTy.ofInt? .uint ((TEnv.get .here τ.env : PrimTy.uint.Denote).1 + 1) = _
      rw [hv, show (k : Int) + 1 = ((k + 1 : Nat) : Int) from rfl]
      simp only [PrimTy.ofInt?, hr, dite_true]
    simp only [TRun.incDec, OpLoc.bumpT, hb, TRes.ofOpt, bind, Except.bind, pure, Except.pure]

/-- `x * 0x100 | y`, checked. -/
def orShift (x y : PrimTy.uint.Denote) : TRes PrimTy.uint.Denote := do
  let t ← TRes.ofOpt (BinOp.evalT .mul (p := .uint) rfl x (u 256))
  TRes.ofOpt (BinOp.evalT .bor (p := .uint) rfl t y)

theorem eval_orShift {a b : Val C Γ .uint} {A : TRes PrimTy.uint.Denote}
    {y : PrimTy.uint.Denote} (ha : a.evalT σ = A) (hb : b.evalT σ = .ok y) {h₁ h₂ h₃ h₄} :
    (Val.binop (p := .uint) .bor h₁ h₂ (.binop (p := .uint) .mul h₃ h₄ a (lit 256)) b).evalT σ =
      A.bind (orShift · y) := by
  subst ha
  simp only [Val.evalT, hb]
  cases a.evalT σ with
  | error e => rfl
  | ok x =>
    simp only [bind, Except.bind, orShift, BinOp.shortT, Simple.evalT]
    cases TRes.ofOpt (BinOp.evalT .mul (p := .uint) h₃ x (u 256)) <;> rfl

/-- `r` as the program computes it, `s` the value of `copySmall[1][2][0]` and
the other three `2`. -/
def rOf (s : PrimTy.uint.Denote) : TRes PrimTy.uint.Denote :=
  ((orShift (u 2) s).bind (orShift · (u 2))).bind (orShift · (u 2))

/-- **The four values that enter `r`**, from the lists the pushes, the writes
and the copies leave: `2`, what the third push of `copySmall` exposed, `2`, `2`.
`run_body` computes `r` from them, as `rOf` of the second. -/
theorem four_values {τ : State SolcArrayMembers Γ} {S T : List (SVal (Row 90))}
    {S' T' : List (SVal (Row 3))} {x : SVal (Row 90)} {y : SVal (Row 3)}
    (hx : cell x = u 2) (hy : cell y = u 2)
    (hL : Arr τ.storage large ((((List.range 7).map (slotAt _ S)).set 3 x).set 1 x) T)
    (hS : Arr τ.storage small ((((List.range 7).map (slotAt _ S')).set 3 y).set 1 (slotAt _ S' 2)) T') :
    (Val.read (cellLoc (n := "copySmall") (m := 3) rfl (lit 3))).evalT τ = .ok (u 2) ∧
    (Val.read (cellLoc (n := "copySmall") (m := 3) rfl (lit 1))).evalT τ =
      .ok (cell (slotAt _ S' 2)) ∧
    (Val.read (cellLoc (n := "copyLarge") (m := 90) rfl (lit 3))).evalT τ = .ok (u 2) ∧
    (Val.read (cellLoc (n := "copyLarge") (m := 90) rfl (lit 1))).evalT τ = .ok (u 2) :=
  ⟨hy ▸ read_cell rfl hS (by decide) (iv := lit 3) rfl (x := y) rfl,
    read_cell rfl hS (by decide) (iv := lit 1) rfl (x := slotAt _ S' 2) rfl,
    hx ▸ read_cell rfl hL (by decide) (iv := lit 3) rfl (x := x) rfl,
    hx ▸ read_cell rfl hL (by decide) (iv := lit 1) rfl (x := x) rfl⟩

/-- With clean slots `r` is `0x02000202`. -/
theorem rOf_zero : rOf (u 0) = .ok (u 0x02000202) := rfl

/-- `copySmall[2][2][0]`, read past the end where the array is empty. -/
def stale (st : Storage SolcArrayMembers) : PrimTy.uint.Denote :=
  SVal.wordOf (st.find (small.append (.at (u 2) (cellPath 3))))

theorem stale_eq {st : Storage SolcArrayMembers} {S : List (SVal (Row 3))} (h : Arr st small [] S) :
    cell (slotAt _ S 2) = stale st := by
  obtain ⟨hn, h⟩ := h
  rw [stale, Storage.find_append, h, Option.bind_some, SVal.find_at, SVec.toList_ofList,
    SList.toList_ofList, List.nil_append]
  show cell ((S[(u 2).1.toNat]?).getD (SVal.dflt _)) = _
  cases S[(u 2).1.toNat]? with
  | none => decide +kernel
  | some x => rfl

/-- Both arrays empty. -/
def Empty (st : Storage SolcArrayMembers) : Prop := (∃ S, Arr st large [] S) ∧ ∃ S, Arr st small [] S

/-- The function's body. -/
abbrev body := call_part% 2 copyIncludingArray_obligation

/-- **The body from two empty arrays**, where `rOf` of the stale value does not
overflow and is `r`: if `r` is `0x02000202` it returns with that in its local `r`
and both arrays empty again, otherwise it panics. -/
theorem run_body {σ : State SolcArrayMembers []} (he : Empty σ.storage) {r : PrimTy.uint.Denote}
    (hr : rOf (stale σ.storage) = .ok r) :
    Res (Prog.run σ body) (fun τ => r = u 0x02000202 ∧ TEnv.get .here τ.env = r ∧
      Empty τ.storage) (r ≠ u 0x02000202) := by
  obtain ⟨⟨S, hL⟩, S', hS⟩ := he
  rw [← stale_eq hS] at hr
  refine Res.step (o := ⟨σ, List.prefix_refl _⟩) ?_ ?_
  · obtain ⟨_, hl⟩ := hL.len
    obtain ⟨_, hs⟩ := hS.len
    show TRun.require _ σ = _
    simp only [TRun.require, Val.evalT, SPath.resolveT, Loc.resolveT, bind, Except.bind, pure,
      Except.pure, hl, hs, TRes.ofOpt]
    rfl
  refine Res.step (o := ⟨State.push (t := .val .uint) σ (u 0), List.prefix_refl _⟩) rfl ?_
  obtain ⟨⟨τ, e⟩, h₀, -, -, hL, hS⟩ := (run_pushes (S := S) (S' := S')
    (σ := State.push (t := .val .uint) σ (u 0)) ⟨by decide, rfl, hL, hS⟩).out
  refine Res.step h₀ ?_
  obtain ⟨st₁, x, h₁, hx, hL₁, hf₁⟩ := run_cell (iv := lit 3) (i := u 3) (vv := lit 2) rfl hL
    (by decide) rfl rfl (by simp; decide)
  obtain ⟨st₂, h₂, -, -, hL₂, hf₂⟩ := copy_elements (σ := τ.withStorage st₁) (r := large)
    (b := .loc (.root "copyLarge" rfl)) rfl hL₁ overlay_row (iv := lit 1) (i := u 1) (jv := lit 3)
    rfl rfl (by simp; decide) (x := x) rfl
  obtain ⟨st₃, y, h₃, hy, hS₃, hf₃⟩ := run_cell (σ := τ.withStorage st₂) (iv := lit 3) (i := u 3)
    (vv := lit 2) rfl ((hS.frame hf₁ rootNe.symm).frame hf₂ rootNe.symm) (by decide) rfl rfl
    (by simp; decide)
  obtain ⟨st₄, h₄, -, -, hS₄, hf₄⟩ := copy_elements (σ := τ.withStorage st₃) (r := small)
    (b := .loc (.root "copySmall" rfl)) rfl hS₃ overlay_row (iv := lit 1) (i := u 1) (jv := lit 2)
    rfl rfl (by simp; decide) (x := slotAt _ S' 2) rfl
  have hL₄ := (hL₂.frame hf₃ rootNe).frame hf₄ rootNe
  refine Res.step h₁ (Res.step h₂ (Res.step h₃ (Res.step h₄ ?_)))
  obtain ⟨r₁, r₂, r₃, r₄⟩ := four_values (τ := τ.withStorage st₄) hx hy hL₄ hS₄
  refine Res.step (o := ⟨State.push (t := .val .uint) (τ.withStorage st₄) r, List.prefix_refl _⟩) ?_ ?_
  · show TRun.declLocal .uint (some _) (τ.withStorage st₄) = _
    simp only [TRun.declLocal]
    rw [eval_orShift (eval_orShift (eval_orShift r₁ r₂) r₃) r₄]
    exact congrArg (fun v : TRes PrimTy.uint.Denote => v.bind _) hr
  obtain ⟨st₅, h₅, hS₅, hf₅⟩ := run_delete
    (σ := State.push (t := .val .uint) (τ.withStorage st₄) r) (n := "copySmall") rfl hS₄
  obtain ⟨st₆, h₆, hL₆, hf₆⟩ := run_delete
    (σ := (State.push (t := .val .uint) (τ.withStorage st₄) r).withStorage st₅)
    (n := "copyLarge") rfl (hL₄.frame hf₅ rootNe)
  refine Res.step h₅ (Res.step h₆ ?_)
  have hE : Empty st₆ := ⟨⟨_, hL₆⟩, _, hS₅.frame hf₆ rootNe.symm⟩
  by_cases hrv : r = u 0x02000202
  · subst hrv
    exact Res.step (o := ⟨_, List.prefix_refl _⟩) rfl ⟨rfl, rfl, hE⟩
  · have ha : Stmt.run ((State.push (t := .val .uint) (τ.withStorage st₄) r).withStorage st₆)
        (.assert (.binop .eqB rfl rfl (.simple (.local .here)) (lit 0x02000202))) =
        .error .panic := by
      show (if boolT (decide (r.1 = 0x02000202) : Bool) then _ else _ : TRes _) = _
      rw [show decide (r.1 = (0x02000202 : Int)) = false from
        decide_eq_false fun h => hrv (Subtype.ext h)]
      rfl
    exact (Taclets.LoopRun.run_cons_error ha).symm ▸ ⟨rfl, hrv⟩

/-! ### The verdict -/

theorem find_arr (st : Storage C) (hr : C.rootType n = some (.ref (.array E))) :
    ∃ L S, Arr st (.ofRoot n hr) L S := by
  have h : st.find (.ofRoot n hr) = some (st.get hr) := SVal.find_nil _
  cases hv : st.get hr with | @array _ k e sh hn =>
  rw [hv] at h
  have key : ∀ {k' : Nat} (e' : SVec E k') (hn' : k' < 2 ^ 256), k' = k → e'.toList = e.toList →
      SVal.array e sh hn = SVal.array e' sh hn' := by
    intro k' e' hn' hk he
    subst hk
    rw [SVec.eq_of_toList_eq _ _ he]
  refine ⟨e.toList, sh.toList, by rw [SVec.length_toList]; exact hn, h.trans ?_⟩
  rw [SList.ofList_toList]
  exact congrArg some (key _ _ (SVec.length_toList e) (SVec.toList_ofList _))

/-- Where an array is not empty the `require` reverts. -/
theorem empty_or_revert (σ : State SolcArrayMembers []) :
    Empty σ.storage ∨ Prog.run σ body = .error .revert := by
  obtain ⟨L, S, hL⟩ := find_arr σ.storage (n := "copyLarge") (E := Row 90) rfl
  obtain ⟨L', S', hS⟩ := find_arr σ.storage (n := "copySmall") (E := Row 3) rfl
  by_cases h : L = [] ∧ L' = []
  · obtain ⟨rfl, rfl⟩ := h; exact .inl ⟨⟨S, hL⟩, S', hS⟩
  · refine .inr (Taclets.LoopRun.run_cons_error ?_)
    obtain ⟨p, hl⟩ := hL.len
    obtain ⟨q, hs⟩ := hS.len
    show TRun.require _ σ = _
    simp only [TRun.require, Val.evalT, SPath.resolveT, Loc.resolveT, bind, Except.bind, pure,
      Except.pure, hl, hs, TRes.ofOpt]
    cases L <;> cases L' <;> first | rfl | exact absurd ⟨rfl, rfl⟩ h

/-- The obligation at a state, by the body's run there. -/
theorem holds_iff (σ : State SolcArrayMembers []) :
    holds σ copyIncludingArray_obligation ↔ (σ.tx.msgValue = u 0 →
      Modality.box.afterRunTR (fun _ => True) (Prog.run σ body)) := by
  show (some σ.tx.msgValue = some (u 0) → Modality.box.afterRunTR (fun _ => True)
    (Prog.runFrames σ (.cons (.call "copyIncludingArray" .nil (.rets .nil) body) .nil) .nil)) ↔ _
  rw [Option.some.injEq]
  have hc : Stmt.run σ (.call "copyIncludingArray" .nil (.rets .nil) body) =
      (Prog.run σ body).bind _ := rfl
  refine imp_congr_right fun _ => ?_
  unfold Prog.runFrames
  cases h : Prog.run σ body with
  | ok o =>
    rw [h] at hc
    rw [Prog.run_cons_ok hc]
    exact ⟨fun _ => ⟨trivial, nofun⟩, fun _ => ⟨trivial, nofun⟩⟩
  | error e =>
    rw [h] at hc
    rw [Taclets.LoopRun.run_cons_error hc]
    constructor <;> exact fun h => ⟨h.1, fun he => h.2 (by cases he; rfl)⟩

/-- **From two empty arrays with stale value `0`** the body returns, its local
`r` is `0x02000202`, and both arrays are empty after the two deletes. -/
theorem empty_after {σ : State SolcArrayMembers []} (he : Empty σ.storage)
    (h : stale σ.storage = u 0) :
    Ends (Prog.run σ body) fun τ => TEnv.get .here τ.env = u 0x02000202 ∧
      τ.storage.len large = some (u 0) ∧ τ.storage.len small = some (u 0) := by
  have hb := run_body he (r := u 0x02000202) (by rw [h]; exact rOf_zero)
  revert hb
  cases Prog.run σ body with
  | ok o => exact fun ⟨_, hr, ⟨_, hL⟩, _, hS⟩ => ⟨hr, hL.len.choose_spec, hS.len.choose_spec⟩
  | error e => exact fun hb => absurd rfl hb.2

/-- The obligation holds where the stale `copySmall[2][2][0]` is `0`. -/
theorem holds_of_stale {σ : State SolcArrayMembers []} (h : stale σ.storage = u 0) :
    holds σ copyIncludingArray_obligation := by
  rw [holds_iff]
  intro _
  rcases empty_or_revert σ with he | hr
  · obtain ⟨o, ho, -⟩ := (empty_after he h).out
    rw [ho]; exact ⟨trivial, nofun⟩
  · rw [hr]; exact ⟨trivial, nofun⟩

/-- Clean tails make the stale value `0`. -/
theorem stale_of_clean {st : Storage SolcArrayMembers} (he : Empty st)
    (h : TSto.CleanTails st.obs) : stale st = u 0 := by
  obtain ⟨-, S, hn, hS⟩ := he
  have hl : st.obs.len (.ref small) = 0 := by
    show SVal.lenOf ((st.get _).findM _) = 0
    rw [Storage.find] at hS
    rw [← SVal.find_eq_findM, hS]; rfl
  have := h.1 (small.append (.at (u 2) (cellPath 3)))
    ⟨_, small, u 2, cellPath 3, trivial, by rw [hl]; exact Nat.zero_le _, rfl⟩
  rw [stale, Storage.find, SVal.find_eq_findM]
  exact this

/-- **The obligation is valid under clean tails**, every array's slots past its
end at their defaults. -/
theorem valid_clean : ValidTail .clean copyIncludingArray_obligation := by
  intro σ hσ
  rcases empty_or_revert σ with he | hr
  · exact holds_of_stale (stale_of_clean he (holds_cleanTail.1 hσ))
  · rw [holds_iff, hr]; exact fun _ => ⟨trivial, nofun⟩

/-- A row whose `[2][0]` is `7`. -/
def staleRow : SVal (Row 3) :=
  .fixed (.cons (SVal.dflt _) (.cons (SVal.dflt _) (.cons
    (.fixed (.cons (.prim (u 7)) (.cons (.prim (u 0)) (.cons (.prim (u 0)) .nil)))) .nil)))

/-- Both arrays empty, `staleRow` third past the end of `copySmall`. -/
def dirty : Storage SolcArrayMembers :=
  .cons (SVal.dflt (.ref (.array (Row 90)))) (.cons
    (.array .nil (.ofList [SVal.dflt _, SVal.dflt _, staleRow]) SVal.zero_lt_bound) .nil)

/-- The countermodel. -/
def witness : State SolcArrayMembers [] := State.ofStorage dirty

/-- It is a storage `wt(storage)` accepts. -/
theorem dirty_wt : dirty.wtB = true := by decide +kernel

/-- `assert(r == 0x02000202)` panics from `witness`. -/
theorem run_witness : Prog.run witness body = .error .panic := by
  have hb := run_body (σ := witness) (r := u 0x02070202)
    ⟨⟨[], SVal.zero_lt_bound, rfl⟩, _, SVal.zero_lt_bound, rfl⟩
    (by rw [show stale witness.storage = u 7 by decide +kernel]; rfl)
  revert hb
  cases Prog.run witness body with
  | ok o => exact fun hb => absurd hb.1 (by decide)
  | error e => exact fun hb => by rw [hb.1]

/-- **The obligation is not valid.** -/
theorem not_valid : ¬ copyIncludingArray_obligation.Valid := fun h => by
  have h := (holds_iff witness).1 (h witness) rfl
  rw [run_witness] at h
  exact h.2 rfl

end Solidity.Examples.TotalSpecs.OpenArrayCopy

/-- info: 'Solidity.Examples.TotalSpecs.OpenArrayCopy.push_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.TotalSpecs.OpenArrayCopy.push_loop
/-- info: 'Solidity.Examples.TotalSpecs.OpenArrayCopy.copy_elements' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.TotalSpecs.OpenArrayCopy.copy_elements
/-- info: 'Solidity.Examples.TotalSpecs.OpenArrayCopy.write_after_copy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.TotalSpecs.OpenArrayCopy.write_after_copy
/-- info: 'Solidity.Examples.TotalSpecs.OpenArrayCopy.four_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.TotalSpecs.OpenArrayCopy.four_values
/-- info: 'Solidity.Examples.TotalSpecs.OpenArrayCopy.empty_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.TotalSpecs.OpenArrayCopy.empty_after
/-- info: 'Solidity.Examples.TotalSpecs.OpenArrayCopy.valid_clean' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.TotalSpecs.OpenArrayCopy.valid_clean
/-- info: 'Solidity.Examples.TotalSpecs.OpenArrayCopy.not_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.TotalSpecs.OpenArrayCopy.not_valid
