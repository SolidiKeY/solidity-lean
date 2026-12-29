import Solidity.Syntax.Elab.InlineSliceOpen

/-!
# Slice opening from no view: the depth does not matter

`inlineSliceOpen` (`Syntax/Elab/InlineSliceOpen.lean`) runs the partial `sliceOpen` and `sliceNode`
from an empty list of views; `Syntax/Elab/SliceOpenTotal.lean` cuts that family at a depth.
* `family_no_view`: the landed family keeps an empty list of views empty, at any depth.
* `nest 1` measures how deep conditional operators and slices nest. From no view, output, flags
  and state agree at all depths past it (`nodeF_agree`), or past it plus one (`openF_agree`,
  `viewF_agree`).
* `defining_equations`: there the family satisfies the equations of the partial bodies.
* `inlineSliceOpenV2`, total, over the restated family with `slicePackV2` as packing: its raw
  equation, the same result at any larger depth.

**The premise on packing.** The landed family calls `slicePack`, itself `partial`: the kernel
has no equation that bounds what it returns, which the map then visits. So the family is restated
over any packing function (`openF`, `viewF`, `nodeF`; the landed one at `slicePack`), and the
depth theorems assume that packing nests no deeper (`Packs`). This is proved for the total
`slicePackV2`, so the theorems on `inlineSliceOpenV2` have no premise; `landed_depth`, on the
landed family, keeps `Packs 1 slicePack` explicit.

**The cut of `RawExpr.mapM`** is another one, and is reached from no view: a `#slice` without
three arguments is packed as itself, and each copy is mapped again (`malformed_copies`).

**Not proved.** The kernel cannot prove `inlineSliceOpen` equal to `inlineSliceOpenV2`, as it
cannot unfold the partial functions. The last section compares them by evaluation only; nothing
here assumes that they are equal.
-/

namespace Solidity.SliceOpenDepth

open Semantics SliceOpenTotal
variable {w : Nat}

/-- The type of `slicePack`. -/
abbrev Pack := List (String × SliceView) → RawExpr → RawExpr
/-- The type of `sliceOpen`. -/
abbrev Opener := String → RawExpr → RawExpr → RawExpr → SliceM (Option SliceView)
variable {pack : Pack}

/-- The body of the partial `sliceViewOf?`, its call of `sliceOpen` a parameter. -/
def viewBody (opn : Opener) : RawExpr → SliceM (Option SliceView)
  | .name x => return lookupBy x (← getThe SliceSt).1
  | .call "#slice" [b, i, j] => do
    let (_, _, k, _) ← getThe SliceSt
    modifyThe SliceSt fun (vs, origins, _, pre) => (vs, origins, k + 1, pre)
    opn s!"slice{k}" b i j
  | _ => pure none
/-- The body of the partial `sliceNode`, its calls of partial functions parameters. -/
def nodeBody (pack : Pack) (view : RawExpr → SliceM (Option SliceView))
    (node : RawExpr → SliceM RawExpr) (e : RawExpr) : SliceM RawExpr := do
  let views := (← getThe SliceSt).1
  match e with
  | .assign l r =>
    let descriptors := views.map (·.1)
    let origins := (← getThe SliceSt).2.1
    let readonly := descriptors ++ origins
    let forbidden := match l with
      | .name x => descriptors.contains x || (origins.contains x && !r.calldataPlace origins)
      | _ => l.sliceTarget readonly
    if forbidden then return sliceRefuse "written or rebound through a calldata local"
    return e
  | .opAssign _ l _ | .incDec _ l =>
    if l.sliceTarget ((views.map (·.1)) ++ (← getThe SliceSt).2.1) then
      return sliceRefuse "written or rebound through a calldata local"
    return e
  | .index v k =>
    if !sliceViewish views v then return e
    if v matches .call "#slice" _ then return .call "#sliceAt" [pack views v, k]
    let some sv ← view v | return sliceRefuse "whose base or bounds are not read here"
    return .index (.name sv.base) (.call "#sliceIndex"
      [sv.off, sv.len, k, .field (.name sv.base) "length"])
  | .ternary c a b => do
    let c ← c.mapM node
    let (a, b) ← sliceCond do pure (← a.mapM node, ← b.mapM node)
    return .ternary c a b
  | .binop op a b =>
    if !(op matches .and | .or) then return e
    let a ← a.mapM node
    let b ← sliceCond (b.mapM node)
    return .binop op a b
  | .field v "length" =>
    if !sliceViewish views v then return e
    if v matches .call "#slice" _ then return .call "#sliceLength" [pack views v]
    let some sv ← view v | return sliceRefuse "whose base or bounds are not read here"
    return sv.len
  | .call "abi.decode" (v :: rest) =>
    if !sliceViewish views v then return e
    if v matches .call "#slice" _ then return .call "#sliceDecode" (pack views v :: rest)
    let some sv ← view v | return sliceRefuse "whose base or bounds are not read here"
    return .call "abi.decode" (.call sliceViewName [.name sv.base, sv.off, sv.len] :: rest)
  | .call "#slice" _ => return .call "#sliceCopy" [pack views e]
  | .name x =>
    if (lookupBy x views).isSome then return .call "#sliceCopy" [pack views e]
    return e
  | e => pure e
mutual
/-- `sliceOpenF`, packing with `pack`. -/
def openF (pack : Pack) : Nat → Opener
  | 0, _, _, _, _ => pure none
  | n + 1, t, b, i, j => ElabSliceOpen.openWith (openF pack n) (nodeF pack n) t b i j
/-- `sliceViewOfF?`, packing with `pack`. -/
def viewF (pack : Pack) : Nat → RawExpr → SliceM (Option SliceView)
  | 0, _ => pure none
  | n + 1, e => viewBody (openF pack n) e
/-- `sliceNodeF`, packing with `pack`. -/
def nodeF (pack : Pack) : Nat → RawExpr → SliceM RawExpr
  | 0, _ => pure (sliceRefuse "nested past the elaborator's depth")
  | n + 1, e => nodeBody pack (viewF pack n) (nodeF pack n) e
end
/-- The landed family is the family over the partial `slicePack`. -/
theorem family_slicePack : ∀ n, openF slicePack n = sliceOpenF n ∧
    viewF slicePack n = sliceViewOfF? n ∧ nodeF slicePack n = sliceNodeF n
  | 0 => by
    refine ⟨?_, ?_, ?_⟩ <;> funext <;>
      simp only [openF, viewF, nodeF, sliceOpenF, sliceViewOfF?, sliceNodeF]
  | n + 1 => by
    obtain ⟨ho, hv, hn⟩ := family_slicePack n
    refine ⟨?_, ?_, ?_⟩
    · funext t b i j; rw [openF, sliceOpenF, ho, hn]
    · funext e; rw [viewF, ho]; unfold viewBody; split <;> first
        | rw [sliceViewOfF?_name] | rw [sliceViewOfF?_slice]
        | (rw [sliceViewOfF?_other] <;> assumption)
    · funext e; rw [nodeF, hv, hn]; unfold nodeBody sliceNodeF; rfl

/-! ## The measure, and runs that agree -/

mutual
/-- How deep conditional operators and slices nest, each counted `w`: `1` for the measure,
`0` for the facts that hold at every depth. All binary operators are counted. -/
def nest (w : Nat) : RawExpr → Nat
  | .field a _ | .unop _ a | .incDec _ a | .newArr _ a => nest w a
  | .index a b | .assign a b | .opAssign _ a b => max (nest w a) (nest w b)
  | .modular _ a b k => max (nest w a) (max (nest w b) (nest w k))
  | .ternary c a b => w + max (nest w c) (max (nest w a) (nest w b))
  | .binop _ a b => w + max (nest w a) (nest w b)
  | .call f as => (if f = "#slice" ∨ f = "#sliceRaw" then w else 0) + nestList w as
  | .named _ _ as | .tuple as => nestList w as
  | .num _ | .name _ | .bool _ | .env _ => 0
/-- `nest` of a list. -/
def nestList (w : Nat) : List RawExpr → Nat
  | [] => 0
  | e :: es => max (nest w e) (nestList w es)
end
theorem nest_zero (e : RawExpr) : nest 0 e = 0 := by
  induction e using nest.induct (motive_2 := fun as => nestList 0 as = 0) <;>
    simp_all [nest, nestList]
/-- The nesting of a slice's base and bounds. -/
def openNest (w : Nat) (b i j : RawExpr) : Nat := max (nest w b) (max (nest w i) (nest w j))
/-- From no view, packing nests no deeper: all that the proofs need of it. -/
def Packs (w : Nat) (pack : Pack) : Prop := ∀ e, nest w (pack [] e) ≤ nest w e
/-- From no view, `x` and `y` agree in output, flags and state; the output meets `P` and there
is still no view. -/
def Agree {α : Type} (P : α → Prop) (x y : SliceM α) : Prop :=
  ∀ u s, s.1 = [] → x u s = y u s ∧ P (x u s).1.1 ∧ (x u s).2.1 = []
@[inherit_doc Agree] abbrev Same {α : Type} (x y : SliceM α) : Prop := Agree (fun _ => True) x y
/-- `Agree`, on outputs that nest no deeper than `e`. -/
abbrev Within (w : Nat) (e : RawExpr) (x y : SliceM RawExpr) := Agree (nest w · ≤ nest w e) x y

theorem Agree.pure {α : Type} {P : α → Prop} {a : α} (h : P a) : Agree P (pure a) (pure a) :=
  fun _ _ hs => ⟨rfl, h, hs⟩
theorem Agree.bind {α β : Type} {P : α → Prop} {Q : β → Prop} {x y : SliceM α}
    {f g : α → SliceM β} (hx : Agree P x y) (hf : ∀ a, P a → Agree Q (f a) (g a)) :
    Agree Q (x >>= f) (y >>= g) := fun u s hs =>
  let ⟨he, hp, hv⟩ := hx u s hs
  let ⟨he', h⟩ := hf _ hp _ _ hv
  ⟨he'.trans (congrArg (fun r : (α × (Bool × Bool)) × SliceSt => g r.1.1 r.1.2 r.2) he), h⟩
theorem Agree.cond {α : Type} {P : α → Prop} {x y : SliceM α} (h : Agree P x y) :
    Agree P (sliceCond x) (sliceCond y) := fun u s hs =>
  let ⟨he, h⟩ := h (u.1, true) s hs
  ⟨congrArg (fun r : (α × (Bool × Bool)) × SliceSt => ((r.1.1, u), r.2)) he, h⟩
theorem Agree.get : Agree (fun s : SliceSt => s.1 = []) (getThe SliceSt) (getThe SliceSt) :=
  fun _ _ hs => ⟨rfl, hs, hs⟩
theorem Agree.modify (f : SliceSt → SliceSt) (h : ∀ s, (f s).1 = s.1) :
    Same (modifyThe SliceSt f) (modifyThe SliceSt f) :=
  fun _ s hs => ⟨rfl, trivial, (h s).trans hs⟩
theorem Agree.list {f g : RawExpr → SliceM RawExpr} : ∀ {as : List RawExpr},
    (∀ a, nest w a ≤ nestList w as → Within w a (f a) (g a)) →
    Agree (nestList w · ≤ nestList w as) (as.mapM f) (as.mapM g)
  | [], _ => by rw [List.mapM_nil, List.mapM_nil]; exact .pure (Nat.le_refl _)
  | a :: as, h => by
    rw [List.mapM_cons, List.mapM_cons]; rw [nestList] at h
    refine .bind (h a (by omega)) fun a' ha => .bind (Agree.list fun b hb => h b (by omega))
      fun as' has => .pure ?_
    rw [nestList, nestList]; omega

/-- Callbacks that agree below the nesting `k` do so through the map, whose output nests no
deeper than its input: the parts it visits are those of an output of the callback. -/
theorem Agree.mapM {k : Nat} {f g : RawExpr → SliceM RawExpr}
    (h : ∀ e, nest w e + w ≤ k → Within w e (f e) (g e)) : ∀ n e, nest w e + w ≤ k →
      Within w e (RawExpr.mapMFuel f n e) (RawExpr.mapMFuel g n e)
  | 0, _, _ => .pure (Nat.zero_le _)
  | n + 1, e, he => by
    rw [RawExpr.mapMFuel_succ, RawExpr.mapMFuel_succ]
    refine .bind (h e he) fun e' he' => ?_
    have ih := Agree.mapM h n
    have il : ∀ as, nestList w as + w ≤ k → Agree (nestList w · ≤ nestList w as)
        (as.mapM (RawExpr.mapMFuel f n)) (as.mapM (RawExpr.mapMFuel g n)) :=
      fun as has => .list fun a ha => ih a (by omega)
    cases e' <;> simp only [nest] at he' <;> dsimp only <;>
      (try refine .bind (il _ (by omega)) fun _ _ => ?_) <;>
      (iterate 3 (try refine .bind (ih _ (by omega)) fun _ _ => ?_)) <;>
      exact .pure (by simp only [nest]; omega)

/-- With no view, only a slice is read as one. -/
private theorem viewish_nil {e : RawExpr} (h : ¬ (!sliceViewish [] e) = true) :
    ∃ as, e = .call "#slice" as := by
  unfold sliceViewish at h; split at h <;> simp_all [lookupBy]

theorem Agree.nodeBody {pack : Pack} (hp : Packs w pack)
    {v v' : RawExpr → SliceM (Option SliceView)} {f g : RawExpr → SliceM RawExpr} (e : RawExpr)
    (h : ∀ x, nest w x + w ≤ nest w e → Within w x (f x) (g x)) :
    Within w e (nodeBody pack v f e) (nodeBody pack v' g e) := by
  have hr : ∀ why, nest w (sliceRefuse why) ≤ nest w e := fun why => by
    simp [sliceRefuse, sliceRefusedName, nest, nestList]
  have hm := fun x => Agree.mapM h (RawExpr.mapMSlack + x.fuel) x
  unfold SliceOpenDepth.nodeBody
  refine .bind .get fun s hs => ?_
  simp only [hs]
  split
  case h_1 | h_2 | h_3 =>
    refine .bind .get fun s hs => ?_
    split <;> (try split) <;> first | exact .pure (hr _) | exact .pure (Nat.le_refl _)
  case h_5 c a b =>
    simp only [nest] at hm ⊢
    exact .bind (hm c (by omega)) fun _ hc => .bind (P := fun p =>
      nest w p.1 ≤ nest w a ∧ nest w p.2 ≤ nest w b) (.cond (.bind (hm a (by omega)) fun _ ha =>
        .bind (hm b (by omega)) fun _ hb => .pure ⟨ha, hb⟩)) fun _ hab => .pure (by
          simp only [nest]; omega)
  case h_6 op a b =>
    have ha := hm a (by simp only [nest]; omega)
    have hb := hm b (by simp only [nest]; omega)
    cases op <;> first
      | exact .pure (Nat.le_refl _)
      | (refine .bind (.pure trivial (P := fun _ => True)) fun _ _ => .bind ha fun _ ha =>
          .bind (.cond hb) fun _ hb => .pure ?_
         simp only [nest]; omega)
  case h_9 as _ =>
    have := hp (.call "#slice" as)
    exact .pure (by simp [nest, nestList] at this ⊢; omega)
  case h_10 | h_11 => exact .pure (Nat.le_refl _)
  all_goals
    split
    · exact .pure (Nat.le_refl _)
    · obtain ⟨as, rfl⟩ := viewish_nil (by assumption)
      have := hp (.call "#slice" as)
      exact .pure (by simp [nest, nestList] at this ⊢; omega)

/-- `openWith` calls its first callback on a slice in the base, its second on the bounds. -/
theorem Agree.openWith {f g : RawExpr → SliceM RawExpr} {r r' : Opener} (t : String)
    (b i j : RawExpr)
    (hr : ∀ t b' i' j', openNest w b' i' j' + w ≤ nest w b → Same (r t b' i' j') (r' t b' i' j'))
    (hf : ∀ x, nest w x ≤ openNest w b i j → Within w x (f x) (g x)) :
    Same (ElabSliceOpen.openWith r f t b i j) (ElabSliceOpen.openWith r' g t b i j) := by
  have hm := fun x => Agree.mapM (w := w) (k := openNest w b i j + w)
    (fun e he => hf e (by omega)) (RawExpr.mapMSlack + x.fuel) x
  unfold ElabSliceOpen.openWith
  extract_lets t toEnd body base body'
  have hb (outer : SliceView) : Same (body outer) (body' outer) := by
    dsimp -zeta -zetaHave only [body, body']
    refine .bind (hm i (by unfold openNest; omega)) fun _ _ => ?_
    refine .bind (P := fun _ => True) ?_ fun _ _ =>
      .bind (.modify _ fun _ => rfl) fun _ _ => .pure trivial
    split
    · exact .pure trivial
    · exact fun u s hs => let h := hm j (by unfold openNest; omega) u s hs
        ⟨h.1, trivial, h.2.2⟩
  clear_value body body'
  have hbase := fun name : String => Agree.bind (.modify (fun (vs, origins, k, pre) =>
      (vs, origins, k, pre.push (.declMemory (.named "#sliceBase") name (some b)))) fun _ => rfl)
    fun _ _ => hb { base := name, off := .num 0, fin := .field (.name name) "length" }
  split
  case h_1 => exact .bind .get fun s _ => by split <;> first | exact hb _ | exact hbase _
  case h_2 | h_5 => first | exact hb _ | exact hbase _
  all_goals
    refine .bind (hr _ _ _ _ (by simp [nest, nestList, openNest]; omega)) fun v _ => ?_
    split <;> first | exact hb _ | exact .pure trivial

theorem Agree.viewBody {r r' : Opener} (e : RawExpr) (hr : ∀ t b i j,
      openNest w b i j + w ≤ nest w e → Same (r t b i j) (r' t b i j)) :
    Same (viewBody r e) (viewBody r' e) := by
  unfold SliceOpenDepth.viewBody
  split
  · exact .bind .get fun _ _ => .pure trivial
  · exact .bind .get fun _ _ => .bind (.modify _ fun _ => rfl) fun _ _ =>
      hr _ _ _ _ (by simp [nest, nestList, openNest]; omega)
  · exact .pure trivial

/-! ## No view is added, no depth past the nesting matters, and the partial equations hold -/

/-- At every depth and for any packing function, the family keeps the list of views empty. -/
theorem family_self (pack : Pack) : ∀ n,
    (∀ t b i j, Same (openF pack n t b i j) (openF pack n t b i j)) ∧
    (∀ e, Same (viewF pack n e) (viewF pack n e)) ∧
    ∀ e, Within 0 e (nodeF pack n e) (nodeF pack n e)
  | 0 => by
    simp only [openF, viewF, nodeF]
    exact ⟨fun _ _ _ _ => .pure trivial, fun _ => .pure trivial,
      fun _ => .pure (by simp [nest_zero])⟩
  | n + 1 => by
    obtain ⟨ho, -, hn⟩ := family_self pack n
    simp only [openF, viewF, nodeF]
    exact ⟨fun t b i j => .openWith t b i j (fun t b i j _ => ho t b i j) fun x _ => hn x,
      fun e => .viewBody (w := 0) e fun t b i j _ => ho t b i j,
      fun e => .nodeBody (fun e => by simp [nest_zero]) e fun x _ => hn x⟩

/-- (1) From no view, the landed family ends with no view, at any depth. -/
theorem family_no_view (n : Nat) (u : Bool × Bool) (s : SliceSt) (hs : s.1 = []) :
    (∀ t b i j, (sliceOpenF n t b i j u s).2.1 = []) ∧
    (∀ e, (sliceViewOfF? n e u s).2.1 = []) ∧ ∀ e, (sliceNodeF n e u s).2.1 = [] := by
  have h := family_self slicePack n
  rw [(family_slicePack n).1, (family_slicePack n).2.1, (family_slicePack n).2.2] at h
  exact ⟨(h.1 · · · · u s hs |>.2.2), (h.2.1 · u s hs |>.2.2), (h.2.2 · u s hs |>.2.2)⟩

theorem nodeF_agree (hp : Packs 1 pack) : ∀ n m e, nest 1 e < n → nest 1 e < m →
    Within 1 e (nodeF pack n e) (nodeF pack m e)
  | n + 1, m + 1, e, hn, hm => by
    rw [nodeF, nodeF]
    exact .nodeBody hp e fun x hx => nodeF_agree hp n m x (by omega) (by omega)
theorem openF_agree (hp : Packs 1 pack) : ∀ n m t b i j, openNest 1 b i j + 1 < n →
    openNest 1 b i j + 1 < m → Same (openF pack n t b i j) (openF pack m t b i j)
  | n + 1, m + 1, t, b, i, j, hn, hm => by
    have hb : nest 1 b ≤ openNest 1 b i j := Nat.le_max_left ..
    rw [openF, openF]
    exact .openWith t b i j (fun t _ _ _ _ => openF_agree hp n m t _ _ _ (by omega) (by omega))
      fun x hx => nodeF_agree hp n m x (by omega) (by omega)
theorem viewF_agree (hp : Packs 1 pack) : ∀ n m e, nest 1 e + 1 < n → nest 1 e + 1 < m →
    Same (viewF pack n e) (viewF pack m e)
  | n + 1, m + 1, e, hn, hm => by
    rw [viewF, viewF]
    exact .viewBody (w := 1) e fun t b i j h => openF_agree hp n m t b i j (by omega) (by omega)

/-- (2) If the partial `slicePack` nests no deeper, one more depth changes nothing in the landed
family from no view: neither output, flags nor state (`Agree`). -/
theorem landed_depth (hp : Packs 1 slicePack) (n : Nat) :
    (∀ e, nest 1 e + 1 ≤ n → Within 1 e (sliceNodeF n e) (sliceNodeF (n + 1) e)) ∧
    (∀ t b i j, openNest 1 b i j + 2 ≤ n →
      Same (sliceOpenF n t b i j) (sliceOpenF (n + 1) t b i j)) ∧
    ∀ e, nest 1 e + 2 ≤ n → Same (sliceViewOfF? n e) (sliceViewOfF? (n + 1) e) := by
  simp only [← (family_slicePack _).1, ← (family_slicePack _).2.1, ← (family_slicePack _).2.2]
  exact ⟨fun e h => nodeF_agree hp n _ e (by omega) (by omega),
    fun t b i j h => openF_agree hp n _ t b i j (by omega) (by omega),
    fun e h => viewF_agree hp n _ e (by omega) (by omega)⟩

/-- `openF`, `viewF` and `nodeF` at a sufficient depth. -/
def openT (pack : Pack) : Opener := fun t b i j => openF pack (openNest 1 b i j + 2) t b i j
@[inherit_doc openT] def viewT (pack : Pack) (e : RawExpr) := viewF pack (nest 1 e + 2) e
@[inherit_doc openT] def nodeT (pack : Pack) (e : RawExpr) := nodeF pack (nest 1 e + 1) e

/-- `openWith` cannot tell the callbacks at a sufficient depth from the entries. -/
theorem openWith_agree (hp : Packs 1 pack) (n : Nat) (t : String) (b i j : RawExpr)
    (h : openNest 1 b i j < n) : Same (ElabSliceOpen.openWith (openF pack n) (nodeF pack n) t b i j)
      (ElabSliceOpen.openWith (openT pack) (nodeT pack) t b i j) := by
  have hb : nest 1 b ≤ openNest 1 b i j := Nat.le_max_left ..
  exact .openWith t b i j (fun t _ _ _ _ => openF_agree hp n _ t _ _ _ (by omega) (by omega))
    fun x hx => nodeF_agree hp n _ x (by omega) (by omega)

/-- (3) From no view, the entries satisfy the equations of the partial `sliceOpen`,
`sliceViewOf?` and `sliceNode`. -/
theorem defining_equations (hp : Packs 1 pack) (u : Bool × Bool) (s : SliceSt) (hs : s.1 = []) :
    (∀ t b i j, openT pack t b i j u s =
      ElabSliceOpen.openWith (openT pack) (nodeT pack) t b i j u s) ∧
    (∀ e, viewT pack e u s = viewBody (openT pack) e u s) ∧
    ∀ e, nodeT pack e u s = nodeBody pack (viewT pack) (nodeT pack) e u s := by
  refine ⟨fun t b i j => ?_, fun e => ?_, fun e => ?_⟩
  · rw [openT, openF]; exact (openWith_agree hp _ t b i j (by omega) u s hs).1
  · rw [viewT, viewF]
    exact (Agree.viewBody (w := 1) e
      (fun t b i j h => openF_agree hp _ _ t b i j (by omega) (by omega)) u s hs).1
  · rw [nodeT, nodeF]
    exact (Agree.nodeBody hp e (fun x hx => nodeF_agree hp _ _ x (by omega) (by omega)) u s hs).1

/-- `slicePack` by structural descent, with equations. -/
def slicePackV2 (views : List (String × SliceView)) : RawExpr → RawExpr
  | .name x => match lookupBy x views with
    | some sv => .call "#sliceDesc" [.name sv.base, sv.off, sv.fin]
    | none => .name x
  | .call "#slice" [b, i, j] => .call "#sliceRaw" [slicePackV2 views b, i, j]
  | e => e
theorem slicePackV2_packs : Packs 1 slicePackV2 := fun e => by
  fun_induction slicePackV2 [] e <;> simp_all [nest, nestList, lookupBy] <;> omega

/-- A `#slice` without three arguments, and what `n` steps of the map make of it. -/
def malformed : RawExpr := .call "#slice" [.name "data"]
@[inherit_doc malformed] def copies : Nat → RawExpr
  | 0 => default
  | n + 1 => .call "#sliceCopy" [copies n]
/-- From no view, only the cut of `RawExpr.mapM` ends the map at `malformed`, at any depth. -/
theorem malformed_copies (m : Nat) (u : Bool × Bool) (s : SliceSt) (hs : s.1 = []) : ∀ n,
    RawExpr.mapMFuel (nodeF slicePackV2 (m + 1)) n malformed u s = ((copies n, u), s)
  | 0 => rfl
  | n + 1 => by
    have h : nodeF slicePackV2 (m + 1) malformed u s =
        ((.call "#sliceCopy" [malformed], u), s) := by
      rw [nodeF]; show ((RawExpr.call "#sliceCopy" [slicePackV2 s.1 malformed], u), s) = _
      simp [malformed, slicePackV2]
    rw [RawExpr.mapMFuel_succ]
    simp only [bind, StateT.bind, h, List.mapM_cons, List.mapM_nil, malformed_copies m u s hs n]
    rfl

/-- The body of `inlineSliceOpen`, its use of `openWith` a parameter. -/
def inlineBody (opn : Opener) (t : String) (e : RawExpr) :
    Except String (SliceView × List RawStmt) := do
  if let .call "#sliceDesc" [.name base, off, fin] := e then
    return ({ base, off, fin }, [])
  let .call "#sliceRaw" [b, i, j] := e | throw "internal: a slice descriptor"
  let (v, (_, _, _, pre)) := ((opn t b i j).run' (false, false)).run ([], [], 0, #[])
  let some v := v | throw "an inline calldata slice cannot be opened"
  pure (v, pre.toList)
/-- `inlineSliceOpen` over the family at the depth `n`, packing with `slicePackV2`. -/
def inlineOpenF (n : Nat) : String → RawExpr → Except String (SliceView × List RawStmt) :=
  inlineBody (ElabSliceOpen.openWith (openF slicePackV2 n) (nodeF slicePackV2 n))
/-- Total `inlineSliceOpen`: the depth is the nesting `nest 1 e`. -/
def inlineSliceOpenV2 (t : String) (e : RawExpr) : Except String (SliceView × List RawStmt) :=
  inlineOpenF (nest 1 e) t e
private theorem inlineOpenF_total (n : Nat) (t : String) (e : RawExpr) (h : nest 1 e ≤ n) :
    inlineOpenF n t e =
      inlineBody (ElabSliceOpen.openWith (openT slicePackV2) (nodeT slicePackV2)) t e := by
  unfold inlineOpenF inlineBody
  split
  · rename_i b i j
    simp only [StateT.run', StateT.run, Functor.map, StateT.map, (openWith_agree slicePackV2_packs
      n t b i j (by simp [nest, nestList, openNest] at h ⊢; omega) _ ([], [], 0, #[]) rfl).1]
  · rfl

/-- (3) The equation of `inlineSliceOpen` at a raw slice (`ElabSliceOpen.inlineSliceOpen_raw_eq`),
for the total version. -/
theorem inlineSliceOpenV2_raw_eq (t : String) (b i j : RawExpr) :
    inlineSliceOpenV2 t (.call "#sliceRaw" [b, i, j]) = (do
      let (v, (_, _, _, pre)) :=
        ((ElabSliceOpen.openWith (openT slicePackV2) (nodeT slicePackV2) t b i j).run'
          (false, false)).run ([], [], 0, #[])
      let some v := v | throw "an inline calldata slice cannot be opened"
      pure (v, pre.toList)) :=
  (inlineOpenF_total _ t _ (Nat.le_refl _)).trans (by cases b <;> rfl)

/-- (3) A depth past `nest 1 e` returns the same view and statements, or the same error. -/
theorem inlineSliceOpenV2_depth (n : Nat) (t : String) (e : RawExpr) (h : nest 1 e ≤ n) :
    inlineOpenF n t e = inlineSliceOpenV2 t e :=
  (inlineOpenF_total n t e h).trans (inlineOpenF_total _ t e (Nat.le_refl _)).symm

/-! ## Evaluation: the partial `inlineSliceOpen` against the total one -/

/-- The view, every statement and the error, printed. -/
private def shown : Except String (SliceView × List RawStmt) → String
  | .ok (v, pre) => reprStr (v.base, v.off, v.fin, pre)
  | .error why => "error: " ++ why
open RawExpr (num name ternary binop)
private def raw (b i j : RawExpr) : RawExpr := .call "#sliceRaw" [b, i, j]
private def slice (b i j : RawExpr) : RawExpr := .call "#slice" [b, i, j]
private def toEnd : RawExpr := .call "#sliceEnd" []
private def d : RawExpr := name "data"
/-- `d[0:].length`, `d[1:n][k]` and `abi.decode(d[4:], (uint))`. -/
private def len : RawExpr := .field (slice d (num 0) toEnd) "length"
private def at' (k : RawExpr) : RawExpr := .index (slice d (num 1) (name "n")) k
private def dec : RawExpr := .call "abi.decode" [slice d (num 4) toEnd, .tuple [name "uint"]]
/-- Nested slices, as `#slice`, as packed `#sliceRaw` and over a descriptor. -/
private def nested : List RawExpr :=
  [raw d (num 1) (num 3), raw d (num 3) (num 1), raw d (name "i") toEnd,
   raw (raw d (num 1) (name "n")) (num 1) (name "m"),
   raw (slice (raw (slice d (num 1) toEnd) (num 2) (name "n")) (name "i") toEnd) (num 1) (num 2),
   raw (.call "#sliceDesc" [name "b", name "o", name "f"]) (num 1) (name "m"),
   raw (.index (name "xs") (num 0)) (name "i") (name "j"),
   .call "#sliceDesc" [name "b", num 1, num 2]]
/-- Slices used as values in bounds: length, element, copy, within each other. -/
private def values : List RawExpr :=
  [raw d (num 0) len, raw d (at' (num 0)) len, raw d (at' (at' len)) toEnd,
   raw d (.call "f" [slice d (num 1) (num 2)]) (binop .add len (num 1)),
   raw d (.call "g" [slice (slice d (num 1) len) (at' len) toEnd]) toEnd,
   raw (raw d len toEnd) (num 0) (at' (name "k"))]
private def decodes : List RawExpr :=
  [raw d (num 0) dec, raw d dec toEnd, raw (raw d dec toEnd) (num 1) (binop .add dec dec),
   raw d (.call "abi.decode" [slice (slice d dec toEnd) (num 1) len, name "uint"]) toEnd]
private def conditionals : List RawExpr :=
  [raw d (ternary (name "c") len (num 1)) toEnd,
   raw d (ternary (binop .and (binop .lt len (num 4)) (binop .or (name "c") (name "e")))
     (ternary (name "e") (at' (num 0)) dec) len) (name "n"),
   raw (raw d (ternary (name "c") (num 0) len) toEnd) (num 0) (ternary (name "e") len dec),
   raw d (at' (ternary (name "c") (ternary (name "e") len (num 1)) (at' len))) toEnd]
/-- Bounds that write through a slice, then no descriptor. -/
private def refused : List RawExpr :=
  [raw d (.assign (at' (num 0)) (num 1)) toEnd, raw d (num 0) (.opAssign .add (at' len) (num 1)),
   raw d (ternary (name "c") (.incDec .postInc (at' (num 0))) len) toEnd,
   d, slice d (num 0) toEnd, .call "#sliceRaw" [d]]
private def inputs : List RawExpr := nested ++ values ++ decodes ++ conditionals ++ refused
#guard inputs.all fun e => shown (inlineSliceOpen "t" e) == shown (inlineSliceOpenV2 "t" e)
-- Only `refused` is refused: its writes by a statement, its other shapes by an error.
#guard (nested ++ values ++ decodes ++ conditionals).all fun e =>
  let out := shown (inlineSliceOpenV2 "t" e)
  !out.startsWith "error" && (out.splitOn "refused").length == 1
#guard (refused.take 3).all fun e =>
  ((shown (inlineSliceOpenV2 "t" e)).splitOn "written or rebound").length > 1
#guard (refused.drop 3).all fun e =>
  shown (inlineSliceOpenV2 "t" e) == "error: internal: a slice descriptor"
-- Below the measure the cut shows: a nested base is not opened.
#guard shown (inlineOpenF 0 "t" (raw (raw d (num 1) (num 3)) (num 0) (num 1))) ==
  "error: an inline calldata slice cannot be opened"

end Solidity.SliceOpenDepth
