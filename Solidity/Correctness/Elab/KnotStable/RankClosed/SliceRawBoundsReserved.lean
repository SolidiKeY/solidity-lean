import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.LoopPaymentV2
import Solidity.Correctness.Elab.KnotStable.RankClosed.RefinedPotential
import Solidity.Correctness.Elab.KnotStable.RankClosed.SliceNested
import Solidity.Correctness.Elab.KnotStable.RankClosed.SliceRawOpenTransfer

/-!
# The statements that open a raw slice, at the reserved rank

`RawBoundsAt opn guard` is the body of `SliceNested.RawBounds` for an opener `opn` under a guard. The
rank is `DispatchReserve.leading`, `DispatchReserve.payment`, `FreshCallValue.refined C`.

**`Formed` is not a sufficient guard.** For the total `inlineSliceOpenV2` a payment rises below a
`#sliceCopy` at a malformed view (`malformed_fails`). At the `Formed` view `crossed` the comparison
fails at `f(crossed)`, for every `f` that opens a view and is free in both earlier components
(`formed_fails`): an index of a `#slice` in a bound becomes a `#sliceAt`, which reserves six units,
while a `#sliceCopy` beside it keeps the payment level. So `RawBounds` is false at this rank, if the
production opener returns at `crossed` what the total one does (`not_rawBounds`); that is evaluated
below, not proved.

**Under `LandedGuard`** the comparison holds for the total opener (`held_bounds`): the view is `Formed`,
and the enclosing call is charged in an earlier component or no bound of the view holds a `#slice`
(`settled`). `trailing` is the last component, `earlier` the other two, `guarded_bounds` has any charges
that meet `NodeCharges`, and `formed_iff` gives what remains at a `Formed` view. `production_bounds` is
the case of `inlineSliceOpen`, from the hypothesis `SliceRawOpenTransfer.RawOpenAgrees`.

Not proved: `RawOpenAgrees`, that the views which production opens meet the guard, and that `Formed` or
`settled` is necessary at each view. `Solidity.Goals.elabKernelTotal` stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.SliceRawBoundsReserved
open Semantics ElabV2 ElabV3 SliceOpenDepth ElabSliceOpen
open RankPotential hiding charge roots
open ElabAgree.HoistBuiltinDecreases (opensView)
open DispatchReserve (Scheme Part scheme value roots charge)
open FreshCallValue (refined)
open SliceCodings (LocalStmt)
open SliceOpenBoundsV2 (Formed Runs Fit NodeCharges flat_count open_writes raw_count raw_payment
  sliced_nodes malformedStart)
open SliceRawOpenTransfer (RawOpenAgrees leading_nodes)

/-- The view that is opened. -/
local notation "raw" => fun b i j => RawExpr.call "#sliceRaw" [b, i, j]

/-! ## Views without a slice in a bound -/

/-- A call of `#slice`. -/
def isSlice : RawExpr → Bool
  | .call f _ => f == "#slice"
  | _ => false

/-- The expression holds no call of `#slice`. -/
abbrev Free (e : RawExpr) : Prop := e.any isSlice = false

/-- No bound of the view holds a `#slice`, down the nested bases. -/
def settled : RawExpr → Bool
  | .call f [b, i, j] =>
    if f = "#slice" ∨ f = "#sliceRaw" then settled b && !i.any isSlice && !j.any isSlice else true
  | _ => true

private theorem free_part {e a : RawExpr} (h : Free e) (ha : a ∈ e.parts) : Free a := by
  have : isSlice e = false ∧ ∀ a ∈ e.parts, Free a := by
    cases e <;> simpa [Free, RawExpr.any, RawExpr.parts, and_assoc] using h
  exact this.2 a ha

private theorem nest_mem {a : RawExpr} : ∀ {as : List RawExpr}, a ∈ as → nest 1 a ≤ nestList 1 as
  | _ :: _, .head _ => Nat.le_max_left _ _
  | _ :: _, .tail _ h => Nat.le_trans (nest_mem h) (Nat.le_max_right _ _)

private theorem nest_part {e a : RawExpr} (ha : a ∈ e.parts) : nest 1 a ≤ nest 1 e := by
  cases e <;> simp only [RawExpr.parts, List.mem_cons, List.not_mem_nil, or_false] at ha <;>
    grind [nest, → nest_mem]

variable {I : SliceSt → Prop} {e : RawExpr}

private theorem list_fixes {g : RawExpr → SliceM RawExpr} : ∀ {as : List RawExpr},
    (∀ a ∈ as, Runs I (g a) (· = a)) → Runs I (as.mapM g) (· = as)
  | [], _ => .pure rfl
  | a :: as, h => by
    rw [List.mapM_cons]
    exact .bind (h a (.head _)) fun _ e => .bind (list_fixes fun a ha => h a (.tail _ ha))
      fun _ e' => .pure (by rw [e, e'])

/-- A map returns a `Free` expression as it is, where its callback does so up to the same nesting. -/
private theorem map_fixes {g : RawExpr → SliceM RawExpr} {n : Nat}
    (hg : ∀ e, Free e → nest 1 e < n → Runs I (g e) (· = e)) (free : Free e) (low : nest 1 e < n) :
    Runs I (e.mapM g) (· = e) := by
  suffices all : ∀ k e, e.nodes < k → Free e → nest 1 e < n → Runs I (e.mapMFuel g k) (· = e) from
    all _ e (by have := e.nodes_le_fuel; unfold RawExpr.mapMSlack; omega) free low
  intro k
  induction k with
  | zero => intro _ h; omega
  | succ k all =>
    intro e hk free low
    have ih (a) (ha : a ∈ e.parts) := all a (by have := RawExpr.measure_nodes.part e a ha; omega)
      (free_part free ha) (Nat.lt_of_le_of_lt (nest_part ha) low)
    rw [RawExpr.mapMFuel_succ]
    refine .bind (hg e free low) ?_
    rintro mid rfl
    cases mid
    case num | name | bool | env => exact .pure rfl
    case call | named | tuple => exact .bind (list_fixes ih) fun _ h => .pure (by rw [h])
    all_goals
      repeat refine .bind (ih _ (by simp [RawExpr.parts])) fun _ _ => ?_
      exact .pure (by simp_all)

/-- **With no view and no alias, the node returns a `Free` expression as it is**, at every depth past
its nesting. -/
private theorem node_fixes (hI : ∀ s, I s → s.1 = [] ∧ s.2.1 = []) (n e) (free : Free e)
    (deep : nest 1 e < n) : Runs I (nodeF slicePackV2 n e) (· = e) := by
  induction n generalizing e with
  | zero => omega
  | succ n ih =>
    have map (a) (ha : a ∈ e.parts) := map_fixes ih (free_part free ha)
    have target {l} (ha : l ∈ e.parts) : l.sliceTarget [] = false := by
      have := free_part free ha
      clear ha map
      fun_induction RawExpr.sliceTarget [] l <;> simp_all [Free, RawExpr.any, isSlice]
    have plain {v} (ha : v ∈ e.parts) : sliceViewish [] v = false := by
      have := free_part free ha
      cases v <;> simp_all [Free, sliceViewish, lookupBy, RawExpr.any, isSlice]
    rw [nodeF]; unfold nodeBody
    refine .bind .get fun s hs => ?_
    simp only [(hI s hs).1]
    split <;> simp only [RawExpr.parts, List.forall_mem_cons, nest] at map deep
    case h_1 l _ | h_2 l _ | h_3 l =>
      refine .bind .get fun s hs => ?_
      simp only [(hI s hs).2, List.map_nil, List.append_nil, target (l := l) (by simp [RawExpr.parts]),
        Bool.false_eq_true, if_false]
      first | exact .pure rfl | (cases l <;> exact .pure rfl)
    case h_5 c a b =>
      exact .bind (map.1 (by omega)) fun _ hc => .bind (P := (· = (a, b)))
        (.cond (.bind (map.2.1 (by omega)) fun _ ha => .bind (map.2.2.1 (by omega)) fun _ hb =>
          .pure (by rw [ha, hb]))) fun _ h => .pure (by rw [hc, h])
    case h_6 op a b =>
      cases op <;> first
        | exact .pure rfl
        | exact .bind (.pure trivial (Q := fun _ => True)) fun _ _ => .bind (map.1 (by omega))
            fun _ ha => .bind (.cond (map.2.1 (by omega))) fun _ hb => .pure (by rw [ha, hb])
    case h_9 => simp [Free, RawExpr.any, isSlice] at free
    case h_10 | h_11 => exact .pure rfl
    all_goals
      rw [plain (by simp [RawExpr.parts])]
      exact .pure rfl

/-! ## The three components -/

variable {C : Contract} {m : Nat} {sc : ElabScope} {t f : String} {b i j : RawExpr}
  {v : SliceView} {pre : List RawStmt} {rest : List RawExpr} {s : RawStmt} {S : ElabScope → Scheme}

/-- A statement without blocks whose expressions weigh little more than `m`. -/
private def Light (C : Contract) (m : Nat) (s : RawStmt) : Prop :=
  s.blocks = [] ∧ ∀ a ∈ statementCallExprs s, weight C a ≤ 10 + m

/-- No view or alias is open, and what was written is light. -/
private def Quiet (C : Contract) (m : Nat) (s : SliceSt) : Prop :=
  s.1 = [] ∧ s.2.1 = [] ∧ ∀ r ∈ s.2.2.2, Light C m r

private theorem bound_light (t base sfx : String) {x : RawExpr} {ss : Array RawStmt}
    (hs : ∀ r ∈ ss, Light C m r) (hx : weight C x ≤ 10 + m) :
    weight C (bindBound t base sfx x ss).1 ≤ 2 ∧
      ∀ r ∈ (bindBound t base sfx x ss).2, Light C m r := by
  have pushed := (Array.forall_mem_push (p := Light C m)
    (a := .decl (.named "uint") (t ++ "$view$" ++ sfx) (some x))).mpr
      ⟨⟨rfl, by simpa [statementCallExprs, RawStmt.exprs] using hx⟩, hs⟩
  rw [bindBound_eq]
  split <;> (try split) <;> first
    | exact ⟨by simp only [weight]; omega, pushed⟩
    | exact ⟨by simp only [weight]; omega, hs⟩
    | contradiction

/-- **Opening a settled raw slice writes light statements only**, at every depth past its nesting. -/
private theorem open_light : ∀ n t b i j, openNest 1 b i j + 1 < n → settled (raw b i j) = true →
    weights C [b, i, j] ≤ m → Runs (Quiet C m) (openF slicePackV2 n t b i j)
      fun o => ∀ v, o = some v → weight C v.off ≤ 2 + m ∧ weight C v.fin ≤ 2 + m
  | n + 1, t, b, i, j, deep, calm, le => by
    simp only [weights, Nat.max_le] at le
    simp only [settled, or_true, if_true, Bool.and_eq_true, Bool.not_eq_true'] at calm
    unfold openNest at deep
    have mapped {e} (free : Free e) (low : nest 1 e < n) :=
      map_fixes (node_fixes (I := Quiet C m) (fun _ h => ⟨h.1, h.2.1⟩) n) free low
    have check {ss : Array RawStmt} (hs : ∀ r ∈ ss, Light C m r) {e} (h : weight C e ≤ 10 + m) :
        ∀ r ∈ ss.push (.require e), Light C m r :=
      Array.forall_mem_push.mpr ⟨⟨rfl, by simpa [statementCallExprs, RawStmt.exprs] using h⟩, hs⟩
    rw [openF]; unfold openWith
    extract_lets t toEnd body
    have hbody (outer : SliceView) (off : weight C outer.off ≤ 2 + m)
        (fin : weight C outer.fin ≤ 2 + m) : Runs (Quiet C m) (body outer) fun o =>
          ∀ v, o = some v → weight C v.off ≤ 2 + m ∧ weight C v.fin ≤ 2 + m := by
      have len : weight C outer.len ≤ 6 + m := by
        have := sliceSub_weight (C := C) outer.fin outer.off
        unfold SliceView.len; omega
      dsimp -zeta -zetaHave only [body]
      refine .bind (mapped calm.1.2 (by omega)) fun i' hi => .bind (P := (weight C · ≤ 6 + m)) ?_
        fun j' hj => ?_
      · split
        · exact .pure len
        · exact fun f s h => (mapped calm.2 (by omega) f s h).imp_right fun h => by rw [h]; omega
      subst hi
      have hs := bound_light (C := C) (m := m) t outer.base "s" (x := i') (ss := #[]) (by simp) (by omega)
      have he := bound_light t outer.base "e" (x := j') hs.2 (by omega)
      extract_lets bind ss₂ ss₃
      have low : weight C (bind "s" i' #[]).1 ≤ 2 ∧
        weight C (bind "e" j' (bind "s" i' #[]).2).1 ≤ 2 := ⟨hs.1, he.1⟩
      have h₃ : ∀ r ∈ ss₃, Light C m r := by
        unfold ss₃ ss₂
        repeat' split
        all_goals repeat first
          | exact he.2
          | refine check ?_ (by simp [weight, binary, BinOp.shortCircuits]; omega)
      have add {y} (hy : weight C y ≤ 2) : weight C (sliceAdd outer.off y) ≤ 10 + m := by
        have := sliceAdd_weight (C := C) outer.off y; omega
      have ho := bound_light t outer.base "o" h₃ (add hs.1)
      have hf := bound_light t outer.base "f" ho.2 (add he.1)
      exact .bind (.modify fun s h => ⟨h.1, h.2.1, fun r hr =>
        (Array.mem_append.mp hr).elim (h.2.2 r) (hf.2 r)⟩) fun _ _ => .pure fun v hv => by
          cases hv; exact ⟨Nat.le_trans ho.1 (by omega), Nat.le_trans hf.1 (by omega)⟩
    clear_value body
    have capture (name : String) := Runs.bind (.modify (I := Quiet C m)
      (f := fun (vs, origins, k, pre) =>
        (vs, origins, k, pre.push (.declMemory (.named "#sliceBase") name (some b))))
      fun s h => ⟨h.1, h.2.1, Array.forall_mem_push.mpr ⟨⟨rfl, by
        simp only [statementCallExprs, RawStmt.exprs, Option.toList, List.forall_mem_singleton]
        omega⟩, h.2.2⟩⟩) fun _ _ => hbody { base := name, off := .num 0, fin := .field (.name name) "length" }
          (by simp only [weight]; omega) (by simp only [weight]; omega)
    split
    case h_1 => exact .bind .get fun s hs => by simp only [hs.1, lookupBy]; exact capture _
    case h_2 =>
      have := le.1; simp only [weight, weights] at this
      exact hbody _ (by dsimp only; omega) (by dsimp only; omega)
    case h_5 => exact capture _
    all_goals
      refine .bind (open_light n _ _ _ _ ?_ calm.1.1 ?_) fun o ho => ?_
      · simp [nest, nestList] at deep; unfold openNest; omega
      · have := le.1; simp only [weight] at this; omega
      · cases o <;> first | exact .pure nofun | exact hbody _ (ho _ rfl).1 (ho _ rfl).2

/-- **The trailing bound at the landed potential**: every statement of the prelude costs less than any
call on a settled view, whatever its name and other arguments are. -/
theorem open_strict (calm : settled (raw b i j) = true)
    (run : inlineSliceOpenV2 t (raw b i j) = .ok (v, pre)) (hs : s ∈ pre) :
    stmtCost C sc s < hoistCost C (.call f (raw b i j :: rest)) := by
  have light := open_light (C := C) (nest 1 (raw b i j) + 1) t b i j
    (by simp only [nest, nestList, openNest, or_true, if_true]; omega) calm (Nat.le_refl _)
    (false, false) ([], [], 0, #[]) ⟨rfl, rfl, by simp⟩
  rw [openF] at light
  simp only [inlineSliceOpenV2, inlineOpenF, inlineBody, StateT.run', StateT.run, Functor.map,
    StateT.map] at run
  generalize openWith _ _ t b i j (false, false) _ = out at run light
  obtain ⟨⟨_ | v, u⟩, vs, os, k, ss⟩ := out <;> cases run
  have light := light.1.2.2 s (Array.mem_toList_iff.mp hs)
  have room := weights_lt_hoistCost (C := C) f (raw b i j :: rest)
  rw [weights_cons, call_weight_of_cost (n := 1) rfl (by decide)] at room
  unfold unit at room
  exact stmtCost_lt (by omega) (fun a ha => by have := light.2 a ha; omega) (by simp [light.1])

/-- **The trailing component, at `refined C`**, for every contract, scope and enclosing call. -/
theorem trailing (calm : settled (raw b i j) = true)
    (run : inlineSliceOpenV2 t (raw b i j) = .ok (v, pre)) (hs : s ∈ pre) :
    refined C (.stmt s) sc < refined C (.hoist (.call f (raw b i j :: rest))) sc :=
  RefinedPotential.transfer_hoist (open_strict calm run hs)

/-- **A prelude statement has no head** in `DispatchReserve.roots`, so a reserved component is the
largest charge of an expression there. -/
theorem value_prelude (run : inlineSliceOpenV2 t (raw b i j) = .ok (v, pre)) (hs : s ∈ pre) :
    s.flatMapDeep roots = [] ∧ value S (.stmt s) sc = LoopCodings.peak (exprPotential (S sc).w) s := by
  have nodes : NodeCharges fun _ => 0 := by constructor <;> decide
  have : s.flatMapDeep roots = [] ∧ ElabLoopMeasure.stmtCount s = 0 := by
    cases open_writes (flat_count fun _ => 0) nodes (.inl ⟨rfl, rfl⟩) run s hs <;>
      exact ⟨by rw [RawStmt.flatMapDeep_eq]; rfl, rfl⟩
  simp [value, Scheme.weight, this, LoopCodings.most]

/-- **Neither earlier component rises** at a `Fit` view: each drops by at least the charge of the
enclosing call. -/
theorem earlier {c k : String → Nat} {p : Part} (run : inlineSliceOpenV2 t (raw b i j) = .ok (v, pre))
    (hs : s ∈ pre) (shape : S sc = scheme c k p) (nodes : NodeCharges c) (fit : Fit c (raw b i j)) :
    value S (.stmt s) sc + c f ≤ value S (.hoist (.call f (raw b i j :: rest))) sc := by
  have low : LoopCodings.peak (exprPotential (scheme c k p).w) s ≤
      exprPotential (scheme c k p).w (raw b i j) := by
    cases p with
    | leading => exact Nat.le_trans (LeadingCount.peak_le_stmtCount c s) (raw_count nodes fit run s hs)
    | payment => exact Nat.le_trans (Nat.le_add_right _ _) (raw_payment nodes fit (.opened run hs))
  rw [(value_prelude run hs).2, value, shape]
  have : exprPotential (scheme c k p).w (.call f (raw b i j :: rest)) = c f +
      max (exprPotential (scheme c k p).w (raw b i j)) (exprPotentials (scheme c k p).w rest) := by
    cases p <;> rfl
  omega

/-- The names in the conditions of `NodeCharges`. -/
def nodeNames : List String := [sliceRefusedName, "#sliceCopy", "#sliceRaw", "#slice", "#sliceAt",
  "#sliceLength", "#sliceDecode", "abi.decode"]

/-- **A reserve at other names keeps `NodeCharges`.** -/
theorem charge_nodes {K : String → Prop} {r : Nat} {c : String → Nat} (out : ∀ f ∈ nodeNames, ¬ K f)
    (h : NodeCharges c) : NodeCharges (charge K r c) := by
  have same (f) (hf : f ∈ nodeNames) : charge K r c f = c f := if_neg (out f hf)
  simp only [nodeNames, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true] at same
  obtain ⟨_, _, _, _, _⟩ := h
  constructor <;> simp_all

/-! ## The comparison of `RawBounds` -/

/-- The three components drop lexicographically from `e` to `s`. -/
abbrev Drops (leading payment q : Call → ElabScope → Nat) (sc : ElabScope) (s e : Call) : Prop :=
  leading s sc < leading e sc ∨ (leading s sc = leading e sc ∧ payment s sc < payment e sc) ∨
    (leading s sc = leading e sc ∧ payment s sc = payment e sc ∧ q s sc < q e sc)

/-- The body of `SliceNested.RawBounds` for the opener `opn`, under a guard on the scope, the name of
the enclosing call and the view. -/
def RawBoundsAt (opn : String → RawExpr → Except String (SliceView × List RawStmt))
    (guard : ElabScope → String → RawExpr → Prop) (leading payment q : Call → ElabScope → Nat) : Prop :=
  ∀ sc f rest t b i j v pre s, opensView f = true → guard sc f (.call "#sliceRaw" [b, i, j]) →
    opn t (.call "#sliceRaw" [b, i, j]) = .ok (v, pre) → s ∈ pre → ¬ LocalStmt b i j s →
    Drops leading payment q sc (.stmt s) (.hoist (.call f (.call "#sliceRaw" [b, i, j] :: rest)))

/-- **The guard** at the charges `a` and `c` of the two earlier components: every `#slice` in the view
has three arguments, and the enclosing call is charged or no bound of the view holds a `#slice`. -/
def Guard (a c : ElabScope → String → Nat) (sc : ElabScope) (f : String) (view : RawExpr) : Prop :=
  Formed view ∧ (0 < a sc f ∨ 0 < c sc f ∨ settled view = true)

/-- The guard at the landed charges. A `#sliceCopy` is charged in the payment, and a `#sliceDecode` in
the count where the scope declares neither it nor `abi.decode`. -/
abbrev LandedGuard : ElabScope → String → RawExpr → Prop :=
  Guard LeadingCount.lead fun _ => LoopPaymentV2.charges

/-- **What remains at a `Formed` view**, at charges that meet `NodeCharges`: the comparison is exactly
a drop of the last component where the enclosing call is free and both earlier components tie. -/
theorem formed_iff {A B : ElabScope → Scheme} {a c ha hc : String → Nat} {q : Call → ElabScope → Nat}
    (first : A sc = scheme a ha .leading) (second : B sc = scheme c hc .payment)
    (na : NodeCharges a) (nc : NodeCharges c) (formed : Formed (raw b i j))
    (run : inlineSliceOpenV2 t (raw b i j) = .ok (v, pre)) (hs : s ∈ pre) :
    let e := Call.hoist (.call f (raw b i j :: rest))
    Drops (value A) (value B) q sc (.stmt s) e ↔ (a f = 0 → c f = 0 →
      value A (.stmt s) sc = value A e sc → value B (.stmt s) sc = value B e sc →
        q (.stmt s) sc < q e sc) := by
  have := earlier (f := f) (rest := rest) run hs first na (.inr formed)
  have := earlier (f := f) (rest := rest) run hs second nc (.inr formed)
  dsimp only [Drops] at *
  omega

/-- **The guarded bounds at any two charges** that meet `NodeCharges`, with any heads. -/
theorem guarded_bounds (C : Contract) {a c ha hc : ElabScope → String → Nat}
    (first : ∀ sc, NodeCharges (a sc)) (second : ∀ sc, NodeCharges (c sc)) :
    RawBoundsAt inlineSliceOpenV2 (Guard a c) (value fun sc => scheme (a sc) (ha sc) .leading)
      (value fun sc => scheme (c sc) (hc sc) .payment) (refined C) :=
  fun sc _ _ _ _ _ _ _ _ _ _ guard run hs _ =>
    (formed_iff rfl rfl (first sc) (second sc) guard.1 run hs).mpr fun free free' _ _ =>
      trailing (by simpa [free, free'] using guard.2) run hs

/-- **At the common reserved rank**, `DispatchReserve.leading` and `payment` before `refined C`. -/
theorem held_bounds (C : Contract) : RawBoundsAt inlineSliceOpenV2 LandedGuard
    (value DispatchReserve.leading) (value DispatchReserve.payment) (refined C) :=
  have out : ∀ f ∈ nodeNames, f ≠ callValueName := by decide
  fun sc f rest t b i j v pre s hf guard =>
    guarded_bounds C (fun sc => charge_nodes out (leading_nodes sc).1)
      (fun _ => charge_nodes out sliced_nodes) sc f rest t b i j v pre s hf
      ⟨guard.1, guard.2.imp (Nat.lt_of_lt_of_le · (DispatchReserve.charge_le _ f).1)
        (.imp_left (Nat.lt_of_lt_of_le · (DispatchReserve.charge_le _ f).1))⟩

/-- **The production opener at the common reserved rank**, where its successful runs at a raw slice
return what the total one does. -/
theorem production_bounds (C : Contract) (agrees : RawOpenAgrees) :
    RawBoundsAt inlineSliceOpen LandedGuard (value DispatchReserve.leading)
      (value DispatchReserve.payment) (refined C) := fun sc f rest t b i j v pre s hf hg run =>
    held_bounds C sc f rest t b i j v pre s hf hg (agrees t b i j v pre run)

/-! ## Without the guard -/

/-- A view whose bound adds a copy of `b[0:0]` to two reads through it, one inside the other. -/
def crossed : RawExpr :=
  let z : RawExpr := .call "#slice" [.name "b", .num 0, .num 0]
  SlicePayment.startAt (.binop .add z (.index z (.index z (.num 0))))

/-- What the opener declares for that bound (`crossed_open`). -/
def crossedStmt : RawStmt :=
  let r : RawExpr := .call "#sliceRaw" [.name "b", .num 0, .num 0]
  .decl (.named "uint") "#slice$t$view$s" (some
    (.binop .add (.call "#sliceCopy" [r]) (.call "#sliceAt" [r, .call "#sliceAt" [r, .num 0]])))

theorem crossed_open :
    Formed crossed ∧ ∃ v pre, inlineSliceOpenV2 "t" crossed = .ok (v, pre) ∧ crossedStmt ∈ pre :=
  ⟨by simp [crossed, SlicePayment.startAt, Formed, RawExpr.any, SliceOpenBoundsV2.ill],
    _, _, rfl, .head _⟩

private theorem opens_cases (hf : opensView f = true) : f = "#sliceAt" ∨ f = "#sliceLength" ∨
    f = "#sliceDecode" ∨ f = "#sliceCopy" := by
  simpa [opensView, or_assoc] using hf

/-- **The trailing bound fails at a `Formed` view**, in every contract and scope, at `f(crossed)` for
every `f` that opens a view: at `potential C` and at `refined C`. -/
theorem crossed_rises (C : Contract) (sc : ElabScope) (hf : opensView f = true) :
    hoistCost C (.call f [crossed]) < stmtCost C sc crossedStmt ∧
      refined C (.hoist (.call f [crossed])) sc < refined C (.stmt crossedStmt) sc := by
  have low : hoistCost C (.call f [crossed]) + 2 < stmtCost C sc crossedStmt := by
    refine Nat.lt_of_le_of_lt ?_ (charge_lt_stmtCost (s := crossedStmt) (.head _))
    have ⟨le, plain, plain', plain''⟩ : ElabCallHeight.cost f ≤ 6 ∧
        f ≠ callValueName ∧ f ≠ "address" ∧ f ≠ bytesLitName := by
      rcases opens_cases hf with rfl | rfl | rfl | rfl <;> decide
    rw [SliceDecodeCosts.call_cost rfl plain plain' plain'']
    refine Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ le) _) 2) ?_
    have := sixteen_le_unit (C := C)
    have one : ∀ f ∈ ["#sliceRaw", "#sliceDesc", "#sliceEnd", "#slice", "#sliceCopy"], ∀ n,
        callReserve C f n = unit C * 1 := fun f h => reserve_eq (by revert f; decide) (by revert f; decide)
    simp only [List.forall_mem_cons] at one
    change _ ≤ weight C (.binop ..)
    simp only [crossed, SlicePayment.startAt, weight, weights, binary, BinOp.shortCircuits,
      Bool.false_eq_true, if_false, one, reserve_eq (C := C) (f := "#sliceAt") (n := 6) rfl (by decide)]
    omega
  have stmt := RefinedPotential.refined_eq (C := C) (.stmt crossedStmt) sc
  have hoist := RefinedPotential.refined_eq (C := C) (.hoist (.call f [crossed])) sc
  simp only [potential] at stmt hoist
  constructor <;> omega

private theorem stmt_payment (s : RawStmt) (sc : ElabScope) :
    SlicePayment.stmtCost LoopPaymentV2.charges s ≤ value DispatchReserve.payment (.stmt s) sc := by
  have := DispatchReserve.base_le (r := 3) (u := fun _ => LoopPaymentV2.charges) (p := .payment) (.stmt s) sc
  rwa [DispatchReserve.base, DispatchReserve.value_payment] at this

/-- At a call that opens one of the two views the count is that of its head, and only a copy adds a
payment. -/
private theorem parent_eq (hf : opensView f = true) (he : e = crossed ∨ e = malformedStart) :
    value DispatchReserve.leading (.hoist (.call f [e])) sc = LeadingCount.lead sc f ∧
      value DispatchReserve.payment (.hoist (.call f [e])) sc = if f = "#sliceCopy" then 6 else 3 := by
  have none : DispatchReserve.Unreserved (.hoist (.call f [e])) := fun a ha => by
    cases List.mem_singleton.mp ha
    rcases he with rfl | rfl <;> rcases opens_cases hf with rfl | rfl | rfl | rfl <;> decide
  have free (f) (h : f ∈ ["#sliceRaw", "#sliceDesc", "#sliceEnd", "#slice"]) :
      LeadingCount.lead sc f = 0 := LeadingCount.lead_other (by revert f; decide)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at free
  rw [DispatchReserve.unreserved_eq none, DispatchReserve.unreserved_eq none]
  constructor
  · change LeadingCount.lead sc f + max (OutputCodings.count (LeadingCount.lead sc) e) 0 = _
    rcases he with rfl | rfl <;> simp [OutputCodings.count, OutputCodings.callWeights, crossed,
      malformedStart, malformed, SlicePayment.startAt, exprPotential, exprPotentials, free]
  · change SlicePayment.cost LoopPaymentV2.charges _ = _
    rcases he with rfl | rfl <;> rcases opens_cases hf with rfl | rfl | rfl | rfl <;> decide

/-- **`Formed` alone is no guard**: at the reserved rank the comparison fails at `f(crossed)`, in every
scope and for every `f` that opens a view and is free in both earlier components. This is for each
opener that returns there what the total one does, as the total one itself. -/
theorem formed_fails (C : Contract) (hf : opensView f = true) (zero : LeadingCount.lead sc f = 0)
    (other : f ≠ "#sliceCopy") {opn : String → RawExpr → Except String (SliceView × List RawStmt)}
    (kept : ∀ out, inlineSliceOpenV2 "t" crossed = .ok out → opn "t" crossed = .ok out) :
    ¬ RawBoundsAt opn (fun sc' g view => sc' = sc ∧ g = f ∧ Formed view)
      (value DispatchReserve.leading) (value DispatchReserve.payment) (refined C) := fun all => by
  obtain ⟨formed, v, pre, run, hs⟩ := crossed_open
  have ⟨count, pay⟩ := parent_eq (sc := sc) hf (.inl rfl)
  have paid := Nat.le_trans (n := 3) (by decide) (stmt_payment crossedStmt sc)
  have last := crossed_rises C sc hf
  rw [zero] at count
  rw [if_neg other] at pay
  rcases all sc f [] "t" _ _ _ v pre _ hf ⟨rfl, rfl, formed⟩ (kept _ run) hs (fun localCase =>
      Nat.lt_asymm (SliceCodings.local_bounds C sc (fun _ => 0) f [] localCase).2 last.1)
    with h | ⟨-, h⟩ | ⟨-, -, h⟩
  · exact Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq h count)
  · exact Nat.not_lt.mpr paid (Nat.lt_of_lt_of_eq h pay)
  · exact Nat.lt_asymm last.2 h

/-- **A copy alone is no guard**: at the malformed view `malformedStart`, in the empty scope, the
payment rises above the copy, whatever the last component is. -/
theorem malformed_fails (q : Call → ElabScope → Nat) :
    ¬ RawBoundsAt inlineSliceOpenV2 (fun _ f _ => f = "#sliceCopy")
      (value DispatchReserve.leading) (value DispatchReserve.payment) q := fun all => by
  obtain ⟨-, s, ⟨run, hs⟩, rise⟩ := SliceOpenBoundsV2.malformed_rises
  have ⟨count, pay⟩ := parent_eq (sc := { funs := [] }) (f := "#sliceCopy") rfl (.inr rfl)
  have high := Nat.lt_of_lt_of_le (n := 6) (by unfold RawExpr.mapMSlack; omega) rise
  have paid := Nat.lt_of_lt_of_le high (stmt_payment s { funs := [] })
  have copy : SlicePayment.cost LoopPaymentV2.charges (.call "#sliceCopy" [malformedStart]) = 6 := rfl
  rcases all { funs := [] } "#sliceCopy" [] _ _ _ _ _ _ s rfl rfl run hs (fun localCase =>
      Nat.not_le.mpr high (copy ▸ SliceNested.local_payment localCase "#sliceCopy" []))
    with h | ⟨-, h⟩ | ⟨-, h, -⟩
  · exact Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq h count)
  · exact Nat.lt_asymm paid (Nat.lt_of_lt_of_eq h pay)
  · exact Nat.ne_of_gt paid (h.trans pay)

/-- **`RawBounds` itself fails at the reserved rank**, if the production opener returns what the total
one does at the single view `crossed`. That premise is evaluated below and not proved. -/
theorem not_rawBounds (C : Contract)
    (kept : ∀ out, inlineSliceOpenV2 "t" crossed = .ok out → inlineSliceOpen "t" crossed = .ok out) :
    ¬ SliceNested.RawBounds (value DispatchReserve.leading) (value DispatchReserve.payment) (refined C) :=
  fun all => formed_fails C (sc := { funs := [] }) (f := "#sliceAt") rfl (by decide) (by decide) kept
    fun sc f rest t b i j v pre s hf _ => all sc f rest t b i j v pre s hf

#guard match inlineSliceOpen "t" crossed, inlineSliceOpenV2 "t" crossed with
  | .ok (v, p), .ok (v', p') => reprStr (v.base, v.off, v.fin, p) == reprStr (v'.base, v'.off, v'.fin, p')
  | _, _ => false

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceRawBoundsReserved.production_bounds' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms production_bounds
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceRawBoundsReserved.malformed_fails' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms malformed_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceRawBoundsReserved.not_rawBounds' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms not_rawBounds

end Solidity.ElabKnotLaws.RankClosed.SliceRawBoundsReserved
