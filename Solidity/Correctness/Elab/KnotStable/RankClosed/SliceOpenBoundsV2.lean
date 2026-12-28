import Solidity.Correctness.Elab.SliceOpenDepth
import Solidity.Correctness.Elab.KnotStable.RankClosed.SlicePayment

/-!
# The total `inlineSliceOpenV2` does not raise a charge

Bounds on the statements that `SliceOpenDepth.inlineSliceOpenV2` writes, for weights free on atoms,
member reads, `<=`, `+` and `-` (`Flat`), as `OutputCodings.count u` and `SlicePayment.cost u` are.
All bounds are from a state with no view, at calls charged as `NodeCharges` asks, and for
expressions that are `Fit`: every `#slice` has three arguments (`Formed`), or the charges are `Plain`.

* `map_node_le`: mapping `nodeF slicePackV2` over such an expression does not raise its charge, at
  any depth, and leaves the `SliceSt` as it was. `node_iff`: `NodeCharges` is exact for one
  node at `Formed` expressions. Exactness for the whole map is not proved.
* `open_writes`: opening such a `#sliceRaw` writes only declarations and `require`s, each of an
  expression charged at most the call. `raw_count` and `raw_payment` are the bounds in the bodies of
  `SliceCodings.RawOpens` and `SlicePayment.RawOpens`, with `inlineSliceOpenV2` as producer.
* `settled_opens`: the count at `settled (codingCost sc)`, in every scope, with no premise.
* `sliced_opens`: the payment at `sliced hoistWeights.call`, where the view is `Formed`: every
  `#slice` in it has three arguments.

**The payment needs a premise on the view.** A `#slice` of one argument in a bound is written as
nested `#sliceCopy` up to the cut of `RawExpr.mapM` (`malformed_open`). The view is charged three,
the statement at least `3 * RawExpr.mapMSlack` (`malformed_rises`), so the bound over all raw views
is false (`not_sliced_opens`). `SlicePayment.sliced_noRise` assumes such a bound: a version for this
producer must exclude those views, for instance by `Formed`, which nothing here derives.

Neither `RawOpens` is proved for the production `inlineSliceOpen`, and
`Solidity.Goals.elabKernelTotal` stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.SliceOpenBoundsV2
open Semantics ElabV3 ElabSliceOpen SliceOpenDepth OutputCodings
open SlicePayment (cost stmtCost withCalls sliced)
open EncoderCodings (stmtCount)
open SliceCodings (settled)

variable {w : ExprWeights} {u : String → Nat} {m : Nat} {α β : Type} {I : SliceSt → Prop}

/-! ## The conditions -/

/-- A `#slice` without exactly three arguments. -/
def ill : RawExpr → Bool
  | .call f as => f == "#slice" && as.length != 3
  | _ => false

/-- Every `#slice` in the expression has three arguments: a base and two bounds. -/
abbrev Formed (e : RawExpr) : Prop := e.any ill = false

/-- **The charges of calls at which no node raises a `Formed` expression** (`node_iff`). With no
view, neither `#sliceIndex` nor the view marker is written, so they need no condition. -/
structure NodeCharges (u : String → Nat) : Prop where
  refused : u sliceRefusedName = 0
  copy : u "#sliceCopy" + u "#sliceRaw" ≤ u "#slice"
  element : u "#sliceAt" = 0
  length : u "#sliceLength" + u "#sliceRaw" ≤ u "#slice"
  decode : u "#sliceDecode" ≤ u "abi.decode"

/-- The charges at which a `#slice` of another arity does not rise either. -/
def Plain (u : String → Nat) : Prop := u "#sliceCopy" = 0 ∧ u "#sliceLength" = 0

/-- What the bounds ask of an expression: nothing where the charges are `Plain`. -/
def Fit (u : String → Nat) (e : RawExpr) : Prop := Plain u ∨ Formed e

/-- Weights that charge nothing for what opening writes itself, except for calls. -/
structure Flat (w : ExprWeights) : Prop where
  atom : w.atom = 0
  unary : w.unary = 0
  le : w.binary .le = 0
  add : w.binary .add = 0
  sub : w.binary .sub = 0

theorem flat_count (u : String → Nat) : Flat (callWeights u) := ⟨rfl, rfl, rfl, rfl, rfl⟩
theorem flat_cost (u : String → Nat) : Flat (withCalls u) := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A rewrite of `e` that does not raise the charge, and keeps the arities. -/
def Step (w : ExprWeights) (e e' : RawExpr) : Prop :=
  Fit w.call e → exprPotential w e' ≤ exprPotential w e ∧ Fit w.call e'

/-- Reduce shapes and charges to those of the parts. -/
local macro "shape" l:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp [Step, Fit, Formed, RawExpr.any, ill, exprPotential, exprPotentials] $[$l]?)

/-! ## Runs from a state with no view -/

/-- From a state that meets `I`, `x` ends in one and returns a `Q`. -/
def Runs (I : SliceSt → Prop) (x : SliceM α) (Q : α → Prop) : Prop :=
  ∀ f s, I s → I (x f s).2 ∧ Q (x f s).1.1

theorem Runs.pure {a : α} {Q : α → Prop} (h : Q a) : Runs I (pure a) Q := fun _ _ hs => ⟨hs, h⟩
theorem Runs.bind {x : SliceM α} {f : α → SliceM β} {P : α → Prop} {Q : β → Prop}
    (hx : Runs I x P) (hf : ∀ a, P a → Runs I (f a) Q) : Runs I (x >>= f) Q :=
  fun g s hs => let ⟨hi, hp⟩ := hx g s hs; hf _ hp _ _ hi
theorem Runs.cond {x : SliceM α} {Q : α → Prop} (h : Runs I x Q) : Runs I (sliceCond x) Q :=
  fun g s hs => h (g.1, true) s hs
theorem Runs.get : Runs I (getThe SliceSt) I := fun _ _ hs => ⟨hs, hs⟩
theorem Runs.modify {f : SliceSt → SliceSt} (h : ∀ s, I s → I (f s)) :
    Runs I (modifyThe SliceSt f) fun _ => True := fun _ s hs => ⟨h s hs, trivial⟩

/-! ## One node, and its map -/

private theorem Step.rfl {e : RawExpr} : Step w e e := fun h => ⟨Nat.le_refl _, h⟩

private theorem Runs.list {f : RawExpr → SliceM RawExpr} (hf : ∀ e, Runs I (f e) (Step w e)) :
    ∀ as : List RawExpr, Runs I (as.mapM f) fun bs => bs.length = as.length ∧
      ((∀ a ∈ as, Fit w.call a) →
        exprPotentials w bs ≤ exprPotentials w as ∧ ∀ b ∈ bs, Fit w.call b)
  | [] => .pure ⟨_root_.rfl, fun h => ⟨Nat.le_refl _, h⟩⟩
  | a :: as => by
    rw [List.mapM_cons]
    refine .bind (hf a) fun b hb => .bind (Runs.list hf as) fun bs hs => .pure ⟨by simp [hs.1], ?_⟩
    simp only [Step, exprPotentials, List.forall_mem_cons] at *; grind

/-- A map rises no more than its node, at every cut. -/
theorem Runs.mapM (atom : w.atom = 0) {f : RawExpr → SliceM RawExpr}
    (hf : ∀ e, Runs I (f e) (Step w e)) : ∀ k e, Runs I (RawExpr.mapMFuel f k e) (Step w e)
  | 0, _ => .pure fun _ => ⟨Nat.le_trans (Nat.le_of_eq atom) (Nat.zero_le _), .inr (by
      show (RawExpr.num _).any ill = false; simp [RawExpr.any, ill])⟩
  | k + 1, e => by
    have ih := Runs.mapM atom hf k
    rw [RawExpr.mapMFuel_succ]
    refine .bind (hf e) fun mid hm => ?_
    cases mid
    case num | name | bool | env => exact .pure hm
    case call | named | tuple =>
      refine .bind (Runs.list ih _) fun bs hs => .pure fun he => ?_
      have := hm he; have := hs.2
      shape at *; grind
    all_goals
      repeat refine .bind (ih _) fun _ _ => ?_
      refine .pure fun he => ?_
      shape at *; grind

/-- With no view, packing trades `#slice` for `#sliceRaw`, or keeps what is not a slice. -/
theorem pack_le (raw : w.call "#sliceRaw" ≤ w.call "#slice") (e : RawExpr) :
    Step w e (slicePackV2 [] e) := by
  fun_induction slicePackV2 [] e
  · simp_all [lookupBy]
  · exact .rfl
  · intro h; shape at *; grind
  · exact .rfl

/-- A slice of three arguments pays, once packed, for a call of charge `n` around it. -/
theorem pack_paid {n : Nat} (paid : n + w.call "#sliceRaw" ≤ w.call "#slice") (as : List RawExpr)
    (h : n = 0 ∨ Formed (.call "#slice" as)) (fit : Fit w.call (.call "#slice" as)) :
    n + exprPotential w (slicePackV2 [] (.call "#slice" as)) ≤
      exprPotential w (.call "#slice" as) := by
  rcases h with rfl | h
  · have := (pack_le (w := w) (by omega) _ fit).1; omega
  · match as, (show as.length = 3 by shape at h; exact h.1) with
    | [b, i, j], _ =>
      have := (pack_le (w := w) (by omega) b (by shape at *; grind)).1
      rw [slicePackV2]; simp only [exprPotential, exprPotentials]; omega

private theorem viewish {v : RawExpr} (h : ¬ (!sliceViewish [] v) = true) :
    ∃ as, v = .call "#slice" as := by cases v <;> simp_all [sliceViewish, lookupBy]

private theorem refuse_step (flat : Flat w) (c : NodeCharges w.call) (e : RawExpr) (why : String) :
    Step w e (sliceRefuse why) := fun _ => by
  have := flat.atom; have := c.refused
  exact ⟨by simp only [sliceRefuse, exprPotential, exprPotentials]; omega,
    .inr (by simp [Formed, sliceRefuse, sliceRefusedName, RawExpr.any, ill])⟩

/-- **One node, at every depth**: it does not raise a `Fit` expression, and it keeps any `I` that
says that no view is open. -/
theorem node_runs (flat : Flat w) (c : NodeCharges w.call) (hI : ∀ s, I s → s.1 = []) :
    ∀ n e, Runs I (nodeF slicePackV2 n e) (Step w e)
  | 0, e => by rw [nodeF]; exact .pure (refuse_step flat c e _)
  | n + 1, e => by
    have map (e) : Runs I (e.mapM (nodeF slicePackV2 n)) (Step w e) :=
      .mapM flat.atom (node_runs flat c hI n) _ e
    have ⟨_, copy, element, length, decode⟩ := c
    have packed (as) (h : Fit w.call (.call "#slice" as)) :
        w.call "#sliceCopy" + exprPotential w (slicePackV2 [] (.call "#slice" as)) ≤
            exprPotential w (.call "#slice" as) ∧
          w.call "#sliceLength" + exprPotential w (slicePackV2 [] (.call "#slice" as)) ≤
            exprPotential w (.call "#slice" as) ∧ Fit w.call (slicePackV2 [] (.call "#slice" as)) :=
      ⟨pack_paid copy as (h.imp_left (·.1)) h, pack_paid length as (h.imp_left (·.2)) h,
        (pack_le (by omega) _ h).2⟩
    rw [nodeF]; unfold nodeBody
    refine .bind .get fun s hs => ?_
    simp only [hI s hs]
    split
    case h_1 | h_2 | h_3 =>
      refine .bind .get fun s hs => ?_
      split <;> (try split) <;> first | exact .pure (refuse_step flat c _ _) | exact .pure .rfl
    case h_5 x a b =>
      refine .bind (map x) fun x' hx => .bind (P := fun p => Step w a p.1 ∧ Step w b p.2)
        (.cond (.bind (map a) fun a' ha => .bind (map b) fun b' hb => .pure ⟨ha, hb⟩))
        fun p hp => .pure fun h => ?_
      shape at *; grind
    case h_6 op a b =>
      cases op <;> first
        | exact .pure .rfl
        | (refine .bind (.pure trivial (Q := fun _ => True)) fun _ _ => .bind (map a) fun a' ha =>
            .bind (.cond (map b)) fun b' hb => .pure fun h => ?_
           shape at *; grind)
    case h_9 as _ =>
      refine .pure fun h => ?_
      have := packed as h
      simp only [exprPotential, exprPotentials] at *
      exact ⟨by omega, by shape at *; grind⟩
    case h_10 | h_11 => exact .pure .rfl
    all_goals
      split
      · exact .pure .rfl
      · obtain ⟨as, rfl⟩ := viewish (by assumption)
        refine .pure fun h => ?_
        have := packed as (by shape at *; grind)
        have := flat.unary
        simp only [exprPotential, exprPotentials] at *
        exact ⟨by omega, by shape at *; grind⟩

/-- **Mapping the node over a `Fit` expression does not raise its charge**, at every depth, from
every state with no view; and the map leaves the state as it was. -/
theorem map_node_le (flat : Flat w) (c : NodeCharges w.call) (n : Nat) {e : RawExpr}
    (fit : Fit w.call e) (f : Bool × Bool) (s : SliceSt) (h : s.1 = []) :
    exprPotential w (e.mapM (nodeF slicePackV2 n) f s).1.1 ≤ exprPotential w e ∧
      (e.mapM (nodeF slicePackV2 n) f s).2 = s :=
  have run := Runs.mapM (I := (· = s)) flat.atom
    (node_runs flat c (fun s' (hs : s' = s) => hs ▸ h) n) _ e f s rfl
  ⟨(run.2 fit).1, run.1⟩

/-- `map_node_le` at the count of codings and at the loop payment. -/
theorem map_charges_le (c : NodeCharges u) (n : Nat) {e : RawExpr} (fit : Fit u e)
    (f : Bool × Bool) (s : SliceSt) (h : s.1 = []) :
    count u (e.mapM (nodeF slicePackV2 n) f s).1.1 ≤ count u e ∧
      cost u (e.mapM (nodeF slicePackV2 n) f s).1.1 ≤ cost u e :=
  ⟨(map_node_le (flat_count u) c n fit f s h).1, (map_node_le (flat_cost u) c n fit f s h).1⟩

private def zeros : RawExpr := .call "#slice" [.num 0, .num 0, .num 0]

/-- **The conditions are exact for one node**: they hold just where no node raises a `Formed`
expression, over all depths. -/
theorem node_iff (flat : Flat w) : NodeCharges w.call ↔ ∀ n e, Formed e → ∀ f s, s.1 = [] →
    exprPotential w (nodeF slicePackV2 n e f s).1.1 ≤ exprPotential w e := by
  refine ⟨fun c n e he f s h => ((node_runs (I := (·.1 = [])) flat c (fun _ h => h) n e f s h).2
    (.inr he)).1, fun all => ?_⟩
  have run (n e r) (hr : nodeF slicePackV2 n e (false, false) ([], [], 0, #[]) =
      ((r, (false, false)), ([], [], 0, #[])))
      (he : Formed e := by simp [Formed, RawExpr.any, ill, zeros]) :
      exprPotential w r ≤ exprPotential w e := by
    simpa only [hr] using all n e he (false, false) ([], [], 0, #[]) rfl
  have pack : slicePackV2 [] zeros = .call "#sliceRaw" [.num 0, .num 0, .num 0] := by
    simp [zeros, slicePackV2]
  have h₁ := run 0 (.num 0) _ (by rw [nodeF]; rfl)
  have h₂ := run 1 zeros (.call "#sliceCopy" [slicePackV2 [] zeros]) (by rw [nodeF]; rfl)
  have h₃ := run 1 (.index zeros zeros) (.call "#sliceAt" [slicePackV2 [] zeros, zeros])
    (by rw [nodeF]; rfl)
  have h₄ := run 1 (.field zeros "length") (.call "#sliceLength" [slicePackV2 [] zeros])
    (by rw [nodeF]; rfl)
  have h₅ := run 1 (.call "abi.decode" [zeros, zeros])
    (.call "#sliceDecode" [slicePackV2 [] zeros, zeros]) (by rw [nodeF]; rfl)
  rw [pack] at h₂ h₃ h₄ h₅
  have := flat.atom; have := flat.unary
  simp only [zeros, sliceRefuse, exprPotential, exprPotentials] at h₁ h₂ h₃ h₄ h₅
  constructor <;> omega

/-! ## Opening -/

/-- The statements that opening writes, with an expression charged at most `m`. -/
inductive Writes (w : ExprWeights) (m : Nat) : RawStmt → Prop
  | base (T x) {e} (h : exprPotential w e ≤ m) : Writes w m (.declMemory T x (some e))
  | bound (T x) {e} (h : exprPotential w e ≤ m) : Writes w m (.decl T x (some e))
  | check {e} (h : exprPotential w e ≤ m) : Writes w m (.require e)

private theorem push {ss : Array RawStmt} {r : RawStmt} (hs : ∀ r ∈ ss, Writes w m r)
    (h : Writes w m r) : ∀ r' ∈ ss.push r, Writes w m r' :=
  fun _ hr => (Array.mem_push.mp hr).elim (hs _) (· ▸ h)

private theorem bound_writes (flat : Flat w) (t base sfx : String) {x : RawExpr}
    (hx : exprPotential w x ≤ m) {ss : Array RawStmt} (hs : ∀ r ∈ ss, Writes w m r) :
    exprPotential w (bindBound t base sfx x ss).1 ≤ m ∧
      ∀ r ∈ (bindBound t base sfx x ss).2, Writes w m r := by
  unfold bindBound
  split
  · exact ⟨hx, hs⟩
  · exact ⟨by simp only [exprPotential, flat.atom, Nat.zero_le], push hs (.bound _ _ hx)⟩

/-- No view is open, and what was written is charged at most `m`. -/
private def Opened (w : ExprWeights) (m : Nat) (s : SliceSt) : Prop :=
  s.1 = [] ∧ ∀ r ∈ s.2.2.2, Writes w m r

/-- The bounds of an opened view are charged at most `m`. -/
private def Bounded (w : ExprWeights) (m : Nat) (o : Option SliceView) : Prop :=
  ∀ v, o = some v → exprPotential w v.off ≤ m ∧ exprPotential w v.fin ≤ m

/-- **Opening, at every depth**: all it writes is charged at most the call that is opened. -/
private theorem open_runs (flat : Flat w) (c : NodeCharges w.call) : ∀ n t b i j,
    Fit w.call (.call "#sliceRaw" [b, i, j]) → exprPotential w (.call "#sliceRaw" [b, i, j]) ≤ m →
    Runs (Opened w m) (openF slicePackV2 n t b i j) (Bounded w m)
  | 0, t, b, i, j, _, _ => by rw [openF]; exact .pure nofun
  | n + 1, t, b, i, j, fit, le => by
    have low : (Fit w.call b ∧ exprPotential w b ≤ m) ∧ (Fit w.call i ∧ exprPotential w i ≤ m) ∧
        Fit w.call j ∧ exprPotential w j ≤ m := by shape at *; grind
    have mapped {e} (he : Fit w.call e ∧ exprPotential w e ≤ m) :
        Runs (Opened w m) (e.mapM (nodeF slicePackV2 n)) (exprPotential w · ≤ m) :=
      fun f s h => (Runs.mapM flat.atom (node_runs flat c (fun _ h => h.1) n) _ e f s h).imp_right
        fun h => Nat.le_trans (h he.1).1 he.2
    have both {x y} (hx : exprPotential w x ≤ m) (hy : exprPotential w y ≤ m) :
        exprPotential w (sliceAdd x y) ≤ m ∧ exprPotential w (sliceSub x y) ≤ m ∧
          exprPotential w (.binop .le x y) ≤ m := by
      rw [sliceAdd_potential_max w flat.atom flat.add, sliceSub_potential_max w flat.atom flat.sub]
      simp only [exprPotential, flat.le]; omega
    rw [openF]; unfold openWith
    extract_lets t toEnd body
    have hbody (outer : SliceView) (off : exprPotential w outer.off ≤ m)
        (fin : exprPotential w outer.fin ≤ m) : Runs (Opened w m) (body outer) (Bounded w m) := by
      have len := (both fin off).2.1
      dsimp -zeta -zetaHave only [body]
      refine .bind (mapped low.2.1) fun i' hi => .bind (P := (exprPotential w · ≤ m)) ?_
        fun j' hj => ?_
      · split
        · exact .pure len
        · exact mapped low.2.2
      have hs := bound_writes flat t outer.base "s" hi (ss := #[]) (by simp)
      have he := bound_writes flat t outer.base "e" hj hs.2
      extract_lets bind ss₂ ss₃
      have h₂ : ∀ r ∈ ss₂, Writes w m r := by
        unfold ss₂
        repeat' split
        all_goals first
          | exact he.2
          | exact push he.2 (.check (both hs.1 he.1).2.2)
          | exact push he.2 (.check (by simp only [exprPotential, flat.atom, Nat.zero_le]))
      have h₃ : ∀ r ∈ ss₃, Writes w m r := by
        unfold ss₃
        split <;> first | exact h₂ | exact push h₂ (.check (both he.1 len).2.2)
      have ho := bound_writes flat t outer.base "o" (both off hs.1).1 h₃
      have hf := bound_writes flat t outer.base "f" (both off he.1).1 ho.2
      exact .bind (.modify fun s h => ⟨h.1, fun r hr =>
        (Array.mem_append.mp hr).elim (h.2 r) (hf.2 r)⟩) fun _ _ => .pure fun v hv => by
          cases hv; exact ⟨ho.1, hf.1⟩
    clear_value body
    have fresh (name : String) : exprPotential w (.num 0) ≤ m ∧
        exprPotential w (.field (.name name) "length") ≤ m := by
      simp only [exprPotential, flat.atom, flat.unary]; omega
    have capture (name : String) := Runs.bind (.modify (I := Opened w m)
      (f := fun (vs, origins, k, pre) =>
        (vs, origins, k, pre.push (.declMemory (.named "#sliceBase") name (some b))))
      fun s h => ⟨h.1, push h.2 (.base _ _ low.1.2)⟩) fun _ _ =>
        hbody { base := name, off := .num 0, fin := .field (.name name) "length" }
          (fresh name).1 (fresh name).2
    split
    case h_1 => exact .bind .get fun s hs => by simp only [hs.1, lookupBy]; exact capture _
    case h_2 =>
      have := low.1.2; simp only [exprPotential, exprPotentials] at this
      exact hbody _ (by dsimp only; omega) (by dsimp only; omega)
    case h_5 => exact capture _
    all_goals
      refine .bind (open_runs flat c n _ _ _ _ ?_ ?_) fun o ho => ?_
      · have := low.1.1; shape at *; grind
      · have := low.1.2; have := c.copy; simp only [exprPotential, exprPotentials] at *; omega
      · cases o <;> first | exact .pure nofun | exact hbody _ (ho _ rfl).1 (ho _ rfl).2

/-- **What `inlineSliceOpenV2` writes** at a raw slice, for any weights that are `Flat`. -/
theorem open_writes (flat : Flat w) (c : NodeCharges w.call) {t : String} {b i j : RawExpr}
    {v : SliceView} {pre : List RawStmt} (fit : Fit w.call (.call "#sliceRaw" [b, i, j]))
    (h : inlineSliceOpenV2 t (.call "#sliceRaw" [b, i, j]) = .ok (v, pre)) :
    ∀ s ∈ pre, Writes w (exprPotential w (.call "#sliceRaw" [b, i, j])) s := by
  have run := open_runs flat c (nest 1 (.call "#sliceRaw" [b, i, j]) + 1) t b i j fit
    (Nat.le_refl _) (false, false) ([], [], 0, #[]) ⟨rfl, by simp⟩
  rw [openF] at run
  simp only [inlineSliceOpenV2, inlineOpenF, inlineBody, StateT.run', StateT.run, Functor.map,
    StateT.map] at h
  generalize openWith _ _ t b i j (false, false) _ = out at h run
  obtain ⟨⟨_ | v, f⟩, vs, os, k, ss⟩ := out <;> cases h
  exact fun s hs => run.1.2 s (Array.mem_toList_iff.mp hs)

/-- The count: the body of `SliceCodings.RawOpens` for `inlineSliceOpenV2`, at a `Fit` slice. -/
theorem raw_count (c : NodeCharges u) {t : String} {b i j : RawExpr} {v : SliceView}
    {pre : List RawStmt} (fit : Fit u (.call "#sliceRaw" [b, i, j]))
    (h : inlineSliceOpenV2 t (.call "#sliceRaw" [b, i, j]) = .ok (v, pre)) :
    ∀ s ∈ pre, stmtCount u s ≤ count u (.call "#sliceRaw" [b, i, j]) := fun s hs => by
  refine EncoderCodings.stmtCount_le.mpr ?_
  cases open_writes (flat_count u) c fit h s hs <;> rename_i h <;>
    simpa [statementCallExprs, RawStmt.exprs, RawStmt.blocks] using h

/-- `SlicePayment.RawPrelude` for `inlineSliceOpenV2`: a statement that opens a raw slice. -/
inductive RawPreludeV2 : RawExpr → RawStmt → Prop
  | opened {t : String} {b i j : RawExpr} {v : SliceView} {pre : List RawStmt} {s : RawStmt}
      (h : inlineSliceOpenV2 t (.call "#sliceRaw" [b, i, j]) = .ok (v, pre)) (hs : s ∈ pre) :
      RawPreludeV2 (.call "#sliceRaw" [b, i, j]) s

/-- The payment: the body of `SlicePayment.RawOpens` for `inlineSliceOpenV2`, at a `Fit` view. -/
theorem raw_payment (c : NodeCharges u) {view : RawExpr} {s : RawStmt} (fit : Fit u view)
    (h : RawPreludeV2 view s) : stmtCost u s ≤ cost u view := by
  obtain ⟨h, hs⟩ := h
  cases open_writes (flat_cost u) c fit h s hs <;> rename_i h <;>
    simpa [stmtCost, ElabLoopMeasure.stmtCount, LoopCodings.peak, LoopCodings.most, RawStmt.exprs]
      using h

/-! ## The two charges -/

/-- The settled charges of codings meet the conditions, and are `Plain`. -/
theorem settled_nodes (sc : ElabScope) :
    NodeCharges (settled (codingCost sc)) ∧ Plain (settled (codingCost sc)) := by
  constructor <;> constructor <;> simp [settled, codingCost, coders, sliceRefusedName,
    abiDecodeName]

/-- The charges of the payment with `#slice` as dear as its copy meet the conditions. -/
theorem sliced_nodes : NodeCharges (sliced LoopPayment.hoistWeights.call) := by
  constructor <;> decide

/-- **`SliceCodings.RawOpens` for `inlineSliceOpenV2`** at the settled charges, in every scope
and at every expression, also where a `#slice` is malformed. -/
theorem settled_opens (sc : ElabScope) : ∀ t b i j v pre,
    inlineSliceOpenV2 t (.call "#sliceRaw" [b, i, j]) = .ok (v, pre) → ∀ s ∈ pre,
      stmtCount (settled (codingCost sc)) s ≤
        count (settled (codingCost sc)) (.call "#sliceRaw" [b, i, j]) :=
  fun _ _ _ _ _ _ h => raw_count (settled_nodes sc).1 (.inl (settled_nodes sc).2) h

/-- **`SlicePayment.RawOpens` for `inlineSliceOpenV2`** at `sliced`, where every `#slice` of the
view has three arguments. Without a premise it is false (`not_sliced_opens`). -/
theorem sliced_opens (view : RawExpr) (s : RawStmt) (formed : Formed view)
    (h : RawPreludeV2 view s) : stmtCost (sliced LoopPayment.hoistWeights.call) s ≤
      cost (sliced LoopPayment.hoistWeights.call) view := raw_payment sliced_nodes (.inr formed) h

/-! ## A malformed slice -/

/-- A slice of an empty view that starts at a `#slice` of one argument. -/
abbrev malformedStart : RawExpr := SlicePayment.startAt malformed

private theorem copies_cost (u : String → Nat) : ∀ n, cost u (copies n) = n * u "#sliceCopy"
  | 0 => by rw [Nat.zero_mul]; rfl
  | n + 1 => by
    have : cost u (copies (n + 1)) = u "#sliceCopy" + max (cost u (copies n)) 0 := rfl
    rw [this, copies_cost u n, Nat.succ_mul]; omega

private theorem inlineBody_raw (opn : Opener) (t : String) (b i j : RawExpr) :
    inlineBody opn t (.call "#sliceRaw" [b, i, j]) = (do
      let (v, (_, _, _, pre)) := ((opn t b i j).run' (false, false)).run ([], [], 0, #[])
      let some v := v | throw "an inline calldata slice cannot be opened"
      pure (v, pre.toList)) := by cases b <;> rfl

/-- A bound that its map turns into a call is declared, whatever the callbacks are. -/
private theorem start_open (opn : Opener) (node : RawExpr → SliceM RawExpr) (t : String)
    {i : RawExpr} {f : String} {as : List RawExpr} {o : Bool × Bool}
    (map : i.mapM node (false, false) ([], [], 0, #[]) = ((.call f as, o), ([], [], 0, #[]))) :
    ∃ v pre x, inlineBody (openWith opn node) t (SlicePayment.startAt i) = .ok (v, pre) ∧
      .decl (.named "uint") x (some (.call f as)) ∈ pre := by
  unfold SlicePayment.startAt
  rw [inlineBody_raw]; unfold openWith
  simp only [StateT.run', StateT.run, bind, StateT.bind, map, pure, StateT.pure, modifyThe,
    modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, StateT.lift, monadLift,
    MonadLift.monadLift, Functor.map, StateT.map, SliceView.len, sliceSub, if_true]
  simp only [Except.pure]
  refine ⟨_, _, "#slice$" ++ t ++ "$view$" ++ "s", rfl, ?_⟩
  simp only [bindBound_eq, sliceAdd]
  simp; split <;> simp

/-- **The nested copies of `malformed_copies` are written**: opening `malformedStart` declares a
bound with as many `#sliceCopy` as `RawExpr.mapM` has steps. -/
theorem malformed_open (t : String) : ∃ v pre x,
    inlineSliceOpenV2 t malformedStart = .ok (v, pre) ∧
      .decl (.named "uint") x (some (copies (RawExpr.mapMSlack + malformed.fuel))) ∈ pre := by
  have depth : nest 1 malformedStart = 2 := by
    simp [malformedStart, SlicePayment.startAt, malformed, nest, nestList]
  obtain ⟨k, hk⟩ : ∃ k, RawExpr.mapMSlack + malformed.fuel = k + 1 :=
    ⟨RawExpr.mapMSlack + malformed.fuel - 1, by unfold RawExpr.mapMSlack; omega⟩
  unfold inlineSliceOpenV2 inlineOpenF
  rw [depth, hk]
  refine start_open (o := (false, false)) _ _ t ?_
  unfold RawExpr.mapM; rw [hk]
  exact malformed_copies 1 (false, false) ([], [], 0, #[]) rfl (k + 1)

/-- **The payment rises there**: from three to at least three times `RawExpr.mapMSlack`. -/
theorem malformed_rises : cost (sliced LoopPayment.hoistWeights.call) malformedStart = 3 ∧
    ∃ s, RawPreludeV2 malformedStart s ∧ 3 * RawExpr.mapMSlack ≤
      stmtCost (sliced LoopPayment.hoistWeights.call) s := by
  refine ⟨by decide, ?_⟩
  obtain ⟨v, pre, x, h, hs⟩ := malformed_open "t"
  refine ⟨_, .opened h hs, ?_⟩
  have copy : sliced LoopPayment.hoistWeights.call "#sliceCopy" = 3 := by decide
  have := copies_cost (sliced LoopPayment.hoistWeights.call) (RawExpr.mapMSlack + malformed.fuel)
  rw [copy] at this
  refine Nat.le_trans ?_ (Nat.le_trans ((LoopCodings.peak_le.mp (Nat.le_refl _)).1 _ (.head _))
    (Nat.le_add_right _ _))
  rw [this]; omega

/-- **So `SlicePayment.RawOpens` for `inlineSliceOpenV2` is false at `sliced`**. -/
theorem not_sliced_opens : ¬ ∀ view s, RawPreludeV2 view s →
    stmtCost (sliced LoopPayment.hoistWeights.call) s ≤
      cost (sliced LoopPayment.hoistWeights.call) view := fun all => by
  obtain ⟨three, s, h, rise⟩ := malformed_rises
  have := all _ s h
  unfold RawExpr.mapMSlack at rise; omega

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceOpenBoundsV2.map_charges_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms map_charges_le
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceOpenBoundsV2.node_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms node_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceOpenBoundsV2.settled_opens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms settled_opens
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceOpenBoundsV2.sliced_opens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sliced_opens
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceOpenBoundsV2.not_sliced_opens' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms not_sliced_opens

end Solidity.ElabKnotLaws.RankClosed.SliceOpenBoundsV2
