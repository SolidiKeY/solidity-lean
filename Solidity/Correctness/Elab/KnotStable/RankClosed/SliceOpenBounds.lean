import Solidity.Correctness.Elab.KnotStable.RankClosed.SliceOpenBoundsV2

/-!
# Charge bounds for the landed total slice-opening family

`SliceOpenBoundsV2` bounds the family that packs with the total `slicePackV2`. Here the bounds are
for the landed one, `SliceOpenTotal`, which packs with the partial `slicePack`: at every depth and
from every state with no view. That such a state keeps no view is `SliceOpenDepth.family_no_view`.

* `map_node_le`: mapping `sliceNodeF n` over an expression does not raise `exprPotential w` where
  `NodeCharges w` holds, and leaves the state as it was. The charge of a member read is not
  assumed to be zero. `map_iff`: `NodeCharges` is exact over all depths and all expressions with
  three arguments in each `#slice`. With no view the arms that write `#sliceIndex` and the view
  marker are not reached, so neither has a condition.
* `open_recorded`: each statement that `openWith` leaves was there before or is a leaf with no
  source loop (`writes_leaf`), its expressions charged at most the `#sliceRaw` that is opened. This
  is at `Flat` weights that meet `SliceOpenBoundsV2.NodeCharges`: sufficient, not shown exact.
* `landed_payment` and `landed_settled`: the loop payment at `sliced hoistWeights.call` and the
  settled count of codings, for `inlineSliceOpen` with the total family for the partial one
  (`landedOpen`). `hoist_charges`: the landed loop charges do not meet `NodeCharges`, which asks at
  least three of `#slice` where `#sliceCopy` costs three.

**Premises.** All of these but `writes_leaf` and `hoist_charges` assume `PackLaw`: with no view
`slicePack` is `slicePackV2`. The kernel cannot see it, as `slicePack` is `partial`; it is compared
by evaluation below. The bounds on charges also ask that every `#slice` has three arguments
(`Formed`), or that the charges are `Plain` (`Fit`). `landed_malformed` refutes `landed_payment`
without `Formed`, at every depth from 2 on.

Nothing here bounds the production `inlineSliceOpen` or proves either `RawOpens`, and
`Solidity.Goals.elabKernelTotal` stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.SliceOpenBounds
open Semantics ElabV3 SliceOpenTotal ElabSliceOpen SliceOpenDepth OutputCodings
open SliceOpenBoundsV2 (Runs Step Fit Formed Flat Writes ill pack_le pack_paid)
open SlicePayment (cost stmtCost withCalls sliced)
open SliceCodings (settled)

variable {w : ExprWeights} {m n : Nat} {I : SliceSt → Prop} {pack : Pack}

/-! ## Packing -/

/-- `pack` is the total `slicePackV2` where no view is open. -/
def PackAs (pack : Pack) : Prop := ∀ e, pack [] e = slicePackV2 [] e

/-- **The hypothesis on the partial `slicePack`**: with no view it is `slicePackV2`, whose body is
the same. The kernel can neither prove nor refute it. -/
abbrev PackLaw : Prop := PackAs slicePack

-- `PackLaw` evaluated: a name, a nested slice, a slice of another arity, and another call.
#guard [.name "x", .call "#slice" [.call "#slice" [.name "x", .num 1, .num 2], .num 3, .num 4],
  malformed, .call "f" [malformed]].all fun e => reprStr (slicePack [] e) == reprStr (slicePackV2 [] e)

/-- With no view, the node that packs with `pack` is the one that packs with `slicePackV2`. -/
private theorem nodeBody_pack (law : PackAs pack) {v : RawExpr → SliceM (Option SliceView)}
    {f : RawExpr → SliceM RawExpr} (e : RawExpr) (u : Bool × Bool) (s : SliceSt) (h : s.1 = []) :
    nodeBody pack v f e u s = nodeBody slicePackV2 v f e u s := by
  obtain ⟨_, s⟩ := s
  cases h
  unfold nodeBody
  simp only [bind, StateT.bind, getThe, MonadStateOf.get, StateT.get, liftM, monadLift,
    MonadLift.monadLift, StateT.lift, pure, StateT.pure, law _]

/-- From no view, `openF` and `nodeF` agree at `pack` and at `slicePackV2`, at every depth: in
output, flags and state. -/
theorem family_agree (law : PackAs pack) : ∀ n,
    (∀ t b i j, Same (openF pack n t b i j) (openF slicePackV2 n t b i j)) ∧
      ∀ e, Within 0 e (nodeF pack n e) (nodeF slicePackV2 n e)
  | 0 => by
    simp only [openF, nodeF]
    exact ⟨fun _ _ _ _ => .pure trivial, fun _ => .pure (by simp [nest_zero])⟩
  | n + 1 => by
    obtain ⟨ho, hn⟩ := family_agree law n
    simp only [openF, nodeF]
    refine ⟨fun t b i j => .openWith t b i j (fun t b i j _ => ho t b i j) fun x _ => hn x,
      fun e u s hs => ?_⟩
    have ⟨eq, rest⟩ := Agree.nodeBody (w := 0) (pack := pack) (v := viewF pack n)
      (v' := viewF slicePackV2 n) (fun e => by simp [nest_zero]) e (fun x _ => hn x) u s hs
    exact ⟨eq.trans (nodeBody_pack law e u s hs), rest⟩

/-- `inlineSliceOpen`, over the total landed family cut at the depth `n`. -/
abbrev landedOpen (n : Nat) : String → RawExpr → Except String (SliceView × List RawStmt) :=
  inlineBody (openWith (sliceOpenF n) (sliceNodeF n))

/-- Given `PackLaw`, that is `inlineOpenF n` at every depth and expression. -/
theorem landedOpen_eq (law : PackLaw) (n : Nat) (t : String) (e : RawExpr) :
    landedOpen n t e = inlineOpenF n t e := by
  unfold landedOpen inlineOpenF inlineBody
  rw [← (family_slicePack n).1, ← (family_slicePack n).2.2]
  split
  · rename_i b i j
    simp only [StateT.run', StateT.run, Functor.map, StateT.map, (Agree.openWith (w := 0) t b i j
      (fun t b i j _ => (family_agree law n).1 t b i j) (fun x _ => (family_agree law n).2 x)
      _ ([], [], 0, #[]) rfl).1]
  · rfl

/-! ## The node -/

/-- The charges at which the map raises no `Formed` expression, given `PackLaw` (`map_iff`). `SliceOpenBoundsV2.NodeCharges` is the case
of a free member read. -/
structure NodeCharges (w : ExprWeights) : Prop where
  atom : w.atom = 0
  refused : w.call sliceRefusedName = 0
  copy : w.call "#sliceCopy" + w.call "#sliceRaw" ≤ w.call "#slice"
  element : w.call "#sliceAt" ≤ w.unary
  length : w.call "#sliceLength" + w.call "#sliceRaw" ≤ w.unary + w.call "#slice"
  decode : w.call "#sliceDecode" ≤ w.call "abi.decode"

theorem NodeCharges.of_flat (flat : Flat w) (c : SliceOpenBoundsV2.NodeCharges w.call) :
    NodeCharges w :=
  ⟨flat.atom, c.refused, c.copy, Nat.le_trans (Nat.le_of_eq c.element) (Nat.zero_le _),
    Nat.le_trans c.length (Nat.le_add_left ..), c.decode⟩

/-- Reduce shapes and charges to those of the parts. -/
local macro "parts" l:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp [Step, Fit, Formed, RawExpr.any, ill, exprPotential, exprPotentials] $[$l]?)

private theorem step_rfl (e : RawExpr) : Step w e e := fun h => ⟨Nat.le_refl _, h⟩

private theorem refuse_step (c : NodeCharges w) (e : RawExpr) (why : String) :
    Step w e (sliceRefuse why) := fun _ => by
  have := c.atom; have := c.refused
  exact ⟨by simp only [sliceRefuse, exprPotential, exprPotentials]; omega,
    .inr (by simp [Formed, sliceRefuse, sliceRefusedName, RawExpr.any, ill])⟩

/-- **One node, at every depth**, given `PackAs` and `NodeCharges`: it does not raise the charge of
a `Fit` expression. It keeps every property `I` of the state that says that no view is open. -/
theorem node_runs (law : PackAs pack) (c : NodeCharges w) (hI : ∀ s, I s → s.1 = []) :
    ∀ n e, Runs I (nodeF pack n e) (Step w e)
  | 0, e => by rw [nodeF]; exact .pure (refuse_step c e _)
  | n + 1, e => by
    have map (e) : Runs I (e.mapM (nodeF pack n)) (Step w e) :=
      .mapM c.atom (node_runs law c hI n) _ e
    have ⟨_, _, copy, element, length, decode⟩ := c
    have packed (as) (h : Fit w.call (.call "#slice" as)) :=
      And.intro (pack_paid copy as (h.imp_left (·.1)) h) (And.intro
        (pack_paid (n := w.call "#sliceLength" - w.unary) (by omega) as
          (h.imp_left fun h => by have := h.2; omega) h)
        (pack_le (w := w) (by omega) _ h).2)
    have viewish {v} (h : ¬ (!sliceViewish [] v) = true) : ∃ as, v = .call "#slice" as := by
      cases v <;> simp_all [sliceViewish, lookupBy]
    rw [nodeF]; unfold nodeBody
    refine .bind .get fun s hs => ?_
    simp only [hI s hs, law _]
    split
    case h_1 | h_2 | h_3 =>
      refine .bind .get fun s hs => ?_
      split <;> (try split) <;> first | exact .pure (refuse_step c _ _) | exact .pure (step_rfl _)
    case h_5 x a b =>
      refine .bind (map x) fun x' hx => .bind (P := fun p => Step w a p.1 ∧ Step w b p.2)
        (.cond (.bind (map a) fun a' ha => .bind (map b) fun b' hb => .pure ⟨ha, hb⟩))
        fun p hp => .pure fun h => ?_
      parts at *; grind
    case h_6 op a b =>
      cases op <;> first
        | exact .pure (step_rfl _)
        | (refine .bind (.pure trivial (Q := fun _ => True)) fun _ _ => .bind (map a) fun a' ha =>
            .bind (.cond (map b)) fun b' hb => .pure fun h => ?_
           parts at *; grind)
    case h_9 as _ =>
      refine .pure fun h => ?_
      have := packed as h
      simp only [exprPotential, exprPotentials] at *
      exact ⟨by omega, by parts at *; grind⟩
    case h_10 | h_11 => exact .pure (step_rfl _)
    all_goals
      split
      · exact .pure (step_rfl _)
      · obtain ⟨as, rfl⟩ := viewish (by assumption)
        refine .pure fun h => ?_
        have := packed as (by parts at *; grind)
        simp only [exprPotential, exprPotentials] at *
        exact ⟨by omega, by parts at *; grind⟩

/-- **Mapping the node over a `Fit` expression does not raise its charge**, given `PackLaw` and
`NodeCharges`, at every depth and from every state with no view; and the state is unchanged. -/
theorem map_node_le (law : PackLaw) (c : NodeCharges w) (n : Nat) {e : RawExpr}
    (fit : Fit w.call e) (f : Bool × Bool) (s : SliceSt) (h : s.1 = []) :
    exprPotential w (e.mapM (sliceNodeF n) f s).1.1 ≤ exprPotential w e ∧
      (e.mapM (sliceNodeF n) f s).2 = s := by
  rw [← (family_slicePack n).2.2]
  have run := Runs.mapM (I := (· = s)) c.atom
    (node_runs law c (fun s' (hs : s' = s) => hs ▸ h) n) (RawExpr.mapMSlack + e.fuel) e f s rfl
  exact ⟨(run.2 fit).1, run.1⟩

/-! ## The charges are exact for the map -/

/-- `n` calls of `f` around a literal. -/
private def chain (f : String) : Nat → RawExpr
  | 0 => .num 0
  | n + 1 => .call f [chain f n]

private theorem chain_facts (atom : w.atom = 0) {f : String} (hf : f ≠ "#slice") : ∀ n,
    exprPotential w (chain f n) = n * w.call f ∧ n < (chain f n).fuel ∧ Formed (chain f n)
  | 0 => by simp [chain, exprPotential, atom, RawExpr.fuel, Formed, RawExpr.any, ill]
  | n + 1 => by
    have ⟨cost, fuel, formed⟩ := chain_facts atom hf n
    refine ⟨?_, ?_, by simp_all [chain, Formed, RawExpr.any, ill]⟩
    · simp only [chain, exprPotential, exprPotentials, cost, Nat.succ_mul]; omega
    · simp only [chain, RawExpr.fuel, RawExpr.fuelList]; omega

/-- From the state in which `inlineSliceOpen` starts, `x` returns `a` and changes nothing. -/
private abbrev Gives {α : Type} (x : SliceM α) (a : α) : Prop :=
  x (false, false) ([], [], 0, #[]) = ((a, (false, false)), ([], [], 0, #[]))

private theorem chain_map {f : String} (h : f = "#sliceAt" ∨ f = "#sliceDecode") : ∀ m k, m < k →
    Gives (RawExpr.mapMFuel (nodeF slicePackV2 1) k (chain f m)) (chain f m)
  | 0, k + 1, _ => by unfold Gives; rw [RawExpr.mapMFuel_succ]; simp only [chain, nodeF]; rfl
  | m + 1, k + 1, lt => by
    have ih := chain_map h m k (by omega)
    have node : Gives (nodeF slicePackV2 1 (chain f (m + 1))) (chain f (m + 1)) := by
      rcases h with rfl | rfl <;> (rw [nodeF]; rfl)
    unfold Gives at *
    rw [RawExpr.mapMFuel_succ]
    simp only [chain] at node ⊢
    simp only [bind, StateT.bind, node, List.mapM_cons, List.mapM_nil, ih]; rfl

/-- At the depth 0 the map nests refusals until its own cut. -/
private theorem refused_map : ∀ k e u s, exprPotential w
    (RawExpr.mapMFuel (nodeF slicePackV2 0) k e u s).1.1 = k * w.call sliceRefusedName + w.atom
  | 0, _, _, _ => by simp only [Nat.zero_mul, Nat.zero_add]; rfl
  | k + 1, e, u, s => by
    rw [RawExpr.mapMFuel_succ]
    simp only [nodeF, sliceRefuse, bind, StateT.bind, pure, StateT.pure, List.mapM_cons,
      List.mapM_nil]
    refine (?_ : w.call sliceRefusedName + max (exprPotential w
      (RawExpr.mapMFuel (nodeF slicePackV2 0) k _ u s).1.1) 0 = _)
    rw [refused_map k, Nat.succ_mul]; omega

private theorem charges_of_map (all : ∀ n e, Formed e → ∀ f s, s.1 = [] →
    exprPotential w (e.mapM (nodeF slicePackV2 n) f s).1.1 ≤ exprPotential w e) :
    NodeCharges w := by
  have a := all 0 (.num 0) (by simp [Formed, RawExpr.any, ill]) (false, false) ([], [], 0, #[]) rfl
  have b := all 0 (.call sliceRefusedName []) (by simp [Formed, RawExpr.any, ill, sliceRefusedName])
    (false, false) ([], [], 0, #[]) rfl
  unfold RawExpr.mapM at a b
  rw [refused_map] at a b
  simp only [exprPotential, exprPotentials] at a b
  have refused : w.call sliceRefusedName = 0 := by
    rcases Nat.eq_zero_or_pos (w.call sliceRefusedName) with h | h
    · exact h
    · have := Nat.mul_pos (show 0 < RawExpr.mapMSlack + (RawExpr.num 0).fuel by
        simp [RawExpr.fuel]) h
      omega
  have atom : w.atom = 0 := by rw [refused] at b; omega
  let z : RawExpr := .call "#slice" [.num 0, .num 0, .num 0]
  let r : RawExpr := .call "#sliceRaw" [.num 0, .num 0, .num 0]
  have raw (k) : Gives (RawExpr.mapMFuel (nodeF slicePackV2 1) (k + 2) r) r := by
    have num : Gives (RawExpr.mapMFuel (nodeF slicePackV2 1) (k + 1) (.num 0)) (.num 0) :=
      chain_map (f := "#sliceAt") (.inl rfl) 0 _ (Nat.succ_pos k)
    have node : Gives (nodeF slicePackV2 1 r) r := by rw [nodeF]; rfl
    unfold Gives at *
    rw [RawExpr.mapMFuel_succ]
    simp only [r] at node ⊢
    simp only [bind, StateT.bind, node, List.mapM_cons, List.mapM_nil, num]; rfl
  -- A node that packs `z` first, and whose other arguments the map keeps.
  have go (e g rest) (node : Gives (nodeF slicePackV2 1 e) (.call g (slicePackV2 [] z :: rest)))
      (keep : ∀ k, RawExpr.mapMSlack + e.fuel = k + 1 →
        Gives (rest.mapM (RawExpr.mapMFuel (nodeF slicePackV2 1) k)) rest) (formed : Formed e) :
      exprPotential w (.call g (r :: rest)) ≤ exprPotential w e := by
    have le := all 1 e formed (false, false) ([], [], 0, #[]) rfl
    obtain ⟨k, hk⟩ : ∃ k, RawExpr.mapMSlack + e.fuel = k + 2 + 1 :=
      ⟨RawExpr.mapMSlack + e.fuel - 3, by unfold RawExpr.mapMSlack; omega⟩
    have keep := keep _ hk
    rw [show slicePackV2 [] z = r by simp [z, r, slicePackV2]] at node
    have raw := raw k
    unfold Gives at *; unfold RawExpr.mapM at le
    rw [hk, RawExpr.mapMFuel_succ] at le
    simp only [bind, StateT.bind, node, List.mapM_cons, raw, keep] at le
    exact le
  have copy := go z "#sliceCopy" [] (by rw [nodeF]; rfl) (fun _ _ => rfl)
    (by simp [z, Formed, RawExpr.any, ill])
  have length := go (.field z "length") "#sliceLength" [] (by rw [nodeF]; rfl) (fun _ _ => rfl)
    (by simp [z, Formed, RawExpr.any, ill])
  -- Long enough that a charge of the call that packs shows beside the slice.
  obtain ⟨m, hm⟩ : ∃ m, m = w.call "#slice" + w.unary + w.call "abi.decode" + 1 := ⟨_, rfl⟩
  have ⟨atCost, atFuel, atFormed⟩ := chain_facts atom (f := "#sliceAt") (by decide) m
  have ⟨decCost, decFuel, decFormed⟩ := chain_facts atom (f := "#sliceDecode") (by decide) m
  have keep {f} (h : f = "#sliceAt" ∨ f = "#sliceDecode") (k) (lt : m < k) :
      Gives ([chain f m].mapM (RawExpr.mapMFuel (nodeF slicePackV2 1) k)) [chain f m] := by
    have := chain_map h m k lt
    unfold Gives at *
    simp only [List.mapM_cons, List.mapM_nil, bind, StateT.bind, this]; rfl
  have element := go (.index z (chain "#sliceAt" m)) "#sliceAt" _ (by rw [nodeF]; rfl)
    (fun k hk => keep (.inl rfl) k (by
      rw [RawExpr.fuel] at hk; unfold RawExpr.mapMSlack at hk; omega))
    (by simp [z, Formed, RawExpr.any, ill] at atFormed ⊢; exact atFormed)
  have decode := go (.call "abi.decode" [z, chain "#sliceDecode" m]) "#sliceDecode" _
    (by rw [nodeF]; rfl) (fun k hk => keep (.inr rfl) k (by
      simp only [RawExpr.fuel, RawExpr.fuelList] at hk; unfold RawExpr.mapMSlack at hk; omega))
    (by simp [z, Formed, RawExpr.any, ill] at decFormed ⊢; exact decFormed)
  simp only [z, r, exprPotential, exprPotentials, atCost, decCost, atom] at copy length element decode
  have big (x : Nat) (h : 0 < x) : m ≤ m * x := Nat.le_mul_of_pos_right _ h
  have := big (w.call "#sliceAt"); have := big (w.call "#sliceDecode")
  exact ⟨atom, refused, by omega, by omega, by omega, by omega⟩

/-- **The charges are exact for the map**, given `PackLaw`: `NodeCharges` holds just where mapping
the node raises no `Formed` expression, over all depths and all states with no view. -/
theorem map_iff (law : PackLaw) : NodeCharges w ↔ ∀ n e, Formed e → ∀ f s, s.1 = [] →
    exprPotential w (e.mapM (sliceNodeF n) f s).1.1 ≤ exprPotential w e := by
  refine ⟨fun c n e he f s h => (map_node_le law c n (.inr he) f s h).1, fun all =>
    charges_of_map fun n e he f s h => ?_⟩
  have := all n e he f s h
  rw [← (family_slicePack n).2.2] at this
  exact (congrArg (exprPotential w ·.1.1) (Agree.mapM (w := 0) (k := 0) (fun e _ =>
    (family_agree law n).2 e) (RawExpr.mapMSlack + e.fuel) e (by simp [nest_zero]) f s h).1) ▸ this

/-! ## Opening -/

/-- What opening writes is a leaf with no source loop, whose expressions are charged at most `m`. -/
theorem writes_leaf {r : RawStmt} (h : Writes w m r) :
    r.blocks = [] ∧ ElabLoopMeasure.stmtCount r = 0 ∧ statementCallExprs r = r.exprs ∧
      ∀ e ∈ r.exprs, exprPotential w e ≤ m := by
  cases h <;> simpa [RawStmt.blocks, ElabLoopMeasure.stmtCount, statementCallExprs, RawStmt.exprs]

private theorem push {P : RawStmt → Prop} {ss : Array RawStmt} {r : RawStmt} (hs : ∀ r ∈ ss, P r)
    (h : P r) : ∀ r' ∈ ss.push r, P r' :=
  fun _ hr => (Array.mem_push.mp hr).elim (hs _) (· ▸ h)

private theorem bound_writes (flat : Flat w) (t base sfx : String) {x : RawExpr}
    (hx : exprPotential w x ≤ m) {ss : Array RawStmt} (hs : ∀ r ∈ ss, Writes w m r) :
    exprPotential w (bindBound t base sfx x ss).1 ≤ m ∧
      ∀ r ∈ (bindBound t base sfx x ss).2, Writes w m r := by
  unfold bindBound
  split
  · exact ⟨hx, hs⟩
  · exact ⟨by simp only [exprPotential, flat.atom, Nat.zero_le], push hs (.bound _ _ hx)⟩

/-- No view is open, and every statement was in `old` or is charged at most `m`. -/
private def Opened (w : ExprWeights) (m : Nat) (old : Array RawStmt) (s : SliceSt) : Prop :=
  s.1 = [] ∧ ∀ r ∈ s.2.2.2, r ∈ old ∨ Writes w m r

/-- The bounds of an opened view are charged at most `m`. -/
private def Bounded (w : ExprWeights) (m : Nat) (o : Option SliceView) : Prop :=
  ∀ v, o = some v → exprPotential w v.off ≤ m ∧ exprPotential w v.fin ≤ m

/-- `SliceOpenBoundsV2.open_writes` bounds the opening at the depth `nest 1`; here the depth and
the statements that were there before are arbitrary. -/
private theorem open_runs (law : PackAs pack) (flat : Flat w)
    (c : SliceOpenBoundsV2.NodeCharges w.call) {old : Array RawStmt} : ∀ n t b i j,
    Fit w.call (.call "#sliceRaw" [b, i, j]) → exprPotential w (.call "#sliceRaw" [b, i, j]) ≤ m →
    Runs (Opened w m old) (openF pack n t b i j) (Bounded w m)
  | 0, t, b, i, j, _, _ => by rw [openF]; exact .pure nofun
  | n + 1, t, b, i, j, fit, le => by
    have low : (Fit w.call b ∧ exprPotential w b ≤ m) ∧ (Fit w.call i ∧ exprPotential w i ≤ m) ∧
        Fit w.call j ∧ exprPotential w j ≤ m := by parts at *; grind
    have mapped {e} (he : Fit w.call e ∧ exprPotential w e ≤ m) :
        Runs (Opened w m old) (e.mapM (nodeF pack n)) (exprPotential w · ≤ m) :=
      fun f s h => (Runs.mapM flat.atom (node_runs law (.of_flat flat c) (fun _ h => h.1) n) _ e
        f s h).imp_right fun h => Nat.le_trans (h he.1).1 he.2
    have both {x y} (hx : exprPotential w x ≤ m) (hy : exprPotential w y ≤ m) :
        exprPotential w (sliceAdd x y) ≤ m ∧ exprPotential w (sliceSub x y) ≤ m ∧
          exprPotential w (.binop .le x y) ≤ m := by
      rw [sliceAdd_potential_max w flat.atom flat.add, sliceSub_potential_max w flat.atom flat.sub]
      simp only [exprPotential, flat.le]; omega
    rw [openF]; unfold openWith
    extract_lets t toEnd body
    have hbody (outer : SliceView) (off : exprPotential w outer.off ≤ m)
        (fin : exprPotential w outer.fin ≤ m) :
        Runs (Opened w m old) (body outer) (Bounded w m) := by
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
        (Array.mem_append.mp hr).elim (h.2 r) (.inr <| hf.2 r ·)⟩) fun _ _ => .pure fun v hv => by
          cases hv; exact ⟨ho.1, hf.1⟩
    clear_value body
    have fresh (name : String) : exprPotential w (.num 0) ≤ m ∧
        exprPotential w (.field (.name name) "length") ≤ m := by
      simp only [exprPotential, flat.atom, flat.unary]; omega
    have capture (name : String) := Runs.bind (.modify (I := Opened w m old)
      (f := fun (vs, origins, k, pre) =>
        (vs, origins, k, pre.push (.declMemory (.named "#sliceBase") name (some b))))
      fun s h => ⟨h.1, push h.2 (.inr (.base _ _ low.1.2))⟩) fun _ _ =>
        hbody { base := name, off := .num 0, fin := .field (.name name) "length" }
          (fresh name).1 (fresh name).2
    split
    case h_1 => exact .bind .get fun s hs => by simp only [hs.1, lookupBy]; exact capture _
    case h_2 =>
      have := low.1.2; simp only [exprPotential, exprPotentials] at this
      exact hbody _ (by dsimp only; omega) (by dsimp only; omega)
    case h_5 => exact capture _
    all_goals
      refine .bind (open_runs law flat c n _ _ _ _ ?_ ?_) fun o ho => ?_
      · have := low.1.1; parts at *; grind
      · have := low.1.2; have := c.copy; simp only [exprPotential, exprPotentials] at *; omega
      · cases o <;> first | exact .pure nofun | exact hbody _ (ho _ rfl).1 (ho _ rfl).2

/-- **What `openWith` records** over the landed total family, at every depth and from every state
with no view, given `PackLaw`, `Flat` weights that meet the charges, and a `Fit` call: each statement was there before, or is written by the opening and
charged at most the call that is opened (`writes_leaf`). -/
theorem open_recorded (law : PackLaw) (flat : Flat w) (c : SliceOpenBoundsV2.NodeCharges w.call)
    (n : Nat) (t : String) {b i j : RawExpr} (fit : Fit w.call (.call "#sliceRaw" [b, i, j]))
    (f : Bool × Bool) (s : SliceSt) (h : s.1 = []) :
    ∀ r ∈ (openWith (sliceOpenF n) (sliceNodeF n) t b i j f s).2.2.2.2, r ∈ s.2.2.2 ∨
      Writes w (exprPotential w (.call "#sliceRaw" [b, i, j])) r := by
  have run := open_runs law flat c (n + 1) t b i j fit (Nat.le_refl _) f s ⟨h, fun _ => .inl⟩
  rw [openF, (family_slicePack n).1, (family_slicePack n).2.2] at run
  exact run.1.2

/-- `SliceOpenBoundsV2.RawPreludeV2` for `landedOpen n`: a statement that it writes. -/
inductive RawPrelude (n : Nat) : RawExpr → RawStmt → Prop
  | opened {t : String} {b i j : RawExpr} {v : SliceView} {pre : List RawStmt} {s : RawStmt}
      (h : landedOpen n t (.call "#sliceRaw" [b, i, j]) = .ok (v, pre)) (hs : s ∈ pre) :
      RawPrelude n (.call "#sliceRaw" [b, i, j]) s

/-- `open_recorded` at the statements that `landedOpen` returns. -/
theorem prelude_writes (law : PackLaw) (flat : Flat w)
    (c : SliceOpenBoundsV2.NodeCharges w.call) {view : RawExpr} {s : RawStmt}
    (fit : Fit w.call view) (h : RawPrelude n view s) : Writes w (exprPotential w view) s := by
  obtain @⟨t, b, i, j, _, _, _, h, hs⟩ := h
  have all := open_recorded law flat c n t fit (false, false) ([], [], 0, #[]) rfl
  simp only [landedOpen, inlineBody, StateT.run', StateT.run, Functor.map, StateT.map] at h
  generalize openWith _ _ t b i j (false, false) _ = out at h all
  obtain ⟨⟨_ | v, f⟩, vs, os, k, ss⟩ := out <;> cases h
  exact (all _ (Array.mem_toList_iff.mp hs)).resolve_left (by simp)

/-- **The loop payment** where `#slice` costs what its copy does, three, and other calls nothing:
each statement pays at most the view, given `PackLaw`, where every `#slice` has three arguments. -/
theorem landed_payment (law : PackLaw) {view : RawExpr} {s : RawStmt} (formed : Formed view)
    (h : RawPrelude n view s) : stmtCost (sliced LoopPayment.hoistWeights.call) s ≤
      cost (sliced LoopPayment.hoistWeights.call) view := by
  have ⟨blocks, loops, _, low⟩ := writes_leaf (prelude_writes law
    (SliceOpenBoundsV2.flat_cost _) SliceOpenBoundsV2.sliced_nodes (.inr formed) h)
  rw [stmtCost, loops]
  exact LoopCodings.peak_le.mpr ⟨low, by simp [blocks]⟩

/-- **`Formed` cannot be dropped there**, given `PackLaw`, at any depth from 2 on. -/
theorem landed_malformed (law : PackLaw) (hn : 2 ≤ n) : ∃ view s, RawPrelude n view s ∧
    cost (sliced LoopPayment.hoistWeights.call) view <
      stmtCost (sliced LoopPayment.hoistWeights.call) s := by
  obtain ⟨three, s, h, rise⟩ := SliceOpenBoundsV2.malformed_rises
  refine ⟨_, s, ?_, by rw [three]; unfold RawExpr.mapMSlack at rise; omega⟩
  obtain @⟨t, _, _, _, v, _, _, h, hs⟩ := h
  refine .opened (t := t) (v := v) ?_ hs
  rw [landedOpen_eq law, inlineSliceOpenV2_depth]
  · exact h
  · simpa [malformed, nest, nestList] using hn

/-- The landed loop charges do not meet `NodeCharges`: a copy costs three and its slice nothing. -/
theorem hoist_charges : ¬ NodeCharges LoopPayment.hoistWeights := fun h => absurd h.copy (by decide)

/-- **The settled count of codings** of each statement is at most that of the view, given
`PackLaw`, in every scope and at every expression. -/
theorem landed_settled (law : PackLaw) (sc : ElabScope) {view : RawExpr} {s : RawStmt}
    (h : RawPrelude n view s) : EncoderCodings.stmtCount (settled (codingCost sc)) s ≤
      count (settled (codingCost sc)) view := by
  have ⟨nodes, plain⟩ := SliceOpenBoundsV2.settled_nodes sc
  have ⟨blocks, _, own, low⟩ := writes_leaf (prelude_writes law
    (SliceOpenBoundsV2.flat_count _) nodes (.inl plain) h)
  exact EncoderCodings.stmtCount_le.mpr ⟨own ▸ low, by simp [blocks]⟩

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceOpenBounds.map_node_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms map_node_le
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceOpenBounds.map_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms map_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceOpenBounds.open_recorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms open_recorded
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceOpenBounds.landed_payment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms landed_payment
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceOpenBounds.landed_malformed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms landed_malformed
/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceOpenBounds.landed_settled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms landed_settled

end Solidity.ElabKnotLaws.RankClosed.SliceOpenBounds
