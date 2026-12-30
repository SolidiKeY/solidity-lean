import Solidity.Correctness.Elab.KnotStable.RankClosed.BuiltinSlicesClosed
import Solidity.Correctness.Elab.KnotStable.RankClosed.DecodeDeclaredSlice
import Solidity.Correctness.Elab.KnotStable.RankClosed.OutputsPaymentCharges
import Solidity.Correctness.Elab.KnotStable.RankClosed.SliceGeneratedReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.SliceRawBoundsReserved
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementSliceTuplesGeneralOrder
import Solidity.Correctness.Elab.KnotStable.RankClosed.TailLexLift

/-!
# The prelude of a raw slice, without a guard on the view

`SliceRawBoundsReserved.guarded_bounds` compares the statements that open a `#sliceRaw` with the call
around it, for the total opener, where the view is `Formed` and the call is charged or the view is
`settled`. All results here about the production opener assume `SliceRawOpenTransfer.RawOpenAgrees`,
which is not proved.

**Both other cases are requested.** Every knot, in every contract, scope and state, reaches the first
prelude statement of a call that opens `crossed`, which is not settled, or `malformedStart`, which is
not `Formed` (`crossed_first`, `malformed_first`, `first_reached`). These are calls of the knot at raw
expressions; that a checked source makes them is not claimed. At `crossed` this statement is not below
`#sliceLength(crossed)`, at both landed leading charges (`crossed_fails`, `landed_current`), so the
field `OpenRoutes.slices` fails at `BuiltinSlicesClosed.rank` (`slices_fail`). For `malformedStart` only
the request is proved here; `malformed_fails` has the rise, for the total opener.

**The repair is a new component** `depth d h`: a `DispatchReserve.value` that counts opened slices along
a path, at charges `d` that meet `Opens`, as `nesting` does. A prelude statement is charged at most the
parts of the view (`parts_writes`), so it is below every call with the view as first argument
(`depth_hoist`) and every statement with such a call among its own `exprs` (`depth_statement`):

* `ahead (depth d h) p` puts it before any rank `p`. Every opening prelude drops (`prelude_below`,
  `prelude_statement`), whatever `p` is. A drop of `p` carries over exactly where the count does not
  rise (`ahead_iff`). `ahead_bounds` has the bounds that `ScopedEntryRoute.sliceEntry_below` takes, from
  those of `p` at the other edges, if `d` meets `SliceCodings.Charges` and outputs do not raise it.
* Added to the leading component, it gives `SliceNested.RawBounds` for every payment and last component
  (`rawBounds_added`), and a drop of the three in one scope carries over where the count does not rise
  (`Drops.added`). This needs leading charges that meet `NodeCharges` and `Plain`, as `leadV2` with a
  reserve outside `nodeNames` does (`leadV2_nodes`, `rawBounds_leadV2`). A reserve on `#sliceAt` breaks
  `NodeCharges`; then only the first way is proved.

`nesting_routes` has four facts on `nesting` for other routes. That the count does not rise there is not
proved, for instance at a dispatch to a function named `#slice`. `Solidity.Goals.elabKernelTotal` stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntryRawPrelude
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.HoistBuiltinDecreases
  ElabAgree.HoistConditional ElabSliceOpen SliceOpenDepth OutputCodings RankCompose
open DispatchReserve (Part Scheme scheme value charge held roots)
open SliceOpenBoundsV2
open SliceRawBoundsReserved (Drops nodeNames charge_nodes crossed crossedStmt value_prelude)
open SliceRawOpenTransfer (RawOpenAgrees)
open StatementLexLift (rel_iff)

/-- The view that is opened. -/
local notation "raw" => fun b i j => RawExpr.call "#sliceRaw" [b, i, j]

variable {C : Contract} {w : ExprWeights} {m : Nat} {sc : ElabScope} {t f : String}
  {b i j : RawExpr} {v : SliceView} {pre : List RawStmt} {s : RawStmt} {rest : List RawExpr}

/-! ## A prelude statement is charged at most the parts of the view -/

/-- **The charges that count an opened slice**: opening does not raise them at any view, also where a
`#slice` is malformed, and a `#sliceRaw` is charged. -/
structure Opens (d : String → Nat) : Prop where
  nodes : NodeCharges d
  plain : Plain d
  positive : 0 < d "#sliceRaw"

private def Opened (w : ExprWeights) (m : Nat) (s : SliceSt) : Prop :=
  s.1 = [] ∧ ∀ r ∈ s.2.2.2, Writes w m r

private abbrev Bounded (w : ExprWeights) (m : Nat) (o : Option SliceView) : Prop :=
  ∀ v, o = some v → exprPotential w v.off ≤ m ∧ exprPotential w v.fin ≤ m

/-- **Opening, at every depth**: all it writes is charged at most the costliest part of the view. The
bound of `SliceOpenBoundsV2.open_writes` also has the charge of the `#sliceRaw` in it. -/
private theorem parts_runs (flat : Flat w) (c : NodeCharges w.call) (plain : Plain w.call) :
    ∀ n t b i j, exprPotentials w [b, i, j] ≤ m →
      Runs (Opened w m) (openF slicePackV2 n t b i j) (Bounded w m)
  | 0, t, b, i, j, _ => by rw [openF]; exact .pure nofun
  | n + 1, t, b, i, j, le => by
    simp only [exprPotentials, Nat.max_le] at le
    have mapped {e} (he : exprPotential w e ≤ m) :
        Runs (Opened w m) (e.mapM (nodeF slicePackV2 n)) (exprPotential w · ≤ m) :=
      fun f s h => (Runs.mapM flat.atom (node_runs flat c (fun _ h => h.1) n) _ e f s h).imp_right
        fun h => Nat.le_trans (h (.inl plain)).1 he
    have both {x y} (hx : exprPotential w x ≤ m) (hy : exprPotential w y ≤ m) :
        exprPotential w (sliceAdd x y) ≤ m ∧ exprPotential w (sliceSub x y) ≤ m ∧
          exprPotential w (.binop .le x y) ≤ m := by
      rw [sliceAdd_potential_max w flat.atom flat.add, sliceSub_potential_max w flat.atom flat.sub]
      simp only [exprPotential, flat.le]; omega
    have bound (t base sfx : String) {x} (hx : exprPotential w x ≤ m) {ss : Array RawStmt}
        (hs : ∀ r ∈ ss, Writes w m r) : exprPotential w (bindBound t base sfx x ss).1 ≤ m ∧
          ∀ r ∈ (bindBound t base sfx x ss).2, Writes w m r := by
      unfold bindBound
      split
      · exact ⟨hx, hs⟩
      · exact ⟨by simp only [exprPotential, flat.atom, Nat.zero_le], Array.forall_mem_push.mpr ⟨.bound _ _ hx, hs⟩⟩
    rw [openF]; unfold openWith
    extract_lets t toEnd body
    have hbody (outer : SliceView) (off : exprPotential w outer.off ≤ m)
        (fin : exprPotential w outer.fin ≤ m) : Runs (Opened w m) (body outer) (Bounded w m) := by
      have len := (both fin off).2.1
      dsimp -zeta -zetaHave only [body]
      refine .bind (mapped le.2.1) fun i' hi => .bind (P := (exprPotential w · ≤ m)) ?_
        fun j' hj => ?_
      · split
        · exact .pure len
        · exact mapped le.2.2.1
      have hs := bound t outer.base "s" hi (ss := #[]) (by simp)
      have he := bound t outer.base "e" hj hs.2
      extract_lets bind ss₂ ss₃
      have h₂ : ∀ r ∈ ss₂, Writes w m r := by
        unfold ss₂
        repeat' split
        all_goals first
          | exact he.2
          | exact Array.forall_mem_push.mpr ⟨.check (both hs.1 he.1).2.2, he.2⟩
          | exact Array.forall_mem_push.mpr
              ⟨.check (by simp only [exprPotential, flat.atom, Nat.zero_le]), he.2⟩
      have h₃ : ∀ r ∈ ss₃, Writes w m r := by
        unfold ss₃
        split <;> first
          | exact h₂
          | exact Array.forall_mem_push.mpr ⟨.check (both he.1 len).2.2, h₂⟩
      have ho := bound t outer.base "o" (both off hs.1).1 h₃
      have hf := bound t outer.base "f" (both off he.1).1 ho.2
      exact .bind (.modify fun s h => ⟨h.1, fun r hr =>
        (Array.mem_append.mp hr).elim (h.2 r) (hf.2 r)⟩) fun _ _ => .pure fun v hv => by
          cases hv; exact ⟨ho.1, hf.1⟩
    clear_value body
    have capture (name : String) := Runs.bind (.modify (I := Opened w m)
      (f := fun (vs, origins, k, pre) =>
        (vs, origins, k, pre.push (.declMemory (.named "#sliceBase") name (some b))))
      fun s h => ⟨h.1, Array.forall_mem_push.mpr ⟨.base _ _ le.1, h.2⟩⟩) fun _ _ =>
        hbody { base := name, off := .num 0, fin := .field (.name name) "length" }
          (by simp only [exprPotential, flat.atom]; omega)
          (by simp only [exprPotential, flat.atom, flat.unary]; omega)
    split
    case h_1 => exact .bind .get fun s hs => by simp only [hs.1, lookupBy]; exact capture _
    case h_2 =>
      have := le.1; simp only [exprPotential, exprPotentials] at this
      exact hbody _ (by dsimp only; omega) (by dsimp only; omega)
    case h_5 => exact capture _
    all_goals
      refine .bind (parts_runs flat c plain n _ _ _ _ ?_) fun o ho => ?_
      · have := le.1; simp only [exprPotential] at this; omega
      · cases o <;> first | exact .pure nofun | exact hbody _ (ho _ rfl).1 (ho _ rfl).2

/-- **What `inlineSliceOpenV2` writes** at `Plain` charges costs at most a part of the view. -/
theorem parts_writes (flat : Flat w) (c : NodeCharges w.call) (plain : Plain w.call)
    (h : inlineSliceOpenV2 t (raw b i j) = .ok (v, pre)) :
    ∀ s ∈ pre, Writes w (exprPotentials w [b, i, j]) s := by
  have run := parts_runs flat c plain (nest 1 (raw b i j) + 1) t b i j
    (Nat.le_refl _) (false, false) ([], [], 0, #[]) ⟨rfl, by simp⟩
  rw [openF] at run
  simp only [inlineSliceOpenV2, inlineOpenF, inlineBody, StateT.run', StateT.run, Functor.map,
    StateT.map] at h
  generalize openWith _ _ t b i j (false, false) _ = out at h run
  obtain ⟨⟨_ | v, f⟩, vs, os, k, ss⟩ := out <;> cases h
  exact fun s hs => run.1.2 s (Array.mem_toList_iff.mp hs)

/-! ## The count of nested slices -/

/-- One for each `#slice` and each `#sliceRaw`. -/
def nesting (f : String) : Nat := if f = "#slice" ∨ f = "#sliceRaw" then 1 else 0

theorem nesting_opens : Opens nesting :=
  ⟨by constructor <;> decide, by constructor <;> decide, by decide⟩

/-- A reserve at names outside `nodeNames` keeps the conditions. -/
theorem Opens.charge {d : String → Nat} (h : Opens d) {K : String → Prop} {r : Nat}
    (out : ∀ f ∈ nodeNames, ¬ K f) : Opens (charge K r d) where
  nodes := charge_nodes out h.nodes
  plain := by
    have := h.plain
    unfold Plain DispatchReserve.charge at *
    rwa [if_neg (out _ (by decide)), if_neg (out _ (by decide))]
  positive := Nat.lt_of_lt_of_le h.positive (DispatchReserve.charge_le d _).1

/-- **The new component**: a `DispatchReserve.value`, at any charges `d` and heads `h`. -/
abbrev depth (d h : ElabScope → String → Nat) : Call → ElabScope → Nat :=
  value fun sc => scheme (d sc) (h sc) .leading

variable {d h : ElabScope → String → Nat}

/-- **A strict drop at every opening call of the production opener**, for any name and other arguments. -/
theorem depth_hoist (o : Opens (d sc)) (agrees : RawOpenAgrees)
    (run : inlineSliceOpen t (raw b i j) = .ok (v, pre)) (hs : s ∈ pre) :
    depth d h (.stmt s) sc < depth d h (.hoist (.call f (raw b i j :: rest))) sc := by
  have run := agrees _ _ _ _ _ _ run
  have low : LoopCodings.peak (count (d sc)) s ≤ exprPotentials (callWeights (d sc)) [b, i, j] := by
    cases parts_writes (flat_count (d sc)) o.nodes o.plain run s hs <;> rename_i h <;>
      simpa [LoopCodings.peak, LoopCodings.most, RawStmt.exprs] using h
  have := o.positive
  have : depth d h (.hoist (.call f (raw b i j :: rest))) sc = d sc f + max (d sc "#sliceRaw" +
    exprPotentials (callWeights (d sc)) [b, i, j]) (exprPotentials (callWeights (d sc)) rest) := rfl
  rw [this, depth, (value_prelude run hs).2]
  exact Nat.lt_of_le_of_lt low (by omega)

/-- The same below a statement that holds the call, such as `(T x, …) = #sliceDecode(view, …)`. -/
theorem depth_statement (o : Opens (d sc)) (agrees : RawOpenAgrees) {parent : RawStmt}
    (hp : .call f (raw b i j :: rest) ∈ parent.exprs)
    (run : inlineSliceOpen t (raw b i j) = .ok (v, pre)) (hs : s ∈ pre) :
    depth d h (.stmt s) sc < depth d h (.stmt parent) sc :=
  Nat.lt_of_lt_of_le (depth_hoist (f := f) (rest := rest) o agrees run hs)
    (DispatchReserve.statement_call (S := fun sc => scheme (d sc) (h sc) .leading) hp)

/-! ## Before any rank -/

section Ahead
variable {α : Type} [WellFoundedRelation α] {p : Call → ElabScope → α} {D : Call → ElabScope → Nat}
  {R : RawExpr → RawExpr → Prop}

/-- **The repaired rank**: the component `D` before the rank `p`. -/
abbrev ahead (D : Call → ElabScope → Nat) (p : Call → ElabScope → α) := TailLexLift.pair D p

/-- **The exact transfer**: a drop of `p` carries over just where `D` does not rise. -/
theorem ahead_iff {i j : Call} {sc sc' : ElabScope}
    (low : WellFoundedRelation.rel (p i sc) (p j sc')) :
    WellFoundedRelation.rel (ahead D p i sc) (ahead D p j sc') ↔ D i sc ≤ D j sc' := by
  refine Prod.lex_def.trans ⟨?_, fun h => ?_⟩
  · rintro (h | ⟨h, -⟩)
    · exact Nat.le_of_lt h
    · exact Nat.le_of_eq h
  · exact (Nat.lt_or_eq_of_le h).imp_right (⟨·, low⟩)

variable [FreshNames]

private theorem reached_raw {view : RawExpr} {st : ECtx × Nat} {memo : CallMemo} {k : DecodeKnot C}
    {opened st1 memo1 st2 memo2} (run : sliceDecodeOpen view sc st memo = .ok ((opened, st1), memo1))
    (reached : DecodeStmtReached C k sc opened.2 st1 memo1 s st2 memo2) :
    ∃ t b i j, view = raw b i j ∧ inlineSliceOpen t (raw b i j) = .ok opened ∧ s ∈ opened.2 := by
  have ⟨_, ho⟩ := open_shape view _ _ _ _ _ _ run
  have mem := decodeStmt_mem reached
  rcases ElabCallHeight.inlineSliceOpen_cases _ _ _ _ ho with ⟨_, eq⟩ | ⟨b, i, j, rfl⟩
  · rw [eq] at mem; cases mem
  · exact ⟨_, _, _, _, rfl, ho, mem⟩

/-- **The prelude of every opening call drops**, whatever `p`, the knot and the state are. -/
theorem prelude_below (o : ∀ sc, Opens (d sc)) (agrees : RawOpenAgrees) (k : DecodeKnot C)
    (f : String) (view : RawExpr) (rest : List RawExpr) (sc : ElabScope) (st) (memo : CallMemo) : let μ := weightedRank C (ahead (depth d h) p)
    SlicePreludeBelow μ (μ (.hoist (.call f (view :: rest))) sc) k view sc st memo :=
  fun _ _ _ run _ _ _ reached => by
    obtain ⟨_, _, _, _, rfl, ho, mem⟩ := reached_raw run reached
    exact lowerV2_stmt (.left _ _ (depth_hoist (o sc) agrees ho mem))

/-- The same below a statement that holds the call, as the tuple forms of `#sliceDecode` do. -/
theorem prelude_statement [DecidableRel (WellFoundedRelation.rel (α := α))]
    (o : ∀ sc, Opens (d sc)) (agrees : RawOpenAgrees) {parent : RawStmt} {view : RawExpr}
    (hp : .call f (view :: rest) ∈ parent.exprs) (sc : ElabScope) (st) (memo : CallMemo) :
    StatementSliceTuplesGeneralOrder.PreludeDecrease C (ahead (depth d h) p) parent view sc st memo :=
  fun _ _ _ run _ _ _ reached => by
    obtain ⟨_, _, _, _, rfl, ho, mem⟩ := reached_raw run reached
    exact .right _ (.left _ _ (depth_statement (o sc) agrees hp ho mem))

/-- `s` is in the prelude of the raw slice that `e` opens. -/
def FromRaw (e : RawExpr) (s : RawStmt) : Prop :=
  ∃ f t b i j v pre rest, e = .call f (raw b i j :: rest) ∧
    inlineSliceOpen t (raw b i j) = .ok (v, pre) ∧ s ∈ pre

omit [FreshNames] in
/-- **The bounds of the slice route at the repaired rank**, from those of `p` at the other edges: `p`
owes nothing at a prelude statement. -/
theorem ahead_bounds (o : ∀ sc, Opens (d sc)) (charges : ∀ sc, SliceCodings.Charges (d sc))
    (agrees : RawOpenAgrees) (sub : ∀ sc e a, R e a → count (d sc) a ≤ count (d sc) e)
    (request : ∀ sc e a, SliceRequest R e a →
      WellFoundedRelation.rel (p (.hoist a) sc) (p (.hoist e) sc))
    (statement : ∀ sc e s, SliceGenerated R e s → ¬ FromRaw e s →
      WellFoundedRelation.rel (p (.stmt s) sc) (p (.hoist e) sc)) :
    BuiltinBoundsV2 (SliceRequest R) (SliceGenerated R) (ahead (depth d h) p) where
  request sc e a h := (ahead_iff (request sc e a h)).mpr
    (SliceCodings.request_count (charges sc) (sub sc) h)
  statement sc e s gen := by
    by_cases old : FromRaw e s
    · obtain ⟨f, t, b, i, j, v, pre, rest, rfl, run, hs⟩ := old
      exact .left _ _ (depth_hoist (o sc) agrees run hs)
    · refine (ahead_iff (statement sc e s gen old)).mpr ?_
      have low := (SliceCodings.statement_count_or_raw (sub sc) gen).resolve_right old
      have none : s.flatMapDeep roots = [] := by
        cases gen with
        | held => exact SliceGeneratedReserve.held_roots ..
        | copy _ _ _ _ _ hc hs => exact SliceGeneratedReserve.copy_roots hc hs
        | prelude rest hf run hs =>
          rcases ElabCallHeight.inlineSliceOpen_cases _ _ _ _ run with ⟨_, rfl⟩ | ⟨b, i, j, rfl⟩
          · cases hs
          · exact (old ⟨_, _, _, _, _, _, _, _, rfl, run, hs⟩).elim
      rw [depth, SliceGeneratedReserve.leading_eq none]
      exact Nat.le_trans (LeadingCount.peak_le_stmtCount _ s) low

end Ahead

/-! ## Added to the leading component -/

/-- **Every drop of three components carries over** where `D` does not rise. -/
theorem Drops.added {a q t' D : Call → ElabScope → Nat} {i e : Call} (stays : D i sc ≤ D e sc) (low : Drops a q t' sc i e) :
    Drops (fun i sc => a i sc + D i sc) q t' sc i e := by dsimp only [Drops] at *; omega

/-- **`SliceNested.RawBounds` with the count added**, for every payment and every last component. -/
theorem rawBounds_added {c k : ElabScope → String → Nat} (o : ∀ sc, Opens (d sc))
    (agrees : RawOpenAgrees) (nodes : ∀ sc, NodeCharges (c sc) ∧ Plain (c sc))
    (q t' : Call → ElabScope → Nat) :
    SliceNested.RawBounds (fun i sc => value (fun sc => scheme (c sc) (k sc) .leading) i sc +
      depth d h i sc) q t' :=
  fun sc f rest t b i j v pre s _ run hs _ => .inl <| by
    have low := SliceRawBoundsReserved.earlier (f := f) (rest := rest)
      (S := fun sc => scheme (c sc) (k sc) .leading) (agrees _ _ _ _ _ _ run) hs rfl (nodes sc).1
      (.inl (nodes sc).2)
    exact Nat.add_lt_add_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) low)
      (depth_hoist (o sc) agrees run hs)

/-- The second leading charge meets the conditions of the opener, with a reserve outside `nodeNames`. -/
theorem leadV2_nodes (sc : ElabScope) {K : String → Prop} {r : Nat} (out : ∀ f ∈ nodeNames, ¬ K f) :
    NodeCharges (charge K r (DecodeDeclaredSlice.leadV2 sc)) ∧
      Plain (charge K r (DecodeDeclaredSlice.leadV2 sc)) := by
  have free (f) (h : f ∈ [sliceRefusedName, "#sliceCopy", "#sliceRaw", "#sliceAt", "#sliceLength"]) :
      DecodeDeclaredSlice.leadV2 sc f = 0 := by
    rw [DecodeDeclaredSlice.leadV2_other (by revert f; decide),
      LeadingCount.lead_other (by revert f; decide)]
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at free
  obtain ⟨refused, copy, view, element, length⟩ := free
  exact ⟨charge_nodes out ⟨refused, by omega, element, by omega, Nat.le_refl _⟩,
    (if_neg (out _ (by decide))).trans copy, (if_neg (out _ (by decide))).trans length⟩

/-- **At the leading scheme `leadingV2`**, with the same reserve on both counts. -/
theorem rawBounds_leadV2 (agrees : RawOpenAgrees) (q t' : Call → ElabScope → Nat) :
    SliceNested.RawBounds (fun i sc => value DecodeDeclaredSlice.leadingV2 i sc +
      value (held 1 (fun _ => nesting) .leading) i sc) q t' :=
  have out : ∀ f ∈ nodeNames, ¬ f = callValueName := by decide
  rawBounds_added (fun _ => nesting_opens.charge out) agrees (fun sc => leadV2_nodes sc out) q t'

/-! ## The other routes -/

/-- The count meets the charges of the slice requests, is free at the names that the passes and
hoisting write, and is at most one, as `held_pays` and `raised_pays` ask of a reserve of one. -/
theorem nesting_routes : SliceCodings.Charges nesting ∧ (∀ f, TryPushCodings.Written f → nesting f = 0) ∧
    (∀ f, Silent f → nesting f = 0) ∧ ∀ f, nesting f ≤ 1 := by
  have low (f) : nesting f ≤ 1 := by unfold nesting; split <;> omega
  have free {f} (h : f ≠ "#slice" ∧ f ≠ "#sliceRaw") : nesting f = 0 := if_neg (by simp [h])
  have silent {f} (h : Silent f) : f ≠ "#slice" ∧ f ≠ "#sliceRaw" := by
    constructor <;> rintro rfl <;>
      exact OutputsPaymentCharges.marker_not_silent (by decide) (by decide) h
  refine ⟨by constructor <;> decide, fun f h => free ?_, fun f h => free (silent h), low⟩
  cases h with
  | primitive h =>
    rcases h with h | h | h | h
    · exact silent (.inr (.inr h))
    · exact silent (.inl h)
    all_goals subst h; decide
  | fixed h => revert f; decide
  | type p n => unfold tyName; split <;> cases p <;> simp [String.ext_iff, PrimTy.toStr, toString]
  | _ => simp [String.ext_iff, abiBytesMark, toString]

/-! ## Requests outside the guard -/

/-- What opening `crossed` at the name `t` declares first; `crossedStmt` is the case of `"t"`. -/
def crossedAt (t : String) : RawStmt :=
  let r : RawExpr := .call "#sliceRaw" [.name "b", .num 0, .num 0]
  .decl (.named "uint") ("#slice$" ++ t ++ "$view$" ++ "s") (some
    (.binop .add (.call "#sliceCopy" [r]) (.call "#sliceAt" [r, .call "#sliceAt" [r, .num 0]])))

/-- What opening `malformedStart` at the name `t` declares first. -/
def copiesAt (t : String) : RawStmt :=
  .decl (.named "uint") ("#slice$" ++ t ++ "$view$" ++ "s")
    (some (copies (RawExpr.mapMSlack + malformed.fuel)))

/-- **Production declares a bound first** that the node of the total opener turns into anything but an
atom. It opens every view of this shape, although the kernel cannot run its callbacks. -/
private theorem start_first (agrees : RawOpenAgrees) (t : String) {i i' : RawExpr} {o : Bool × Bool}
    (map : i.mapM (nodeF slicePackV2 (nest 1 (SlicePayment.startAt i))) (false, false)
      ([], [], 0, #[]) = ((i', o), ([], [], 0, #[])))
    (long : ∀ t base sfx ss, bindBound t base sfx i' ss = (.name (t ++ "$view$" ++ sfx),
      ss.push (.decl (.named "uint") (t ++ "$view$" ++ sfx) (some i')))) :
    ∃ v pre, inlineSliceOpen t (SlicePayment.startAt i) =
      .ok (v, .decl (.named "uint") ("#slice$" ++ t ++ "$view$" ++ "s") (some i') :: pre) := by
  obtain ⟨⟨v, pre⟩, run⟩ : ∃ out, inlineSliceOpen t (SlicePayment.startAt i) = .ok out := ⟨_, rfl⟩
  have total : inlineSliceOpenV2 t (SlicePayment.startAt i) = _ := agrees t _ _ _ v pre run
  rw [run, ← total]
  unfold inlineSliceOpenV2 inlineOpenF
  generalize nodeF slicePackV2 (nest 1 (SlicePayment.startAt i)) = node at map
  generalize openF slicePackV2 _ = opn
  have body : inlineBody (openWith opn node) t (SlicePayment.startAt i) = (do
      let (v, (_, _, _, pre)) := ((openWith opn node t (.call "#sliceDesc" [.name "b", .num 0, .num 0])
        i (.call "#sliceEnd" [])).run' (false, false)).run ([], [], 0, #[])
      let some v := v | throw "an inline calldata slice cannot be opened"
      pure (v, pre.toList)) := rfl
  rw [body]; unfold openWith
  simp only [StateT.run', StateT.run, bind, StateT.bind, map, pure, StateT.pure, modifyThe,
    modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, StateT.lift, monadLift,
    MonadLift.monadLift, Functor.map, StateT.map, SliceView.len, sliceSub, if_true, long]
  simp only [Except.pure, bindBound_eq, sliceAdd, if_true]
  split <;> simp

theorem crossed_first (agrees : RawOpenAgrees) (t : String) :
    ∃ v pre, inlineSliceOpen t crossed = .ok (v, crossedAt t :: pre) := by
  unfold crossedAt crossed
  exact start_first agrees t (o := (false, false)) (by rfl) fun _ _ _ _ => rfl

theorem malformed_first (agrees : RawOpenAgrees) (t : String) :
    ∃ v pre, inlineSliceOpen t malformedStart = .ok (v, copiesAt t :: pre) := by
  have deep : nest 1 malformedStart = 2 := by
    simp [malformedStart, SlicePayment.startAt, malformed, nest, nestList]
  obtain ⟨n, hn⟩ : ∃ n, RawExpr.mapMSlack + malformed.fuel = n + 1 :=
    ⟨RawExpr.mapMSlack + malformed.fuel - 1, by unfold RawExpr.mapMSlack; omega⟩
  unfold copiesAt; rw [hn]
  refine start_first agrees t (o := (false, false)) ?_ fun _ _ _ _ => rfl
  rw [deep]; unfold RawExpr.mapM; rw [hn]
  exact malformed_copies 1 (false, false) ([], [], 0, #[]) rfl (n + 1)

variable [FreshNames]

/-- **The first prelude statement is requested**, by every knot in every scope and state. -/
theorem first_reached {view : RawExpr} {first : String → RawStmt}
    (opens : ∀ t, ∃ v pre, inlineSliceOpen t view = .ok (v, first t :: pre)) (k : DecodeKnot C)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ∃ t opened st1, sliceDecodeOpen view sc st memo = .ok ((opened, st1), memo) ∧
      DecodeStmtReached C k sc opened.2 st1 memo (first t) st1 memo := by
  obtain ⟨v, pre, run⟩ := opens (toString (Var.fresh "mv" st.2))
  refine ⟨toString (Var.fresh "mv" st.2), (v, first (toString (Var.fresh "mv" st.2)) :: pre),
    (st.1, st.2 + 1), ?_, .inl ⟨rfl, rfl, rfl⟩⟩
  change (ElabM.lift (inlineSliceOpen (toString (Var.fresh "mv" st.2)) view)) sc
    (st.1, st.2 + 1) memo = _
  rw [run]; rfl

/-- The calls in `#sliceLength(crossed)` and in what opening the view declares first. -/
def viewNames : List String :=
  ["#sliceLength", "#sliceCopy", "#sliceRaw", "#slice", "#sliceAt", "#sliceDesc", "#sliceEnd"]

/-- **The current charges there**: zero, and `sliced hoistWeights.call` for the payment. -/
structure Current (a c : ElabScope → String → Nat) (sc : ElabScope) : Prop where
  first : ∀ f ∈ viewNames, a sc f = 0
  second : ∀ f ∈ viewNames, c sc f = SlicePayment.sliced LoopPayment.hoistWeights.call f

/-- **A request that needs the repair**: at the current charges, any heads and the last component
`refined C`, the prelude of `#sliceLength(crossed)` does not drop, at every knot and state. -/
theorem crossed_fails {a c ha hc : ElabScope → String → Nat} (agrees : RawOpenAgrees)
    (now : Current a c sc) (k : DecodeKnot C) (st : ECtx × Nat) (memo : CallMemo) :
    let A := fun sc => scheme (a sc) (ha sc) .leading
    let B := fun sc => scheme (c sc) (hc sc) .payment
    let μ := weightedRank C (StatementLexLift.pair (StatementLexLift.pair (value A) (value B))
      (FreshCallValue.refined C))
    ¬ SlicePreludeBelow μ (μ (.hoist (.call "#sliceLength" [crossed])) sc) k crossed sc st memo := by
  intro A B μ all
  have ⟨first, second⟩ := now
  simp only [viewNames, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true, SlicePayment.sliced, LoopPayment.hoistWeights] at first second
  obtain ⟨t, opened, st1, run, reached⟩ := first_reached (crossed_first agrees) k sc st memo
  cases all _ _ _ run _ _ _ reached with
  | left _ _ h =>
    exact WellFoundedRelation.wf.induction (C := fun x => ¬ WellFoundedRelation.rel x x) _
      (fun x ih h => ih x h h) h
  | right _ h =>
    rcases rel_iff.mp h with h | ⟨-, h⟩
    · rcases rel_iff.mp h with h | ⟨-, h⟩
      · refine Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq h ?_)
        simp [value, A, scheme, crossed, SlicePayment.startAt, exprPotential, exprPotentials, first,
          callWeights]
      · refine Nat.not_le.mpr h (Nat.le_trans ?_ (Nat.le_trans ((DispatchReserve.weight_le.mp
          (Nat.le_refl ((B sc).weight (crossedAt t)))).1 _ (.head _)) (Nat.le_add_right _ _)))
        simp [value, B, scheme, crossed, SlicePayment.startAt, exprPotential, exprPotentials, second,
          SlicePayment.withCalls, LoopPayment.hoistWeights]
    · exact Nat.lt_asymm h (SliceRawBoundsReserved.crossed_rises C sc (f := "#sliceLength") rfl).2

omit [FreshNames] in
/-- Both landed leading charges are current, with the landed payment and their reserves. -/
theorem landed_current (sc : ElabScope) : let b := (· = callValueName)
    let c := fun _ => charge b 3 (SlicePayment.sliced LoopPayment.hoistWeights.call)
    Current (fun sc => charge b 1 (LeadingCount.lead sc)) c sc ∧
      Current (fun sc => charge b 1 (DecodeDeclaredSlice.leadV2 sc)) c sc := by
  have lead (f) (hf : f ∈ viewNames) : LeadingCount.lead sc f = 0 :=
    LeadingCount.lead_other (by revert f; decide)
  have out (f) (hf : f ∈ viewNames) {r : Nat} {u : String → Nat} :
      charge (· = callValueName) r u f = u f := if_neg (by revert f; decide)
  exact ⟨⟨fun f hf => (out f hf).trans (lead f hf), fun f hf => out f hf⟩,
    fun f hf => (out f hf).trans ((DecodeDeclaredSlice.leadV2_other (by revert f; decide)).trans
      (lead f hf)), fun f hf => out f hf⟩

/-- **So the field `OpenRoutes.slices` fails at the common reserved rank**, at every knot. -/
theorem slices_fail (agrees : RawOpenAgrees) (k : DecodeKnot C) :
    let μ := weightedRank C (BuiltinSlicesClosed.rank C)
    ¬ ∀ f args sc st memo, f ≠ "#array" → Conversion.dedicated f args = true →
      SliceEntryBelow μ (μ (.hoist (.call f args)) sc) k f args sc st memo := fun all =>
  crossed_fails agrees (landed_current { funs := [] }).1 k ([], 0) default
    (all "#sliceLength" [crossed] _ ([], 0) default (by decide) rfl).1

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryRawPrelude.prelude_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms prelude_below
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryRawPrelude.prelude_statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms prelude_statement
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryRawPrelude.ahead_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ahead_bounds
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryRawPrelude.rawBounds_leadV2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rawBounds_leadV2
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryRawPrelude.Drops.added' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Drops.added
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryRawPrelude.nesting_routes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms nesting_routes
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryRawPrelude.malformed_first' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms malformed_first
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryRawPrelude.slices_fail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms slices_fail

end Solidity.ElabKnotLaws.RankClosed.EntryRawPrelude
