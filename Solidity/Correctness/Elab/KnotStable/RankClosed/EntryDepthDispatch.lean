import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryDepthHoist
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryResidual
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryTailDispatch

/-!
# Dispatches to functions with charged names: a repair of the opened-slice count

`EntryRawPrelude.depth` charges `#slice` and `#sliceRaw` and frees the four openers, so that every prelude of a
`#sliceRaw` drops. So it rises at a dispatch through a free name to a function named `#slice`
(`EntryDepthHoist.tail_fails`). This file gives a component that keeps the drop and does not rise there, in every
scope and for all fresh names. **`Solidity.Goals.elabKernelTotal` is not proved here**, nor is the final rank defined.

**A floor alone fails.** Take `EntryTailDispatch.comp` at `due`, less one, with charges that meet `Opens` and are
zero at `#sliceDesc` and `#sliceEnd`. Some such choice covers the candidates of a scope and drops at every prelude
if and only if the scope declares neither `#slice` nor `#sliceRaw` (`floor_iff`; `due_fails` has the two preludes).
That a checked source writes these views is not claimed.

**The repair** `net` is `comp` at another measure, `fare`, less one, the same in every scope. A view with free parts
costs one, which the floor removes, and a call of any name on names at most one. The call that opens the view tells
them apart: below an opener (`opensView`) the view costs two, and each further charged call one more.

| Requests, from a hoist or a call return | `net` | Theorem |
|---|---|---|
| prelude of a raw view, below the opener call | drops | `drops` |
| the same, below a statement with that call in `exprs` | drops | `drops_statement` |
| other requests of slice calls | level | `slice_request`, `slice_statement`, `slices` |
| call tail, with chains of tests and the redirect at a declared `#callValue` | level | `tail` |
| hoist or statement to a call, on to its `.callRet` | level | `enters` |
| dispatch clauses at `.callRet` of any name, no constructor; at `#callValue`, declared or not | level | `outside`; `callValue` |
| scoped member and early requests | level | `member_request`, `early_request`, `builtin_statement` |
| decode requests; inputs and statements of an encoder | level | `decode_request`, `decode_statement`; `encoding` |
| outputs of a measured knot | cost nothing | `outputs` |

"Level" is "does not rise". `slices` and `routes` (members, early, decode, tail) carry bounds of a rank `p` over to
`ahead net p`; the other rows compare `net` or `fare` alone. The drops and `floor_iff` assume `RawOpenAgrees`, not
proved. The rows with outputs ask that these do not raise the measure (`Keeps`), as `outputs` gives. Undeclared
encoders drop at `EntryDepthHoist.paid`; here a later component has to drop. `EntryDepthHoist.outside_callValue` is not restated: `callValue`
has the clauses from which `OutsideClosed.reached` proves it. **Left**: requests whose parent is a statement, but for
two rows, and the other requests of a `.callRet`, as constructors and bodies of declared functions.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntryDepthDispatch
open Semantics ElabV2 ElabV3 ElabCaptureProof ElabAgree ElabAgree.HoistBuiltinDecreases ElabAgree.HoistConditional
  ElabAgree.CallDispatchConditional ElabAgree.HoistCallTailDecreases CallArm
open DispatchReserve (charge roots) open EntryRawPrelude (Opens ahead ahead_iff nesting nesting_opens nesting_routes)
open EntryTailDispatch (comp weigh weigh_le due dues owed) open TailLexLift (TailRequest) open TailCodings (Declared)
open LoopCodings (most peak most_le peaks_le peak_le) open OutputCodings (callWeights count)
open SliceRawOpenTransfer (RawOpenAgrees) open TryPushCodings (Written Conditions le_most)
/-- The view that is opened. -/
local notation "raw" b:max x:max y:max => RawExpr.call "#sliceRaw" [b, x, y]
variable {C : Contract} {R : RawExpr → RawExpr → Prop} {sc : ElabScope} {f t : String} {n m : Nat}
  {args rest : List RawExpr} {i : Call} {e a b x y : RawExpr} {s : RawStmt} {v : SliceView}
  {pre : List RawStmt} {g g' : RawExpr → Nat} {T T' : String → Nat → Nat} {u : String → Nat} {D : String → Prop}
/-! ## Measures that read the costliest argument of a call -/
/-- **`g` follows `T`**: a call of `f` costs `T f n`, where `n` is the most that an argument costs, and
operators and atoms are free. -/
structure Follows (T : String → Nat → Nat) (g : RawExpr → Nat) : Prop where
  plain : ∀ e, TryPushCodings.plain e = true → g e = most g e.parts
  call : ∀ f as, g (.call f as) = T f (most g as)
  named : ∀ f ns as, g (.named f ns as) = T f (most g as)
/-- **Two measures are related by `P`** if their calls are and `P` passes to maxima. -/
theorem related {P : Nat → Nat → Prop} (a : Follows T g) (b : Follows T' g') (zero : P 0 0)
    (join : ∀ {i j k l}, P i j → P k l → P (max i k) (max j l))
    (step : ∀ f {n m}, P n m → P (T f n) (T' f m)) (e : RawExpr) : P (g e) (g' e) := by
  have parts : P (most g e.parts) (most g' e.parts) := by
    have all (c) (hc : c ∈ e.parts) : P (g c) (g' c) := have : c.nodes < e.nodes := RawExpr.measure_nodes.part e c hc
      related a b zero join step c
    revert all; generalize e.parts = es; intro all
    induction es with
    | nil => exact zero
    | cons e es ih => exact join (all _ (.head _)) (ih fun a h => all a (.tail _ h))
  cases e with
  | call | named => simp only [a.call, b.call, a.named, b.named]; exact step _ parts
  | _ => rw [a.plain _ rfl, b.plain _ rfl]; exact parts
termination_by e.nodes
theorem count_follows (u : String → Nat) : Follows (fun f n => u f + n) (count u) := by
  have all (es) : exprPotentials (callWeights u) es = most (count u) es := by
    induction es <;> simp_all [exprPotentials, most]
  exact ⟨fun e h => by cases e <;> simp_all [TryPushCodings.plain, count, exprPotential, RawExpr.parts, most, callWeights],
    fun f as => congrArg (u f + ·) (all as), fun f ns as => (congrArg (0 + u f + ·) (all as)).trans (by simp)⟩
theorem due_follows : Follows (owed D u) (due D u) where
  plain e h := by cases e <;> simp_all [TryPushCodings.plain, due, RawExpr.parts, most, EntryTailDispatch.dues_most]
  call f as := by rw [due, EntryTailDispatch.dues_most]
  named f ns as := by rw [due, EntryTailDispatch.dues_most]
/-- **The drop at a prelude**, read off the count at `u`: `g` is nowhere more than one above it, and is
one above it at the call. -/
theorem prelude_drop (o : Opens u) (agrees : RawOpenAgrees) (near : ∀ e, g e ≤ count u e + 1)
    (top : count u (.call f (raw b x y :: rest)) + 1 ≤ g (.call f (raw b x y :: rest)))
    (run : inlineSliceOpen t (raw b x y) = .ok (v, pre)) (hs : s ∈ pre) :
    weigh g s - 1 < g (.call f (raw b x y :: rest)) - 1 := by
  have low : weigh g s ≤ exprPotentials (callWeights u) [b, x, y] + 1 := by
    cases EntryRawPrelude.parts_writes (SliceOpenBoundsV2.flat_count u) o.nodes o.plain (agrees _ _ _ _ _ _ run)
        s hs <;> rename_i h <;> have := Nat.le_trans (near _) (Nat.succ_le_succ h) <;>
      simpa [weigh, peak, most, RawStmt.exprs, RawStmt.flatMapDeep, roots] using this
  have := o.positive
  have : count u (.call f (raw b x y :: rest)) = u f + max (u "#sliceRaw" +
    exprPotentials (callWeights u) [b, x, y]) (exprPotentials (callWeights u) rest) := rfl
  omega
/-! ## The component -/
/-- **What a call costs** if its costliest argument costs `n`. An opened view costs one, and so does
`#callValue`; around such a call both cost one more than the larger of `n` and two. The four openers cost
nothing by themselves, but at least two around a charged call. Every other name is free. -/
def toll (f : String) (n : Nat) : Nat :=
  if f = "#slice" ∨ f = "#sliceRaw" ∨ f = callValueName then if n = 0 then 1 else max n 2 + 1
  else if opensView f then if n = 0 then 0 else max n 2
  else n
mutual
/-- The cost of an expression along its costliest path. -/
def spent (T : String → Nat → Nat) : RawExpr → Nat
  | .field a _ | .unop _ a | .incDec _ a | .newArr _ a => spent T a
  | .index a b | .assign a b | .opAssign _ a b | .binop _ a b => max (spent T a) (spent T b)
  | .ternary c a b | .modular _ c a b => max (spent T c) (max (spent T a) (spent T b))
  | .call f as | .named f _ as => T f (spents T as)
  | .tuple as => spents T as
  | .num _ | .name _ | .bool _ | .env _ => 0
def spents (T : String → Nat → Nat) : List RawExpr → Nat
  | [] => 0
  | a :: as => max (spent T a) (spents T as)
end
/-- **The measure**, the same in every scope. -/
abbrev fare : RawExpr → Nat := spent toll
/-- **The component**: the measure less a floor of one, in the form of `EntryTailDispatch`. -/
abbrev net : Call → ElabScope → Nat := comp (fun _ => fare) 1
theorem spents_most (as : List RawExpr) : spents T as = most (spent T) as := by
  induction as <;> simp_all [spents, most]
theorem spent_follows (T : String → Nat → Nat) : Follows T (spent T) where
  plain e h := by cases e <;> simp_all [TryPushCodings.plain, spent, RawExpr.parts, most, spents_most]
  call f as := by rw [spent, spents_most]
  named f ns as := by rw [spent, spents_most]
private theorem fare_call (f : String) (as : List RawExpr) : fare (.call f as) = toll f (most fare as) :=
  (spent_follows toll).call f as
private theorem fare_named (f ns) (as : List RawExpr) : fare (.named f ns as) = toll f (most fare as) :=
  (spent_follows toll).named f ns as
theorem toll_grows (f : String) (n : Nat) : n ≤ toll f n := by unfold toll; (repeat' split) <;> omega
theorem toll_mono (f : String) (h : n ≤ m) : toll f n ≤ toll f m := by unfold toll; (repeat' split) <;> omega
/-- The names at which `toll` is not the identity. -/
def charged : List String :=
  ["#slice", "#sliceRaw", callValueName, "#sliceAt", "#sliceLength", "#sliceDecode", "#sliceCopy"]
theorem toll_free (h : f ∉ charged) (n : Nat) : toll f n = n := by
  simp only [charged, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  rw [toll, if_neg (by simp [h]), if_neg (by simp [opensView, h])]
/-- **A call of any name on names costs at most the floor.** -/
theorem toll_zero (f : String) : toll f 0 ≤ 1 := by unfold toll; (repeat' split) <;> omega
/-- `#callValue` costs at least as much as any other name. -/
theorem toll_callValue (f : String) (h : n ≤ m) : toll f n ≤ toll callValueName m := by
  refine Nat.le_trans (toll_mono f h) ?_
  have : toll callValueName m = if m = 0 then 1 else max m 2 + 1 := if_pos (by simp)
  rw [this]; unfold toll; (repeat' split) <;> omega
/-- No charged name is written by the passes. -/
theorem written_free (w : Written f) : f ∉ charged := fun h => by
  simp only [charged, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact RaisedEntry.unwritten rfl (by decide) w
theorem conditions : Conditions fare where
  part e := by
    cases e <;> first
      | exact Nat.le_of_eq ((spent_follows toll).plain _ rfl).symm
      | (first | rw [fare_call] | rw [fare_named]); exact toll_grows _ _
  plain e p := Nat.le_of_eq ((spent_follows toll).plain e p)
  written f as w := by rw [fare_call]; exact Nat.le_of_eq (toll_free (written_free w) _)
  call f as bs le := by rw [fare_call, fare_call]; exact toll_mono f le
  named f ns as bs le := by rw [fare_call, fare_named, fare_named]; exact ⟨toll_mono f le, toll_mono f le⟩
/-! ## A strict drop at every opening prelude -/
/-- The charges of the count that the measure is compared with. -/
private noncomputable abbrev held : String → Nat := charge (· = callValueName) 1 nesting
private theorem held_eq (f : String) :
    held f = if f = "#slice" ∨ f = "#sliceRaw" ∨ f = callValueName then 1 else 0 := by
  unfold held charge nesting; (repeat' split) <;> simp_all
/-- **The measure against the count of opened views and calls of `#callValue` along a path**: at most one
more, zero where it is, and one more from two on. -/
theorem fare_count (e : RawExpr) : (fare e ≤ count held e + 1 ∧ count held e ≤ fare e) ∧
    (count held e = 0 → fare e = 0) ∧ (2 ≤ count held e → count held e + 1 ≤ fare e) := by
  refine related (P := fun n m => (n ≤ m + 1 ∧ m ≤ n) ∧ (m = 0 → n = 0) ∧ (2 ≤ m → m + 1 ≤ n))
    (spent_follows toll) (count_follows held) (by simp) (by intros; omega) (fun f n m h => ?_) e
  simp only [held_eq]; unfold toll; (repeat' split) <;> omega
/-- **A strict drop at every opening prelude** below the hoist of a call that opens its first argument, in
every scope, whatever functions it declares. There the measure is one more than the count. -/
theorem drops (hf : opensView f = true) (agrees : RawOpenAgrees)
    (run : inlineSliceOpen t (raw b x y) = .ok (v, pre)) (hs : s ∈ pre) :
    net (.stmt s) sc < net (.hoist (.call f (raw b x y :: rest))) sc := by
  refine prelude_drop (u := held) (nesting_opens.charge (by decide)) agrees (fun e => (fare_count e).1.1) ?_ run hs
  have one : 1 ≤ count held (raw b x y) := by
    rw [(count_follows held).call, held_eq, if_pos (by simp)]; exact Nat.le_add_right _ _
  have le : fare (raw b x y) ≤ most fare (raw b x y :: rest) := le_most (.head _)
  have ⟨⟨_, low⟩, _, large⟩ := fare_count (.call f (raw b x y :: rest)); have := (fare_count (raw b x y)).1.2
  have free : ¬ (f = "#slice" ∨ f = "#sliceRaw" ∨ f = callValueName) := by
    rintro (rfl | rfl | rfl) <;> revert hf <;> decide
  have cost := fare_call f (raw b x y :: rest)
  rw [toll, if_neg free, if_pos hf, if_neg (by omega)] at cost; change _ ≤ fare _; omega
/-- The same below a statement that holds the call, such as `(T x, …) = #sliceDecode(view, …)`. -/
theorem drops_statement (hf : opensView f = true) (agrees : RawOpenAgrees) {parent : RawStmt}
    (hp : .call f (raw b x y :: rest) ∈ parent.exprs)
    (run : inlineSliceOpen t (raw b x y) = .ok (v, pre)) (hs : s ∈ pre) :
    net (.stmt s) sc < net (.stmt parent) sc :=
  Nat.lt_of_lt_of_le (drops hf agrees run hs) <|
    Nat.sub_le_sub_right ((weigh_le.mp (Nat.le_refl (weigh fare parent))).1 _ hp) 1
/-! ## No rise at a dispatch -/
/-- **What the routes ask of the output relation.** -/
abbrev Keeps (R : RawExpr → RawExpr → Prop) : Prop := ∀ e a, R e a → fare a ≤ fare e
private theorem names_zero (h : DispatchNames args) : most fare args = 0 :=
  Nat.le_zero.mp <| most_le.mpr fun a ha => by obtain ⟨z, rfl⟩ := h a ha; exact Nat.le_refl _
/-- **The measure covers every candidate**, in every scope: calls on names are within the floor. -/
theorem covers (sc : ElabScope) : EntryTailDispatch.Covers fare 1 sc where
  toConditions := conditions
  scope f as _ names := by rw [fare_call, names_zero names]; exact toll_zero f
  redirect f x as _ := by
    rw [fare_call, fare_call]; exact Nat.le_trans (toll_callValue f (Nat.le_max_right _ _)) (Nat.le_max_right _ _)
private theorem calm (sc : ElabScope) : EntryResidual.Calm fare 1 sc := ⟨conditions, (covers sc).scope⟩
private theorem same : net = EntryResidual.comp (fun _ => fare) 1 := by funext i sc; cases i <;> rfl
/-- **No request of the call tail rises**, those of `EntryDepthHoist.ChargedTree` and the redirect at a
declared `#callValue` included, through any name `f` and to candidates of any name. -/
theorem tail (keep : Keeps R) (r : TailRequest C R sc f args i) : net i sc ≤ net (.hoist (.call f args)) sc :=
  EntryTailDispatch.comp_stays (G := fun _ => fare) (covers sc) keep r
variable {res : Option (Var × PrimTy)} {w : Nat} {c₀ c₁ rn sf : Bool} {h : RawExpr}
/-- **Nor does the step from the hoist of a call to its `.callRet`**, or from a statement to the hoist of a
call that it holds or makes. -/
theorem enters (f : String) (as : List RawExpr) :
    net (.callRet f as res w c₀ c₁ rn sf) sc ≤ net (.hoist (.call f as)) sc ∧
    ∀ s, .call f as ∈ s.exprs ∨ .call f as ∈ roots s → net (.hoist (.call f as)) sc ≤ net (.stmt s) sc := by
  rw [same]
  exact ⟨EntryResidual.hoist_enters (G := fun _ => fare) (calm sc) (Nat.le_refl _),
    fun s hs => EntryResidual.statement_hoists (G := fun _ => fare) hs⟩
/-- **No clause of `LeadingBounds` rises at the `.callRet` of any name**, those of `EntryDepthHoist.Bare`
included. -/
theorem outside [FreshNames] : OutsideOrdinary.LeadingBounds C net sc f args res
    (net (.callRet f args res w c₀ false rn sf) sc) := by
  rw [same]; exact EntryResidual.dispatch_stays (G := fun _ => fare) (calm sc)
/-- **Nor at `#callValue`**, declared or not, for all spellings of the fresh names. -/
theorem callValue [FreshNames] : RankPotential.LexLift.CallValueNoRise C net sc h rest res w rn
    (net (.callRet callValueName (h :: rest) res w false false rn sf) sc) := by
  rw [same]; refine EntryResidual.callValue_stays (G := fun _ => fare) (calm sc) fun j => ?_
  simp only [fare_call]; exact Nat.le_trans (toll_callValue _ (Nat.le_max_right _ _)) (Nat.le_max_right _ _)
/-! ## No rise at the other routes -/
/-- **Outputs of a measured knot cost nothing**, so they keep the measure. -/
theorem outputs [FreshNames] {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))] (μ : Call → ElabScope → α) (C : Contract) :
    OutputsWithin (fun e a => fare a = 0 ∧ RankPotential.Within C e a) (knotWith μ C) :=
  fun e sc out ho => ⟨Nat.le_zero.mp <| EntryTailDispatch.silent conditions _
    (OutputCodings.hoisted_calm μ C e sc out ho), RankPotential.outputsWithin_knotWith μ C e sc out ho⟩
private theorem args_le (f : String) (as : List RawExpr) : spents toll as ≤ spent toll (.call f as) := by
  rw [spent]; exact toll_grows _ _
private theorem lower (h : weigh fare s ≤ fare e) : net (.stmt s) sc ≤ net (.hoist e) sc := Nat.sub_le_sub_right h 1
private theorem literal_zero (bs : List Nat) : spent toll (.bytesLit bs) = 0 :=
  Nat.le_zero.mp <| conditions.written_le (.fixed (by decide)) fun a ha => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; exact Nat.le_refl _
private theorem atom_zero (h : CaptureAtom x) : spent toll x = 0 := by
  rcases captureAtom_cases x h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨bs, rfl⟩ <;>
    first | rfl | exact literal_zero bs
private theorem add_le : spent toll (sliceAdd a b) ≤ max (spent toll a) (spent toll b) ∧
    spent toll (sliceSub a b) ≤ max (spent toll a) (spent toll b) := by
  unfold sliceAdd sliceSub; constructor <;> split <;> simp only [spent] <;> omega
local macro "inside" : tactic => `(tactic| refine Nat.le_trans ?_ (args_le _ _))
/-- Bound the parts of a concrete statement, whose free calls cost what their arguments do. -/
local macro "paid" : tactic => `(tactic| (
  simp only [fare, weigh, peak, LoopCodings.peaks, most, RawStmt.exprs, RawStmt.flatMapDeep, roots,
    List.cons_append, RawLoopSpec.exprs, Option.toList, List.flatMap_cons, List.flatMap_nil, List.nil_append,
    List.append_nil, spent, spents, literal_zero, Nat.zero_le, Nat.max_zero, Nat.zero_max, Nat.max_self] at *
  try simp (discharger := decide) only [toll_free, Nat.zero_le, Nat.max_zero, Nat.zero_max, Nat.max_self] at *
  try omega))
private theorem opened (h : inlineSliceOpen t a = .ok (v, pre)) :
    spent toll v.off ≤ spent toll a ∧ spent toll v.len ≤ spent toll a := by
  rcases ElabCallHeight.inlineSliceOpen_cases t a v pre h with ⟨rfl, _⟩ | ⟨b, x, y, rfl⟩
  · have := (add_le (a := v.fin) (b := v.off)).2; have := args_le "#sliceDesc" [.name v.base, v.off, v.fin]
    simp only [spents, spent] at this ⊢; simp only [SliceView.len]; omega
  · obtain ⟨off, _, size⟩ := inlineSliceOpen_raw_potential_zero (callWeights held) rfl rfl rfl t b x y v pre h
    exact ⟨Nat.le_trans (Nat.le_of_eq ((fare_count _).2.1 off)) (Nat.zero_le _),
      Nat.le_trans (Nat.le_of_eq ((fare_count _).2.1 size)) (Nat.zero_le _)⟩
private theorem held_le (keep : Keeps R) (h : HoistBuiltinDecreases.Held R a b) : spent toll b ≤ spent toll a :=
  h.elim (keep _ _) fun ⟨_, h⟩ => h ▸ Nat.zero_le _
/-- **No request of a slice call rises.** -/
theorem slice_request (keep : Keeps R) (h : SliceRequest R e a) : fare a ≤ fare e := by
  cases h with
  | shifted n hb hi => have := held_le keep hb; have := held_le keep hi; inside; paid
  | @offset off len ix past xv h =>
    have := (add_le (a := off) (b := xv)).1; have : spent toll xv = 0 := by rcases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
    inside; paid
  | element _ h | decode _ h => have := opened h; inside; paid
  | length h => refine Nat.le_trans (opened h).2 (Nat.le_trans ?_ (args_le _ _)); exact Nat.le_max_left _ _
/-- `s` is in the prelude of the raw slice that the opener call `e` opens. -/
def Opening (e : RawExpr) (s : RawStmt) : Prop := ∃ f t b x y v pre rest, opensView f = true ∧
  e = .call f (raw b x y :: rest) ∧ inlineSliceOpen t (raw b x y) = .ok (v, pre) ∧ s ∈ pre
/-- **No statement of a slice call rises**, and those of a prelude drop (`drops`). -/
theorem slice_statement (keep : Keeps R) (h : SliceGenerated R e s) (old : ¬ Opening e s) :
    net (.stmt s) sc ≤ net (.hoist e) sc := by
  refine lower ?_
  cases h with
  | @held ix ix' off len past x h => have := keep _ _ h; inside; paid
  | prelude rest hf h hs =>
    rcases ElabCallHeight.inlineSliceOpen_cases _ _ _ _ h with ⟨_, rfl⟩ | ⟨b, i, j, rfl⟩
    · cases hs
    · exact (old ⟨_, _, _, _, _, _, _, _, hf, rfl, h, hs⟩).elim
  | @copy t view v pre copy s T L j r h hc hs =>
    have := opened h; have add := (add_le (a := v.off) (b := .name j)).1; inside
    simp only [spents, spent, Nat.max_zero] at add ⊢; generalize spent toll view = n at *
    simp only [sliceCopyBody, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> first | (paid; done) | (cases hc <;> paid)
/-- **The bounds of the slice route** at the repaired rank, from those of `p` at the edges that open no
raw slice. -/
theorem slices {α : Type} [WellFoundedRelation α] {p : Call → ElabScope → α} (keep : Keeps R) (agrees : RawOpenAgrees)
    (request : ∀ sc e a, SliceRequest R e a → WellFoundedRelation.rel (p (.hoist a) sc) (p (.hoist e) sc))
    (statement : ∀ sc e s, SliceGenerated R e s → ¬ Opening e s →
      WellFoundedRelation.rel (p (.stmt s) sc) (p (.hoist e) sc)) :
    BuiltinBoundsV2 (SliceRequest R) (SliceGenerated R) (ahead net p) where
  request sc e a h := (ahead_iff (request sc e a h)).mpr (Nat.sub_le_sub_right (slice_request keep h) 1)
  statement sc e s gen := by
    by_cases old : Opening e s
    · obtain ⟨f, t, b, x, y, v, pre, rest, hf, rfl, run, hs⟩ := old; exact .left _ _ (drops hf agrees run hs)
    · exact (ahead_iff (statement sc e s gen old)).mpr (slice_statement keep gen old)
/-- **No scoped member request rises.** -/
theorem member_request (h : ScopedEntryRoute.ScopedRequest C sc e a) : fare a ≤ fare e := by
  cases h with
  | operand h => exact conditions.mem (BuiltinCodings.operand_part h)
  | named f ns args =>
    have all (a) (h : Request (.named f ns args) a) : fare a ≤ fare (.named f ns args) := by
      cases h with
      | operand h => exact conditions.mem (BuiltinCodings.operand_part h)
      | named _ _ _ as all =>
        exact (conditions.named f ns args as (most_le.mpr fun a ha => (all a ha).elim le_most
          fun h => h ▸ Nat.zero_le _)).1
    exact all _ (.namedCall C f ns args)
  | ecrecover => paid
/-- **No early request rises.** -/
theorem early_request (h : EarlyRequest e a) : fare a ≤ fare e := by
  cases h with
  | erc7201 a => unfold erc7201Synth; paid
  | prefixWord a w hf hn =>
    exact Nat.le_trans (conditions.written_le (m := 0) (.type _ _) (by simp [fare, spent])) (Nat.zero_le _)
/-- **No statement of a member or early request rises.** -/
theorem builtin_statement (keep : Keeps R) (h : HoistBuiltinDecreases.Generated R e s ∨ EarlyGenerated R e s) :
    net (.stmt s) sc ≤ net (.hoist e) sc := by
  refine lower ?_; rcases h with h | h
  · cases h with
    | power hx hy body hs =>
      have := atom_zero hx; have := atom_zero hy; cases body
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; rcases hs with rfl | rfl <;> paid
    | shortLeft _ _ _ h | recoverBytes _ h => have := keep _ _ h; paid
    | hashBytes _ _ h => have := keep _ _ h; inside; paid
    | shortRight a b x short => split <;> paid
    | conditional h body hs =>
      have := keep _ _ h; cases body <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      all_goals first | (rcases hs with rfl | rfl <;> paid) | (subst hs; paid)
    | assign l h held =>
      have := keep _ _ h; rcases held with rfl | atom <;> first | (have := atom_zero atom; paid; done) | paid
    | opAssign | hashWord => paid
    | array hs =>
      simp only [inlineArrayBody, List.mem_cons, List.mem_map] at hs; rcases hs with rfl | ⟨⟨a, i⟩, hm, rfl⟩
      · paid
      · have : spent toll a ≤ _ := le_most (List.fst_mem_of_mem_zipIdx hm); rw [← spents_most] at this; paid
    | bytes _ hs =>
      simp only [bytesLiteralBody, List.mem_cons, List.mem_map] at hs; rcases hs with rfl | ⟨⟨a, i⟩, _, rfl⟩ <;> paid
  · cases h with
    | @prefixBytes _ a _ _ _ h =>
      have := keep _ _ h
      have : fare (HoistBytesPrefix.operand a) ≤ fare a := by
        unfold HoistBytesPrefix.operand; split <;> first | exact Nat.le_refl _ | exact conditions.mem (by simp [RawExpr.parts])
      inside; paid
    | prefixStep a _ _ hs =>
      simp only [HoistBytesPrefix.stmts, List.mem_cons, List.mem_map] at hs
      rcases hs with rfl | ⟨i, _, rfl⟩ <;> (try unfold HoistBytesPrefix.step) <;> paid
private theorem word_le {V : RawExpr → Prop} (hV : ∀ v, V v → fare v ≤ n) (h : Word V e) : fare e ≤ n := by
  induction h with
  | input h => exact hV _ h
  | num | name => exact Nat.zero_le _
  | arith _ _ _ i j => exact Nat.max_le.mpr ⟨i, j⟩
  | cell | row | item => simp_all [fare, spent]
  | field _ _ ih | newArr _ _ ih => exact ih
open Encodings in
/-- **No input and no statement of an encoder rises**, declared or not. Those of an undeclared encoder
drop at `EntryDepthHoist.encoding`; here the encoders are free. -/
theorem encoding (keep : Keeps R) (selected : isEncoder f = true) :
    (∀ a, EncodeInput (.call f args) a → fare a ≤ fare (.call f args)) ∧
    ∀ s, EncodeGenerated R (.call f args) s → net (.stmt s) sc ≤ net (.hoist (.call f args)) sc := by
  have input (a) (h : EncodeInput (.call f args) a) : fare a ≤ fare (.call f args) := by
    have arg {a} (ha : a ∈ args) : fare a ≤ fare (.call f args) := conditions.mem (e := .call f args) ha
    have mark {g n} (h : fare (.call g [a]) ≤ n) : fare a ≤ n :=
      Nat.le_trans (conditions.mem (e := .call g [a]) (.head _)) h
    cases h with
    | argument h => exact arg h
    | marked h => exact mark (arg h)
    | member h => exact Nat.le_trans (conditions.mem (e := .tuple _) h) (arg (.tail _ (.head _)))
    | markedMember h => exact mark (Nat.le_trans (conditions.mem (e := .tuple _) h) (arg (.tail _ (.head _))))
    | receiver _ m => exact Nat.le_trans (conditions.mem (e := .field a m) (.head _)) (arg (.head _))
    | signature s rest => refine Nat.le_trans ?_ (arg (.head _)); paid
    | number | functionValue => exact Nat.zero_le _
  refine ⟨input, fun s hs => lower ?_⟩
  cases hs with
  | intro _ enc =>
    generalize fare (.call f args) = n at *
    have value (v) (hv : EncodeValue R (.call f args) v) : fare v ≤ n := by
      cases hv with
      | literal h => exact input _ h
      | hoisted h r => exact Nat.le_trans (keep _ _ r) (input _ h)
      | name => exact Nat.zero_le _
    induction enc with
    | word T x k h => have := word_le value h; cases k <;> simp only [AbiKind.word] <;> paid
    | memory _ _ h => have := word_le value h; paid
    | assign h h' => have := word_le value h; have := word_le value h'; paid
    | byte _ h h' => have := word_le value h; have := word_le (n := 0) (fun _ => False.elim) h'; paid
    | loop h _ ih => exact weigh_le.mpr ⟨by simpa [RawStmt.exprs, RawLoopSpec.exprs] using word_le value h, nofun,
      by simpa [RawStmt.blocks] using ih⟩
/-- **The decoder's request does not rise.** -/
theorem decode_request (h : Decode.DecodeRequest C e a) : fare a ≤ fare e := by cases h; paid
/-- **No statement of the decoder rises**, also where it converts with an enum named like an opener: the
call of any name on a name is within the floor. -/
theorem decode_statement [FreshNames] (keep : Keeps R) (gen : Decode.DecodeGenerated C R e s) :
    net (.stmt s) sc ≤ net (.hoist e) sc := by
  suffices weigh fare s ≤ max 1 (fare e) by simp only [comp]; omega
  obtain ⟨args, rfl⟩ : ∃ args, e = .call abiDecodeName args := by cases gen <;> exact ⟨_, rfl⟩
  obtain ⟨b, T, i, n, rfl, ⟨x, b', out, rfl⟩ | dec⟩ := DecodeCodings.generated_named gen
  · have := keep _ _ out; refine Nat.le_trans ?_ (Nat.le_trans (args_le _ _) (Nat.le_max_right _ _)); paid
  clear gen
  have part (v) (h : DecodeCodings.Part C b v) :
      fare v ≤ max 1 (fare (.call abiDecodeName [b, T, .num i, .num n])) := by
    rcases h with ⟨base, o, L, rfl, hv⟩ | ⟨f, x, _, rfl⟩
    · refine Nat.le_trans (Nat.le_trans ?_ (args_le _ _)) (Nat.le_max_right _ _)
      have := args_le sliceViewName [.name base, o, L]; simp only [spents, fare, spent] at this ⊢
      rcases hv with hv | hv <;> rw [hv] <;> omega
    · exact Nat.le_trans (toll_zero f) (Nat.le_max_left _ _)
  generalize max 1 (fare (.call abiDecodeName [b, T, .num i, .num n])) = n at *
  induction dec with
  | loop h _ ih => exact weigh_le.mpr ⟨by simpa [RawStmt.exprs, RawLoopSpec.exprs] using word_le part h, nofun,
      by simpa [RawStmt.blocks] using ih⟩
  | allocate | revert => paid
  | assign h h' | sign h h' => have := word_le part h; have := word_le part h'; paid
  | decl _ _ h | memory _ _ h | require h => have := word_le part h; paid
/-- **The bounds of these routes and of the call tail carry over** to `net` in front of any rank `p`. -/
theorem routes [FreshNames] {α : Type} [WellFoundedRelation α] {p : Call → ElabScope → α} (keep : Keeps R) :
    (ScopedEntryRoute.MemberScoped C R p → ScopedEntryRoute.MemberScoped C R (ahead net p)) ∧
    (ScopedEntryRoute.EarlyScoped R p → ScopedEntryRoute.EarlyScoped R (ahead net p)) ∧
    (DecodeLexLift.DecodeBounds C R p → DecodeLexLift.DecodeBounds C R (ahead net p)) ∧
    (CallTailBoundsV2 C R p → CallTailBoundsV2 C R (ahead net p)) :=
  have low {a b : Nat} (h : a ≤ b) : a - 1 ≤ b - 1 := Nat.sub_le_sub_right h 1
  ⟨fun b => ⟨fun _ _ _ h => (ahead_iff (b.request _ _ _ h)).mpr (low (member_request h)),
      fun _ _ _ h => (ahead_iff (b.statement _ _ _ h)).mpr (builtin_statement keep (.inl h.2))⟩,
    fun b => ⟨fun _ _ _ h => (ahead_iff (b.request _ _ _ h)).mpr (low (early_request h.2)),
      fun _ _ _ h => (ahead_iff (b.statement _ _ _ h)).mpr (builtin_statement keep (.inr h.2))⟩,
    fun b => ⟨fun _ _ _ u h => (ahead_iff (b.request _ _ _ u h)).mpr (low (decode_request h)),
      fun _ _ _ u h => (ahead_iff (b.statement _ _ _ u h)).mpr (decode_statement keep h)⟩,
    fun b => TailLexLift.boundsV2_of_le b fun _ _ _ _ => tail keep⟩
/-! ## Why the due less a floor is not enough -/
/-- **Every opening prelude drops** at the due `due D u` less one, in the scope at hand. -/
def Dropping (D : String → Prop) (u : String → Nat) : Prop :=
  ∀ {f t b x y v pre rest s}, opensView f = true → inlineSliceOpen t (raw b x y) = .ok (v, pre) → s ∈ pre →
    weigh (due D u) s - 1 < due D u (.call f (raw b x y :: rest)) - 1
/-- They do where no charged name is spared or written by the passes. -/
theorem due_drops (agrees : RawOpenAgrees) (o : Opens u)
    (paid : ∀ f, 0 < u f → ¬ Written f ∧ ¬ D f) : Dropping D u := fun {f t b x y v pre rest s} _ run hs => by
  have near (e) : due D u e ≤ count u e + 1 ∧ (0 < count u e → count u e + 1 ≤ due D u e) := by
    refine related (P := fun n m => n ≤ m + 1 ∧ (0 < m → m + 1 ≤ n)) due_follows (count_follows u)
      (by simp) (by intros; omega) (fun f n m h => ?_) e
    rcases Nat.eq_zero_or_pos (u f) with z | z
    · unfold owed; rw [z]; (repeat' split) <;> omega
    · rw [owed, if_neg (paid f z).1, if_neg fun h => (paid f z).2 h.2]; omega
  refine prelude_drop o agrees (fun e => (near e).1) ((near _).2 ?_) run hs
  have := o.positive; simp only [count, exprPotential, exprPotentials, callWeights]; omega
/-- **The drop fails** at an opener around `raw b 0 0` or `crossed` as soon as one of the two names is spared. -/
theorem due_fails (agrees : RawOpenAgrees) (o : Opens u)
    (bare : u "#sliceDesc" = 0 ∧ u "#sliceEnd" = 0) (spared : D "#slice" ∨ D "#sliceRaw") :
    ¬ Dropping D u := fun all => by
  have free := (EntryDepthHoist.forced o).1
  simp only [EntryDepthHoist.sliceFree, List.take, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true] at free
  have un : ∀ g ∈ charged, ¬ Written g := fun g h w => written_free w h
  simp only [charged, List.forall_mem_cons] at un; by_cases h : D "#sliceRaw"
  · obtain ⟨⟨v, pre⟩, run⟩ : ∃ o, inlineSliceOpen "t" (raw (.name "b") (.num 0) (.num 0)) = .ok o := ⟨_, rfl⟩
    obtain ⟨_, s, _, eq⟩ : ∃ v s pre, SliceOpenDepth.inlineSliceOpenV2 "t" (raw (.name "b") (.num 0) (.num 0)) =
      .ok (v, s :: pre) := ⟨_, _, _, rfl⟩
    cases (agrees _ _ _ _ _ _ run).symm.trans eq; have low := all (f := "#sliceLength") (rest := []) rfl run (.head _)
    simp [due, dues, owed, *] at low
  · obtain ⟨v, pre, run⟩ := EntryRawPrelude.crossed_first agrees "t"
    have low := all (f := "#sliceLength") (rest := []) rfl run (.head _); have h' := spared.resolve_right h
    revert low
    simp [EntryRawPrelude.crossedAt, weigh, RawStmt.exprs, peak, most, RawStmt.flatMapDeep, roots, due, dues, owed, *]
    (repeat' split) <;> omega
/-- **A floor of one works exactly where neither name is declared**: only there do charges, zero at `#sliceDesc` and
`#sliceEnd`, and spared names exist that count views, cover the candidates and drop at every prelude. -/
theorem floor_iff (agrees : RawOpenAgrees) (sc : ElabScope) :
    (∃ D u, Opens u ∧ (u "#sliceDesc" = 0 ∧ u "#sliceEnd" = 0) ∧
        EntryTailDispatch.Covers (due D u) 1 sc ∧ Dropping D u) ↔
      ¬ Declared sc "#slice" ∧ ¬ Declared sc "#sliceRaw" := by
  constructor
  · rintro ⟨D, u, o, bare, L, all⟩; have pays := (EntryDepthHoist.forced o).2.2.1
    have un {g} (h : g ∈ charged) : ¬ Written g := fun w => written_free w h
    have spared {f} (h : Declared sc f) (w : ¬ Written f) (pos : 0 < u f) : D f := by
      have := L.scope f [] h nofun; rw [due_follows.call, owed, if_neg w] at this; split at this
      · next h => exact h.2
      · simp only [most] at this; omega
    exact ⟨fun h => due_fails agrees o bare (.inl (spared h (un (by decide)) pays.1)) all,
      fun h => due_fails agrees o bare (.inr (spared h (un (by decide)) pays.2)) all⟩
  · rintro ⟨slice, view⟩
    refine ⟨fun _ => False, nesting, nesting_opens, by decide, EntryTailDispatch.due_covering fun f h =>
      .inl (if_neg ?_), due_drops agrees nesting_opens fun f h => ⟨fun w => ?_, id⟩⟩
    · rintro (rfl | rfl) <;> contradiction
    · rw [nesting_routes.2.1 f w] at h; cases h
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDepthDispatch.drops_statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/ #guard_msgs (whitespace := lax) in #print axioms drops_statement
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDepthDispatch.callValue' depends on axioms: [propext, Quot.sound] -/ #guard_msgs (whitespace := lax) in #print axioms callValue
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDepthDispatch.slices' depends on axioms: [propext, Classical.choice, Quot.sound] -/ #guard_msgs (whitespace := lax) in #print axioms slices
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDepthDispatch.encoding' depends on axioms: [propext, Quot.sound] -/ #guard_msgs (whitespace := lax) in #print axioms encoding
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDepthDispatch.routes' depends on axioms: [propext, Quot.sound] -/ #guard_msgs (whitespace := lax) in #print axioms routes
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDepthDispatch.floor_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/ #guard_msgs (whitespace := lax) in #print axioms floor_iff
end Solidity.ElabKnotLaws.RankClosed.EntryDepthDispatch
