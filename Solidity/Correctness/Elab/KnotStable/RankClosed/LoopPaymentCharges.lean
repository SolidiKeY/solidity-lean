import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.Slices
import Solidity.Correctness.Elab.KnotStable.RankClosed.LoopPayment

/-!
# The loop payment at any charges of calls

`pay[u]` is `LoopPayment.payment` with a call of `f` charged `u f`, for any `u : String → Nat`: the
potential of an expression at a hoist, `peak` plus `stmtCount` at a statement, the potential of the
arguments at a `callRet`. It is a notation, not a definition. At the landed charges it is
`LoopPayment.payment` (`pay_landed`). The bounds of `LoopPayment` hold for it under these conditions:

* none on `u`: `nested_stays` with `block_stays`, `branch_stays`, `body_stays` and `checked_stays`;
  `unchecked_stays`; `loop_drops`; `middle_stays`, `middle_drops`; `loop_field`.
* the marker of byte literals is free, `u bytesLitName = 0`: `power_stays`, `generated_stays`,
  `requests_stays`, `own_stays`. The block of a power holds such a literal beside its
  loop, and the unit of the power pays for the loop only. The condition is necessary for the
  requests (`requests_iff`), by the power alone (`literal_needed`); no converse of `own_stays` is
  stated.
* a copy pays for its two loops, `2 ≤ u "#sliceCopy"`: `slice_copy_stays`. It is necessary where
  the descriptor `#sliceDesc` is free (`copy_needed`). Where the marker of the view is charged, that
  charge could help to pay; this is not used here.

`Charges` holds the two conditions. The landed charges meet it (`charges_landed`), and so do those
that also charge `#slice` three (`charges_sliced`): no bound of the list is lost there.

As in `LoopPayment`, that hoisted values are charged no more than their sources (`OutputsKeep u`) and
that the passes before lowering do not raise the maximum (`PassesKeep u`) are hypotheses. Neither is
discharged at any `u`. The statements that open a slice before it is copied are not treated, nor is
the rise at the raw `.pushOpAssign .pow`. `Solidity.Goals.elabKernelTotal` stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.LoopPaymentCharges
open Semantics ElabV2 ElabV3 ElabAgree StmtDecreases HoistCallTailDecreases
open LoopCodings StatementLexLift ElabLoopMeasure
open LoopPayment (hoistWeights)

/-! ## The component -/

set_option quotPrecheck false in
/-- `LoopPayment.hoistWeights` with the charges `u` of calls. -/
local notation "weights[" u "]" => ({hoistWeights with call := u} : ExprWeights)
set_option quotPrecheck false in
/-- The charge of an expression, along its costliest path. -/
local notation "cost[" u "]" => exprPotential weights[u]
set_option quotPrecheck false in
/-- `LoopPayment.payment` at the charges `u`. -/
local notation "pay[" u "]" => (fun (i : Call) (sc : ElabScope) => match i, sc with
  | .hoist e, _ => cost[u] e
  | .stmt s, _ => peak cost[u] s + stmtCount s
  | .callRet _ args .., _ => exprPotentials weights[u] args)

/-- **The landed component** is the instance at its own charges. -/
theorem pay_landed : pay[hoistWeights.call] = LoopPayment.payment := rfl

/-- **The conditions on the charges.** Each theorem below takes only the one it needs. -/
structure Charges (u : String → Nat) : Prop where
  /-- The marker of byte literals is free. -/
  literal : u bytesLitName = 0
  /-- A slice copy pays for the loop over the elements and the loop over a row. -/
  copy : 2 ≤ u "#sliceCopy"

/-- The landed charges meet the conditions. -/
theorem charges_landed : Charges hoistWeights.call := ⟨by decide, by decide⟩

/-- **The charges that also charge `#slice` three** meet the conditions. -/
theorem charges_sliced : Charges fun f => if f = "#slice" then 3 else hoistWeights.call f :=
  ⟨by decide, by decide⟩

variable {u : String → Nat} {C : Contract} {sc sc' : ElabScope}

/-- A smaller charge is enough, at any scopes. -/
private theorem stays {i : Call} {n : Nat} (h : pay[u] i sc ≤ n) : Stays pay[u] i sc n :=
  stays_nat_iff.mpr h

/-! ## Nested statements -/

private theorem listed {t : RawStmt} {ss : List RawStmt} (h : t ∈ ss) :
    peak cost[u] t + stmtCount t ≤ peaks cost[u] ss + listCount ss :=
  Nat.add_le_add (peaks_le.mp (Nat.le_refl _) t h) (mem_le h).1

/-- **From a statement to one in its blocks**, at any charges and scopes. -/
theorem nested_stays {s t : RawStmt} {b : List RawStmt} (hb : b ∈ s.blocks) (ht : t ∈ b) :
    Stays pay[u] (.stmt t) sc' (pay[u] (.stmt s) sc) := stays <|
  Nat.le_trans (listed ht) (Nat.add_le_add ((peak_le.mp (Nat.le_refl _)).2 b hb) (block_le hb).1)

/-- From a block to its statements. -/
theorem block_stays (ss : List RawStmt) (sc : ElabScope) : ∀ t ∈ ss,
    Stays pay[u] (.stmt t) {sc with top := false} (pay[u] (.stmt (.block ss)) sc) :=
  fun _ => nested_stays (sc := sc) (s := .block ss) (.head _)

/-- From a conditional to the statements of its branches. -/
theorem branch_stays (c : RawExpr) (t e : List RawStmt) (sc : ElabScope) : ∀ s, s ∈ t ∨ s ∈ e →
    Stays pay[u] (.stmt s) {sc with top := false} (pay[u] (.stmt (.ite c t e)) sc) :=
  fun _ hs => hs.elim (nested_stays (sc := sc) (s := .ite c t e) (.head _))
    (nested_stays (sc := sc) (s := .ite c t e) (.tail _ (.head _)))

/-- From a lowered loop to the statements of its body. -/
theorem body_stays (a : RawLoopSpec) (c : RawExpr) (ss : List RawStmt) (sc : ElabScope) : ∀ t ∈ ss,
    Stays pay[u] (.stmt t) {sc with top := false} (pay[u] (.stmt (.loop a c ss)) sc) :=
  fun _ => nested_stays (sc := sc) (s := .loop a c ss) (.head _)

/-- From `checked { … }` to its statements. -/
theorem checked_stays (o : OFMode) (ss : List RawStmt) (sc : ElabScope) : ∀ t ∈ ss,
    Stays pay[u] (.stmt t) {sc with overflow := some o, top := false}
      (pay[u] (.stmt (.checked o ss)) sc) :=
  fun _ => nested_stays (sc := sc) (s := .checked o ss) (.head _)

/-! ## `unchecked` -/

/-- The wrapping rewrite of an expression does not raise its charge, whatever calls cost. -/
theorem uncheck_cost (e out : RawExpr) (h : e.uncheck = .ok out) : cost[u] out ≤ cost[u] e := by
  refine mapM_potential _ _ (fun a b hab => ?_) e out h
  obtain ⟨mid, hm, hab⟩ := RankPotential.bind_ok hab
  refine Nat.le_trans ?_
    (UncheckedNegationEntryV2.foldConst_output_potential weights[u] rfl rfl a mid hm)
  cases mid <;> simp only [] at hab <;> cases hab <;> try exact Nat.le_refl _
  rename_i op a b
  cases op <;> simp only [exprPotential, hoistWeights] <;> omega

section Uncheck
variable {g : RawExpr → Nat} {m : Nat} (keep : ∀ a b, a.uncheck = .ok b → g b ≤ g a)
include keep

private theorem uncheck_own {s out : RawStmt} (h : s.mapExprsM RawExpr.uncheck = .ok out)
    (low : ∀ e ∈ s.exprs, g e ≤ m) : ∀ e ∈ out.exprs, g e ≤ m := fun e he => by
  obtain ⟨x, hx, rfl | run⟩ := RawStmt.mapExprsM_origin _ s out h e he
  · exact low _ hx
  · exact Nat.le_trans (keep _ _ run) (low x hx)

private theorem uncheck_all {es out : List RawExpr} (h : es.mapM RawExpr.uncheck = .ok out) :
    (∀ e ∈ es, g e ≤ m) → ∀ e ∈ out, g e ≤ m :=
  uncheck_own keep (s := .eval es) (out := .eval out) (by simp only [RawStmt.mapExprsM, h]; rfl)

private theorem uncheck_option {e out : Option RawExpr} (h : e.mapM RawExpr.uncheck = .ok out) :
    (∀ a ∈ e.toList, g a ≤ m) → ∀ b ∈ out.toList, g b ≤ m :=
  uncheck_own keep (s := .ret e) (out := .ret out) (by simp only [RawStmt.mapExprsM, h]; rfl)

attribute [local irreducible] RawExpr.uncheck

/-- The rewrite of statements, for any `g` that the rewrite of expressions keeps.
`StatementCodings.uncheckStmts_peaks` asks more: that `g` treats `**` as its wrapping form. -/
private theorem uncheck_peaks (one : g (.num 1) = 0) (n : Nat) : ∀ ss, CalleeKernel.listWeight ss = n →
    ∀ out, uncheckStmts ss = .ok out → peaks g ss ≤ m → peaks g out ≤ m := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rintro (_ | ⟨s, ss⟩) rfl out h low
    · rw [uncheckStmts.eq_def] at h; cases h; exact low
    obtain ⟨hs, htail⟩ := Nat.max_le.mp low
    have rest {b out : List RawStmt} (h : uncheckStmts b = .ok out)
        (hb : CalleeKernel.listWeight b < CalleeKernel.stmtWeight s + CalleeKernel.listWeight ss) :
        peaks g b ≤ m → peaks g out ≤ m := ih _ hb b rfl out h
    clear ih low
    have pos := CalleeKernel.stmtWeight_pos s
    obtain ⟨own, blocks⟩ := peak_le.mp hs
    rw [uncheckStmts.eq_def] at h
    cases s <;> try cases ‹OFMode›
    all_goals first
      | (cases h; done)
      | (obtain ⟨s', head, h⟩ := RankPotential.bind_ok h
         obtain ⟨ss', run, h⟩ := RankPotential.bind_ok h; cases h
         exact Nat.max_le.mpr ⟨peak_le.mpr ⟨uncheck_own keep head own,
           RawStmt.mapExprsM_blocks _ _ s' head ▸ blocks⟩, rest run (by omega) htail⟩)
      | (simp only [pure_bind] at h
         repeat' (obtain ⟨_, _, next⟩ := RankPotential.bind_ok h; clear h; have h := next; clear next)
         cases h
         refine Nat.max_le.mpr ⟨peak_le.mpr ?_, rest ‹uncheckStmts ss = .ok _› (by omega) htail⟩
         clear hs htail
         simp only [CalleeKernel.stmtWeight, RawStmt.blocks, RawStmt.exprs,
           List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
           implies_true, and_true, true_and] at *
         have all {es out} := uncheck_all keep (m := m) (es := es) (out := out)
         have option {e out} := uncheck_option keep (m := m) (e := e) (out := out)
         grind)

end Uncheck

/-- From `unchecked { … }` to its rewritten statements, at any charges. -/
theorem unchecked_stays (ss body : List RawStmt) (sc : ElabScope) (h : uncheckStmts ss = .ok body) :
    ∀ t ∈ body, Stays pay[u] (.stmt t) {sc with unchecked := true, top := false}
      (pay[u] (.stmt (.unchecked ss)) sc) := fun _ ht => stays <|
  Nat.le_trans (listed ht) <| Nat.add_le_add
    (uncheck_peaks uncheck_cost rfl _ ss rfl body h (Nat.le_refl _))
    (Nat.le_of_eq (uncheckStmts_loopCount ss body h))

/-! ## Requests of the hoister -/

/-- `LoopPayment.OutputsKeep` at the charges `u`: a hoisted value is charged no more than its
source. This is assumed here, not proved. -/
def OutputsKeep (u : String → Nat) (R : RawExpr → RawExpr → Prop) : Prop :=
  ∀ a a', R a a' → cost[u] a' ≤ cost[u] a

/-- At the landed charges this is the landed hypothesis. -/
theorem outputsKeep_landed : OutputsKeep hoistWeights.call = LoopPayment.OutputsKeep := rfl

variable {R : RawExpr → RawExpr → Prop}

theorem output_cost (keep : OutputsKeep u R) {a b : RawExpr} (h : Output R a b) :
    cost[u] b ≤ cost[u] a := by
  rcases h with ⟨x, rfl⟩ | h
  · exact Nat.zero_le _
  · exact keep a b h

/-- Reduce the charge of a concrete statement to those of its variables. -/
local macro "charge" : tactic => `(tactic| (
  simp only [peak, peaks, most, RawStmt.exprs, RawLoopSpec.exprs, Option.toList, stmtCount,
    listCount, exprPotential, exprPotentials, hoistWeights, List.nil_append, List.flatMap_nil] at *
  try omega))

/-- **The hoist of a power**, where byte literals are free: no statement of its block is charged more
than `a ** b`, for operands charged no more than `a` and `b`. -/
theorem power_stays (literal : u bytesLitName = 0) (keep : OutputsKeep u R) (T : RawTy)
    (r i : String) {a b a' b' : RawExpr} (ha : Output R a a') (hb : Output R b b') :
    ∀ s ∈ powerBlock T r i a' b',
      Stays pay[u] (.stmt s) sc' (pay[u] (.hoist (.binop .pow a b)) sc) := fun s hs => stays <| by
  have ha := output_cost keep ha
  have hb := output_cost keep hb
  have lit := bytesLit_potential_le weights[u] ((encodePanic 0x11).map UInt8.toNat)
  unfold powerBlock at hs
  generalize RawExpr.bytesLit ((encodePanic 0x11).map UInt8.toNat) = panic at hs lit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  clear keep
  suffices peak cost[u] s ≤ max (cost[u] a) (cost[u] b) ∧ stmtCount s ≤ 1 by
    simp only [exprPotential, hoistWeights] at *; omega
  rcases hs with rfl | rfl <;> refine ⟨?_, by simp only [stmtCount, listCount]; omega⟩ <;>
    simp only [peak, peaks, most, RawStmt.exprs, RawLoopSpec.exprs, Option.toList, exprPotential,
      hoistWeights, List.nil_append, List.flatMap_nil, Nat.max_le] at * <;>
    repeat' first | apply And.intro | omega

/-- **Every statement that a structural node writes itself**, where byte literals are free. -/
theorem generated_stays (literal : u bytesLitName = 0) (keep : OutputsKeep u R) {e : RawExpr}
    {s : RawStmt} (h : Generated R e s) : Stays pay[u] (.stmt s) sc' (pay[u] (.hoist e) sc) := by
  cases h with
  | power T r i ha hb hs => exact power_stays (sc := sc) literal keep T r i ha hb s hs
  | shortCircuit x short h hs =>
    refine stays ?_
    have := keep _ _ h
    clear keep
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · charge
    · split <;> charge
  | ternary T x h hs =>
    refine stays ?_
    have := keep _ _ h
    clear keep
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> charge
  | assign h => refine stays ?_; have := output_cost keep h; clear keep; charge
  | opAssign op l r => refine stays ?_; clear keep; charge

/-- An operand is charged no more than its expression, at any charges. -/
theorem operand_cost {e a : RawExpr} (h : a ∈ operands e) : cost[u] a ≤ cost[u] e := by
  apply part_potential_le _ e a
  cases e <;> first | exact h | exact List.Mem.tail _ h | cases h

/-- **Every request in `Requests`**, where byte literals are free, at any scopes. -/
theorem requests_stays (literal : u bytesLitName = 0) (keep : OutputsKeep u R) {e : RawExpr}
    {i : Call} (h : Requests C R e i) : Stays pay[u] i sc' (pay[u] (.hoist e) sc) := by
  induction h with
  | call => exact .inr rfl
  | named f ns args =>
    refine stays ?_
    have := named_selection_potential weights[u] ((C.structFields f).map (·.1)) ns args
    clear keep; charge
  | operand ha _ ih => exact stays (Nat.le_trans (stays_nat_iff.mp ih) (operand_cost ha))
  | generated g => exact generated_stays (sc := sc) literal keep g

/-- The block of one power needs the marker to be free, whatever its names. -/
theorem literal_needed {T : RawTy} {r i x y : String}
    (h : ∀ s ∈ powerBlock T r i (.name x) (.name y),
      Stays pay[u] (.stmt s) sc' (pay[u] (.hoist (.binop .pow (.num 0) (.num 0))) sc)) :
    u bytesLitName = 0 := by
  have := stays_nat_iff.mp (h _ (.tail _ (.head _)))
  simp only [RawExpr.bytesLit] at this
  charge

/-- **The condition of `requests_stays` is exact**, for outputs that keep the charges. -/
theorem requests_iff (keep : OutputsKeep u R) :
    (∀ e i, Requests C R e i → Stays pay[u] i sc' (pay[u] (.hoist e) sc)) ↔ u bytesLitName = 0 :=
  ⟨fun h => literal_needed (sc := sc) (T := .named "uint") (r := "r") (i := "i") (x := "x") (y := "y")
      fun s hs => h _ (.stmt s) (.generated (.power _ _ _ (.inl ⟨_, rfl⟩) (.inl ⟨_, rfl⟩) hs)),
    fun literal _ _ => requests_stays (sc := sc) literal keep⟩

/-- From a statement to what hoisting one of its prepared expressions requests, where byte literals
are free and the passes that lead from `s` to `s'` do not raise the maximum. -/
theorem own_stays (literal : u bytesLitName = 0) (keep : OutputsKeep u R) {s s' : RawStmt}
    (passes : peak cost[u] s' ≤ peak cost[u] s)
    {e : RawExpr} (he : e ∈ s'.exprs) {i : Call} (h : Requests C R e i) :
    Stays pay[u] i sc' (pay[u] (.stmt s) sc) := stays <|
  Nat.le_trans (stays_nat_iff.mp (requests_stays (sc := sc) (sc' := sc') literal keep h)) <|
    Nat.le_trans ((peak_le.mp passes).1 e he) (Nat.le_add_right _ _)

/-! ## Slice copies -/

/-- The offset and the length of an opened view are charged no more than the view. -/
private theorem open_cost {t : String} {view : RawExpr} {v : SliceView} {pre : List RawStmt}
    (h : inlineSliceOpen t view = .ok (v, pre)) :
    cost[u] v.off ≤ cost[u] view ∧ cost[u] v.len ≤ cost[u] view := by
  have len : cost[u] v.len = _ := sliceSub_potential_max weights[u] rfl rfl v.fin v.off
  rcases ElabCallHeight.inlineSliceOpen_cases t view v pre h with ⟨rfl, _⟩ | ⟨b, i, j, rfl⟩
  · charge
  · obtain ⟨off, _, size⟩ :=
      inlineSliceOpen_raw_potential_zero weights[u] rfl rfl rfl t b i j v pre h
    simp only [off, size, Nat.zero_le, and_self]

/-- **The hoist of a slice copy** that is charged two or more: no statement of its body is charged
more than the call. The statements `pre` that open the slice are not covered. -/
theorem slice_copy_stays [FreshNames] (copies : 2 ≤ u "#sliceCopy") {t : String} {view : RawExpr}
    {v : SliceView} {pre : List RawStmt} (opened : inlineSliceOpen t view = .ok (v, pre)) (T : RawTy)
    (L j r : String) (E : Ty) (ws : List (String × Nat)) {scope : ElabScope} {st st' : ECtx × Nat}
    {m m' : CallMemo} {copy : List RawStmt}
    (run : sliceElementCopy E ws (.index (.name v.base) (sliceAdd v.off (.name j)))
      (.index (.name r) (.name j)) scope st m = .ok ((copy, st'), m')) :
    ∀ s ∈ sliceCopyBody v T L j r copy,
      Stays pay[u] (.stmt s) sc' (pay[u] (.hoist (.call "#sliceCopy" [view])) sc) :=
    fun s hs => stays <| by
  have shape := HoistBuiltinDecreases.elementCopy_shape E ws _ _ _ _ _ _ _ _ run
  have view := open_cost (u := u) opened
  have add : cost[u] (sliceAdd v.off (.name j)) = _ :=
    sliceAdd_potential_max weights[u] rfl rfl v.off (.name j)
  clear run opened
  simp only [sliceCopyBody, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  iterate 3 charge
  cases shape <;> simp only [List.cons_append, List.nil_append] <;> charge

/-- **The condition of `slice_copy_stays` is exact** where the descriptor is free: a copy of rows
needs two. -/
theorem copy_needed [FreshNames] (descriptor : u "#sliceDesc" = 0) {T : RawTy} {L j r b : String}
    {p : PrimTy} {n : Nat} {ws : List (String × Nat)} {scope : ElabScope} {st : ECtx × Nat}
    {m : CallMemo}
    (h : ∀ copy st' m', sliceElementCopy (.ref (.fixed (.prim p) n)) ws
        (.index (.name b) (sliceAdd (.num 0) (.name j))) (.index (.name r) (.name j)) scope st m =
          .ok ((copy, st'), m') →
      ∀ s ∈ sliceCopyBody ⟨b, .num 0, .num 0⟩ T L j r copy, Stays pay[u] (.stmt s) sc'
        (pay[u] (.hoist (.call "#sliceCopy" [.call "#sliceDesc" [.name b, .num 0, .num 0]])) sc)) :
    2 ≤ u "#sliceCopy" := by
  have := stays_nat_iff.mp (h _ _ _ rfl _ (.tail _ (.tail _ (.tail _ (.head _)))))
  simp only [List.cons_append, List.nil_append] at this
  charge

/-! ## Loop lowering -/

variable [FreshNames]

/-- `LoopPayment`'s hypothesis `PassesKeep C hoistLoops` at the charges `u`: the passes before
lowering do not raise the maximum at `s`. This is assumed here, not proved. -/
abbrev PassesKeep (u : String → Nat) (C : Contract) (sc : ElabScope) (Γ : ECtx) (s : RawStmt) : Prop :=
  LoopCodings.PassesKeep C cost[u] sc Γ s

/-- **The payment**, at any charges: it drops strictly from a source loop to every statement that
its prepared form is lowered to, if the passes keep the maximum. -/
theorem loop_drops {Γ : ECtx} {s s' : RawStmt} {ss : List RawStmt} (source : sourceLoop s = true)
    (keep : PassesKeep u C sc Γ s) (prep : LoopPrepared C sc Γ s s') (low : Lowers sc s' ss) :
    ∀ t ∈ ss, WellFoundedRelation.rel (pay[u] (.stmt t) sc) (pay[u] (.stmt s) sc) := by
  intro t ht
  have high := Nat.le_trans (lowers_peak (exprPotential_terms rfl rfl rfl rfl) low t ht) (keep s' prep)
  obtain ⟨_, _, h₁, h₂, h₃⟩ := prep
  obtain ⟨_, _, _, _, run⟩ := low
  have control : s'.control = s.control :=
    (bytes_control h₃).trans ((mapExprs_control h₂).trans (mapExprs_control h₁))
  have count : stmtCount s' = stmtCount s := by rw [← controlCount_eq, control, controlCount_eq]
  have root : rootCount s' = 1 := by
    cases s <;> cases s' <;> first | rfl | (cases control; done) | (cases source; done)
  have few := lowerLoops_single_count none s' sc _ _ _ _ ss run
  have : stmtCount t ≤ listCount ss := (mem_le ht).1
  show peak cost[u] t + stmtCount t < peak cost[u] s + stmtCount s
  omega

/-! ## Between two other components -/

section Middle
variable {α : Type} [WellFoundedRelation α] {c : Call → ElabScope → α} {i : Call} {m : α} {n : Nat}

omit [FreshNames] in
/-- Behind a component `c` that does not rise, the payment need not rise either. -/
theorem middle_stays (first : Stays c i sc m) (second : Stays pay[u] i sc n) :
    Stays (pair c pay[u]) i sc (m, n) := by
  rcases second with second | second
  · exact .inl (rel_iff.mpr (.of_stays first second))
  · exact first.imp (fun first => rel_iff.mpr (.first first))
      fun first => by simp only [pair, first, ← second]

omit [FreshNames] in
/-- Behind a component `c` that does not rise, a drop of the payment is enough. -/
theorem middle_drops (first : Stays c i sc m) (second : pay[u] i sc < n) :
    WellFoundedRelation.rel (pair c pay[u] i sc) (m, n) := rel_iff.mpr (.of_stays first second)

/-- **The field `loop` of `StmtBounds`**, at any charges, with the payment between a component `c`
that does not rise at the loop and any last part `q`. -/
theorem loop_field (q : Call → ElabScope → Nat) (s s' : RawStmt) (Γ : ECtx) (sc : ElabScope)
    (ss : List RawStmt) (keep : PassesKeep u C sc Γ s)
    (first : LoopPrepared C sc Γ s s' → Lowers sc s' ss →
      ∀ t ∈ ss, Stays c (.stmt t) sc (c (.stmt s) sc)) :
    sourceLoop s = true → LoopPrepared C sc Γ s s' → Lowers sc s' ss → ∀ t ∈ ss,
      WellFoundedRelation.rel (pair (pair c pay[u]) q (.stmt t) sc)
        (pair (pair c pay[u]) q (.stmt s) sc) :=
  StatementLexLift.Stmt.loop s s' Γ sc ss fun source prep low t ht =>
    .first (middle_drops (sc := sc) (first prep low t ht) (loop_drops source keep prep low t ht))

end Middle

/-- info: 'Solidity.ElabKnotLaws.RankClosed.LoopPaymentCharges.pay_landed' depends on
  axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms pay_landed
/-- info: 'Solidity.ElabKnotLaws.RankClosed.LoopPaymentCharges.charges_landed' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms charges_landed
/-- info: 'Solidity.ElabKnotLaws.RankClosed.LoopPaymentCharges.charges_sliced' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms charges_sliced
/-- info: 'Solidity.ElabKnotLaws.RankClosed.LoopPaymentCharges.unchecked_stays' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms unchecked_stays
/-- info: 'Solidity.ElabKnotLaws.RankClosed.LoopPaymentCharges.power_stays' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms power_stays
/-- info: 'Solidity.ElabKnotLaws.RankClosed.LoopPaymentCharges.requests_stays' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms requests_stays
/-- info: 'Solidity.ElabKnotLaws.RankClosed.LoopPaymentCharges.requests_iff' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms requests_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.LoopPaymentCharges.own_stays' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms own_stays
/-- info: 'Solidity.ElabKnotLaws.RankClosed.LoopPaymentCharges.slice_copy_stays' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms slice_copy_stays
/-- info: 'Solidity.ElabKnotLaws.RankClosed.LoopPaymentCharges.copy_needed' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms copy_needed
/-- info: 'Solidity.ElabKnotLaws.RankClosed.LoopPaymentCharges.loop_drops' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms loop_drops
/-- info: 'Solidity.ElabKnotLaws.RankClosed.LoopPaymentCharges.middle_stays' depends on
  axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms middle_stays
/-- info: 'Solidity.ElabKnotLaws.RankClosed.LoopPaymentCharges.loop_field' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms loop_field
/-- info: 'Solidity.ElabKnotLaws.RankClosed.LoopPaymentCharges.nested_stays' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms nested_stays

end Solidity.ElabKnotLaws.RankClosed.LoopPaymentCharges
