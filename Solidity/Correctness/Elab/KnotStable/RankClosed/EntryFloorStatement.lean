import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryErrorLoops
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryStatementPush
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryTailDispatch
import Solidity.Correctness.Elab.KnotStable.RankClosed.LoopPaymentCharges
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedStatementCore
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedStatementInit
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedStatementOwn
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedStatementStructural
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedStatementWrites

/-!
# The repaired charges at the requests of a statement

`EntryTailDispatch` repairs three components of the entry rank, `leading`, `calls` and `loops`, for a call. This file compares them where a
statement makes the request. `leading` and `calls` are `comp`, a measure of expressions less a floor `k`, and `comp` reads the calls that a
statement makes from `roots`. Here the list is a parameter `r` (`weighAt`, `ask`, `compAt`; `compAt_roots` is the landed case).

* **What the comparisons use** of a measure `g` and a list `r` is `Fit`: the landed `TryPushCodings.Conditions`; that a function in scope
  costs at most `k` on names; that an output costs no more than its source; that `r` lists nothing at the statements of `callless` and all
  that `roots` does. `EntryTailDispatch.Covers` asks for more, `redirect`, which no comparison here uses. `fits` gives it at both components.
* **The families**, each at any `Fit`: nested statements (`nested`, for any `g` and `r`); `unchecked`, for a list whose calls the rewrite
  does not raise, as `roots` (`Fit.unchecked`, `roots_keeps`); a source loop, for a list to which lowering adds no call, as `roots`
  (`Fit.loop`, `Fit.reader_adds`, `Fit.roots_adds`); the requests of every expression that the passes leave, so the hoists of the statement itself, `transfer`,
  and the operands of compound assignments, sends and `try` (`Fit.own`); `revert m;` and `require(c, m);` (`Fit.own_sites`, a `Fit` in each scope);
  initializations, assignments, their updates and wrapped pushes (`Fit.writes`); memory and storage declarations and the slice base
  (`Fit.declared`). The write and declaration comparisons allow the floor for call-result dispatch.
* `level` gives the two floor components. `nested_components` also covers `loops` for direct nested statements.
* `Fit.lowered_loop` bounds the condition and clause requests of the lowered loop. `Fit.push` bounds the requests in `EntryStatementPush.Asked`.

**Left open here**: `loops` for other requests; other call statements; the self call, checks and binders of
`try`; the flag and `receive` of a send; tuples; `require(c, e(as));` and `revert e(as);`; every strict drop.
**`Solidity.Goals.elabKernelTotal` is not proved here.**
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntryFloorStatement
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.StmtDecreases
open ElabAgree (DispatchNames)
open DispatchReserve (roots)
open EntryTailDispatch
open HoistCallTailDecreases (Requests)
open LoopCodings (most peak most_le peak_le peaks_le)
open TailCodings (Declared)
open TryPushCodings (Conditions Written le_most asked)

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {r : RawStmt → List RawExpr} {g : RawExpr → Nat} {k n : Nat}
  {sc : ElabScope} {s s' t : RawStmt} {i : Call} {e a b : RawExpr} {f : String} {as bs args : List RawExpr}

/-! ## The value, over a list of the calls of a statement -/
/-- The most that `g` gives an expression of `s`, or a call that `r` lists in `s`; `weigh` is the case `roots`. -/
def weighAt (r : RawStmt → List RawExpr) (g : RawExpr → Nat) (s : RawStmt) : Nat := max (peak g s) (most g (s.flatMapDeep r))
/-- What `comp` reads at a request, before the floor. -/
def ask (r : RawStmt → List RawExpr) (g : RawExpr → Nat) : Call → Nat
  | .hoist e => g e
  | .callRet f as .. => entry g f as
  | .stmt s => weighAt r g s
/-- **The component `comp` with the calls of a statement read off by `r`.** -/
def compAt (r : RawStmt → List RawExpr) (G : ElabScope → RawExpr → Nat) (k : Nat) (i : Call) (sc : ElabScope) : Nat :=
  ask r (G sc) i - k
theorem compAt_roots (G : ElabScope → RawExpr → Nat) (k : Nat) : compAt roots G k = comp G k := by
  funext i sc; cases i <;> rfl
/-- The form in which the comparisons are stated: below the floor nothing is compared. -/
theorem compAt_le {G : ElabScope → RawExpr → Nat} {i j : Call} {sc' : ElabScope} :
    compAt r G k i sc' ≤ compAt r G k j sc ↔ ask r (G sc') i ≤ max k (ask r (G sc) j) := by unfold compAt; omega

theorem weighAt_le : weighAt r g s ≤ n ↔ (∀ e ∈ s.exprs, g e ≤ n) ∧ (∀ e ∈ r s, g e ≤ n) ∧
    ∀ b ∈ s.blocks, ∀ t ∈ b, weighAt r g t ≤ n := by
  rw [weighAt, Nat.max_le, peak_le, RawStmt.flatMapDeep_eq]
  simp only [weighAt, Nat.max_le, peaks_le, most_le, List.mem_append, List.mem_flatMap]; grind
theorem peak_weigh : peak g s ≤ weighAt r g s := Nat.le_max_left _ _
theorem own_le (h : e ∈ s.exprs) : g e ≤ weighAt r g s := (weighAt_le.mp (Nat.le_refl _)).1 e h
/-- **Branches, bodies, blocks, `checked` and the clauses of a `try`**: a nested statement costs no more, at any `g` and `r`. -/
theorem nested {b : List RawStmt} (hb : b ∈ s.blocks) (ht : t ∈ b) : weighAt r g t ≤ weighAt r g s :=
  (weighAt_le.mp (Nat.le_refl _)).2.2 b hb t ht

/-- The statements at which a list has nothing: all but calls other than `b.push(…)`, `try`, sends and the error statements. -/
def callless : RawStmt → Bool
  | .call (.field _ "push") _ => true
  | .call .. | .tryCall .. | .send .. | .revertErr .. | .requireErr .. => false
  | _ => true
/-- **What the comparisons use of a measure `g` and a list `r`**, for outputs `R` of the hoister: the landed conditions, that a
function in scope costs at most `k` on names, that an output costs no more than its source, that `r` lists nothing at the
statements marked `callless`, and includes what `roots` lists. A larger list has to meet the last two conditions. -/
structure Fit (R : RawExpr → RawExpr → Prop) (r : RawStmt → List RawExpr) (g : RawExpr → Nat) (k : Nat) (sc : ElabScope) : Prop
    extends Conditions g where
  scope : ∀ f as, Declared sc f → DispatchNames as → g (.call f as) ≤ k
  keep : ∀ e a, R e a → g a ≤ g e
  still : ∀ s, callless s = true → r s = []
  calls : ∀ s, ∀ e ∈ roots s, e ∈ r s

/-- Bound a written expression by what it was made of. -/
local macro "made " F:term : tactic => `(tactic| repeat' first
  | with_reducible assumption
  | exact Nat.zero_le _
  | with_reducible exact Nat.le_refl _
  | (with_reducible refine Conditions.written_le $F (.type _ _) ?_)
  | (with_reducible refine Conditions.written_le $F (.mark _) ?_)
  | (with_reducible refine Conditions.written_le $F (.fixed ?_) ?_; focus decide)
  | with_reducible refine Conditions.node_le $F rfl ?_
  | simp only [RawExpr.parts, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  | refine And.intro ?_ ?_
  | split)

namespace Fit
section Raw
variable (F : Fit R r g k sc)
include F
theorem name (x : String) : g (.name x) ≤ n := by made F.1
theorem leaf (quiet : callless s = true) (blocks : s.blocks = []) (all : ∀ e ∈ s.exprs, g e ≤ n) :
    weighAt r g s ≤ n := weighAt_le.mpr ⟨all, by simp [F.still s quiet], by simp [blocks]⟩
theorem root_le (h : e ∈ roots s) : g e ≤ weighAt r g s := (weighAt_le.mp (Nat.le_refl _)).2.1 e (F.calls s e h)
theorem entry_le (h : g (.call f as) ≤ n) : entry g f as ≤ n := by
  unfold entry; split
  · exact h
  · exact Nat.le_trans (F.part (.call f as)) h
/-- **What hoisting an expression requests costs no more than it.** -/
theorem request (q : Requests C R e i) : ask r g i ≤ g e := by
  have low := TryPushCodings.requests_le F.1 F.keep q
  rcases RaisedStatementOwn.requests_shape q with ⟨_, rfl⟩ | ⟨t, rfl, h⟩
  · exact low
  · rw [ask, weighAt, RaisedStatementOwn.emitted_none (fun s p => F.still s (by cases s <;> first | rfl | cases p)) h]
    exact Nat.max_le.mpr ⟨low, Nat.zero_le _⟩
theorem prepared (h : HoistCallTailDecreases.Prepared R args as) : most g as ≤ most g args := most_le.mpr fun b hb => by
  rcases h b hb with hb | ⟨a, ha, ⟨x, rfl⟩ | h⟩
  · exact le_most hb
  · exact F.name x
  · exact Nat.le_trans (F.keep _ _ h) (le_most ha)
theorem left (h : Left R e (.call f as)) : g (.call f as) ≤ g e := by
  rcases h with ⟨_, h⟩ | ⟨⟨⟩⟩ | ⟨g, args, _, rfl, ⟨⟩, prep, _⟩
  · exact F.keep _ _ h
  · exact F.call _ _ _ (F.prepared prep)
/-- A late copy is free. -/
theorem copy (T : RawTy) (y x : String) : ask r g (.stmt (.declMemory T y (some (.name x)))) ≤ n :=
  F.leaf rfl rfl (List.forall_mem_singleton.mpr (F.name x))
theorem reaches (h : Reaches C R e i) : ask r g i ≤ g e := by
  rcases h with h | ⟨f, args, rfl, ⟨a, ha, h⟩ | ⟨T, y, x, rfl⟩⟩
  · exact F.request h
  · exact Nat.le_trans (F.request h) (F.mem (e := .call f args) ha)
  · exact F.copy ..
theorem fail (h : t = .revert ∨ t = CallArm.panicRevert) : weighAt r g t ≤ n := by
  rcases h with rfl | rfl <;> refine F.leaf rfl rfl ?_
  · nofun
  · refine List.forall_mem_singleton.mpr (F.written_le (.fixed (by decide)) fun a ha => ?_)
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp ha; made F.1
/-- A chain of tests, each before a statement `w g`. -/
theorem chain {w : String → RawStmt} (ht : g a ≤ n) (hf : weighAt r g t ≤ n) (cands : List (String × Nat))
    (hw : ∀ c ∈ cands, weighAt r g (w c.1) ≤ n) :
    weighAt r g (cands.foldr (fun (g, t) rest => .ite (.binop .eqB a (.num t)) [w g] [rest]) t) ≤ n := by
  induction cands with
  | nil => exact hf
  | cons c cs ih =>
    have := ih fun c h => hw c (.tail _ h); have := hw c (.head _)
    have test : g (.binop .eqB a (.num c.2)) ≤ n := by made F.1
    exact weighAt_le.mpr ⟨by simpa [RawStmt.exprs] using test, by simp [F.still (.ite ..) rfl], by simp_all [RawStmt.blocks]⟩
theorem operand {h : RawExpr} {rest : List RawExpr} (q : HoistCallTailDecreases.Callee sc f as h rest)
    (he : e = h ∨ e ∈ rest ∨ ∃ z, e = .name z) : g e ≤ g (.call f as) := by
  rcases q with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> rcases he with rfl | he | ⟨z, rfl⟩ <;>
    first | exact F.name _ | exact F.mem (e := .call _ _) (by simp_all [RawExpr.parts])
/-- **Every request of binding the result of `f(as)`**: its `.callRet`, the captures and the dispatch. -/
theorem called (low : g (.call f as) ≤ n) (floor : k ≤ n) : CallBelow C sc f as fun i => ask r g i ≤ n := by
  refine ⟨fun _ _ => F.entry_le low, fun h rest q T y e s he hs => ?_, fun h rest q tag dst fail ys cands ht _ _ known hf =>
    F.chain (w := fun g => .assign (.name dst) (.call g (ys.map .name))) (Nat.le_trans (F.operand q ht) low)
      (F.fail (by simpa [CallArm.panicRevert] using hf)) cands fun c hc => F.leaf rfl rfl (List.forall_mem_cons.mpr
        ⟨F.name _, List.forall_mem_singleton.mpr (Nat.le_trans (F.scope _ _ (known c hc) (by simp [DispatchNames])) floor)⟩)⟩
  have := Nat.le_trans (F.operand q he) low
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl <;> exact F.leaf rfl rfl (by simp [RawStmt.exprs, this])
/-- **A wrapped push**: the capture of its operand, or a push of one value, `0 ** r` included. -/
theorem pushes {op : BinOp} (h : Pushes op b a t) (hb : g b ≤ n) (ha : g a ≤ n) : weighAt r g t ≤ n := by
  cases h with
  | capture => exact F.leaf rfl rfl (by simpa [RawStmt.exprs] using ha)
  | push v =>
    have arg {v} (h : StmtDecreases.Operand a v) : g v ≤ n := by rcases h with ⟨q, m, rfl⟩ | ⟨y, rfl⟩ <;> made F.1
    refine F.leaf rfl rfl (List.forall_mem_cons.mpr ⟨by made F.1, List.forall_mem_singleton.mpr ?_⟩)
    cases v with
    | same h => exact arg h
    | num | neg | other => made F.1
    | zero h | signed _ h | unsigned _ h => have := arg h; made F.1
end Raw
end Fit

/-! ## The passes, `unchecked` and source loops -/
theorem maps {F : RawExpr → Except String RawExpr} (keep : ∀ a b, F a = .ok b → g b ≤ g a) (run : as.mapM F = .ok bs) :
    most g bs ≤ most g as := by
  induction as generalizing bs with
  | nil => cases run; exact Nat.le_refl _
  | cons a as ih =>
    rw [List.mapM_cons] at run
    obtain ⟨b, hb, run⟩ := bind_ok run; obtain ⟨cs, hs, run⟩ := bind_ok run; cases run
    have := keep a b hb; have := ih hs; simp only [most]; omega

private theorem zipped : ∀ {xs ys : List RawExpr}, xs.length = ys.length → (∀ p ∈ xs.zip ys, g p.1 ≤ g p.2) → most g xs ≤ most g ys
  | [], [], _, _ => Nat.le_refl _
  | x :: xs, y :: ys, len, low => by
    have : g x ≤ g y := low (x, y) (.head _); have := zipped (xs := xs) (ys := ys) (by simpa using len) fun p hp => low p (.tail _ hp)
    simp only [most]; omega
/-- The conditions of `StatementCodings`, for `unchecked`, follow from those of `TryPushCodings`. -/
theorem statements (h : Conditions g) : StatementCodings.Conditions g where
  literal n e := by constructor <;> made h
  part _ _ := h.mem
  rebuilt e e' same low := by
    have len e : (StatementCodings.frame e).parts.length = e.parts.length := by
      cases e <;> simp [StatementCodings.frame, RawExpr.parts]
    have low := zipped (by rw [← len, same, len]) low
    by_cases p : TryPushCodings.plain e' = true
    · exact Nat.le_trans (h.plain e' p) (Nat.le_trans low (h.part e))
    · cases e' <;> first | exact absurd rfl p | skip
      all_goals
        cases e <;> simp only [StatementCodings.frame, reduceCtorEq, RawExpr.call.injEq, RawExpr.named.injEq] at same
        first | (obtain ⟨rfl, rfl, _⟩ := same; exact (h.named _ _ _ _ low).2) | (obtain ⟨rfl, _⟩ := same; exact h.call _ _ _ low)
  named fs f ns args _ := (h.named _ _ _ _ (most_le.mpr fun a ha => by
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha
    cases hl : lookupBy p (ns.zip args) with
    | none => exact h.node_le (e := .num 0) rfl nofun
    | some e => exact le_most (List.of_mem_zip (lookupBy_eq_some_mem hl)).2)).1

/-- The call roots do not rise under a successful unchecked rewrite. -/
theorem roots_keeps (h : Conditions g) : RaisedStatementCore.Keeps g roots := by
  intro s s' run
  refine most_le.mpr fun x hx => ?_
  obtain ⟨f, as, as', mem, rfl, args⟩ :=
    RaisedStatementStructural.roots_rewritten s s' run x hx
  exact Nat.le_trans (h.call f as as' (maps (StatementCodings.uncheck_le (statements h)) args))
    (le_most mem)

namespace Fit
variable (F : Fit R r g k sc) {Γ : ECtx}
include F
/-- **`unchecked { … }`**: no rewritten statement costs more than the block, for a list whose calls the rewrite does not raise. -/
theorem unchecked (keeps : RaisedStatementCore.Keeps g r) {ss body : List RawStmt} (run : uncheckStmts ss = .ok body)
    (ht : t ∈ body) : weighAt r g t ≤ weighAt r g (.unchecked ss) := by
  have sub s (hs : s ∈ ss) := Nat.max_le.mp (nested (g := g) (r := r) (s := .unchecked ss) (.head _) hs)
  exact Nat.max_le.mpr ⟨Nat.le_trans (peaks_le.mp (StatementCodings.uncheckStmts_peaks (statements F.1) ss body run) t ht)
    (peaks_le.mpr fun s hs => (sub s hs).1), RaisedStatementCore.uncheck_deep keeps ss body run (fun s hs => (sub s hs).2) t ht⟩
/-- **A source loop**: no statement that it is lowered to costs more, for a list to which lowering adds no call. -/
theorem loop [FreshNames] {ss : List RawStmt} (prep : LoopPrepared C sc Γ s s') (low : Lowers sc s' ss) (ht : t ∈ ss)
    (adds : ∀ e ∈ t.flatMapDeep r, e ∈ s.flatMapDeep r) : weighAt r g t ≤ weighAt r g s := by
  refine Nat.max_le.mpr ⟨Nat.le_trans (LoopCodings.lowers_peak ?_ low t ht) (Nat.le_trans (PassCodings.loopPrepared_kept F.1 prep).peak
    (Nat.le_max_left _ _)), most_le.mpr fun e he => Nat.le_trans (le_most (adds e he)) (Nat.le_max_right _ _)⟩
  constructor <;> intros <;> (try refine Nat.le_zero.mp ?_) <;> made F.1
omit F in
/-- Lowering adds no call for an `EntryErrorLoops.Reader`. -/
theorem reader_adds [FreshNames] {ss : List RawStmt} (reader : EntryErrorLoops.Reader r)
    (source : sourceLoop s = true) (prep : LoopPrepared C sc Γ s s') (low : Lowers sc s' ss)
    (ht : t ∈ ss) : ∀ e ∈ t.flatMapDeep r, e ∈ s.flatMapDeep r := fun e he =>
  EntryErrorLoops.prepared_calls reader source prep ▸ EntryErrorLoops.lowers_calls reader low t ht e he
omit F in
theorem roots_adds [FreshNames] {ss : List RawStmt} (source : sourceLoop s = true)
    (prep : LoopPrepared C sc Γ s s') (low : Lowers sc s' ss) (ht : t ∈ ss) :
    ∀ e ∈ t.flatMapDeep roots, e ∈ s.flatMapDeep roots :=
  reader_adds EntryErrorLoops.readers.2.1 source prep low ht
end Fit


/-! ## The families of requests -/
namespace Fit
variable [FreshNames] (F : Fit R r g k sc) {Γ : ECtx}
include F
/-- **An expression that the passes leave** costs no more than the source statement. -/
theorem passed (prep : Prepared C sc Γ s s') (he : e ∈ s'.exprs) : g e ≤ weighAt r g s :=
  Nat.le_trans (le_most he) (Nat.le_trans (TryPushCodings.prepared_le F.1 prep) (most_le.mpr fun _ => own_le))
/-- **Every request of such an expression**: the hoist routes, `transfer`, the operands of a compound assignment, a send and a `try`. -/
theorem own (prep : Prepared C sc Γ s s') (he : e ∈ s'.exprs) (q : Requests C R e i) : ask r g i ≤ weighAt r g s :=
  Nat.le_trans (F.request q) (F.passed prep he)
/-- What the narrowing of one node returns costs no more than the node. -/
theorem narrowed {unc : Bool} (e : RawExpr) : ElabNarrowBounds.Obs (narrowWrapNode C unc Γ e) (g · ≤ g e) := by
  unfold narrowWrapNode; dsimp only
  repeat' first
    | cases ‹RawExpr.binop _ _ _ = .binop .shl _ _›
    | with_reducible exact ElabNarrowBounds.obs_pure (Nat.le_refl _)
    | (with_reducible refine ElabNarrowBounds.obs_pure ?_
       refine Nat.le_trans ?_ (F.part _); simp only [RawExpr.parts, most]; made F.1 <;> omega
       done)
    | (intro _ run; cases run; done)
    | rw [pure_bind]
    | with_reducible refine iteInduction (motive := (ElabNarrowBounds.Obs · _)) (fun _ => ?_) fun _ => ?_
    | with_reducible refine ElabNarrowBounds.obs_any fun _ => ?_
    | split

omit F in
/-- **`revert m;` and `require(c, m);`**, and every hoist of an own expression, at a measure in each scope that does not read `top`. -/
theorem own_sites {G : ElabScope → RawExpr → Nat} (F : ∀ sc, Fit R r (G sc) k sc) (top : ∀ sc, G {sc with top := false} = G sc)
    (S : RawStmt → Prop) : StatementOwnNested.Sites C R S fun i sc s parent => ask r (G sc) i ≤ weighAt r (G parent) s where
  own _ _ _ sc _ prep e he _ a ha := (F sc).own prep he
    (ReceiverPushDecreases.requests_mem e a ha)
  hoistOwn _ _ _ sc _ _ prep _ he _ q := (F sc).own prep he q
  message _ _ sc := by rw [top]; exact (F sc).leaf rfl rfl nofun
  reason _ _ _ _ _ sc prep _ := by rw [top]; exact (F sc).leaf rfl rfl (List.forall_mem_singleton.mpr ((F sc).passed prep (.tail _ (.head _))))
  data w hw _ _ _ _ _ sc _ prep out := (F sc).leaf rfl rfl (List.forall_mem_singleton.mpr (Nat.le_trans ((F sc).keep _ _ out)
    ((F sc).passed prep (by rcases hw with rfl | rfl <;> exact .head _))))
  held _ _ _ _ _ _ _ sc _ prep out := (F sc).leaf rfl rfl (List.forall_mem_singleton.mpr
    (Nat.le_trans ((F sc).keep _ _ out) ((F sc).passed prep (.tail _ (.head _)))))
  read _ _ x sc _ := by rw [top]; exact (F sc).leaf rfl rfl (List.forall_mem_singleton.mpr ((F sc).name x))

/-- **Initializations, assignments, their updates, and wrapped pushes**, `b.push() **= r;` included. -/
theorem writes (h : RaisedStatementWrites.Site C R sc s i) : ask r g i ≤ max k (weighAt r g s) := by
  have up {m n : Nat} (h : m ≤ n) : m ≤ max k n := Nat.le_trans h (Nat.le_max_right _ _)
  cases h with
  | declLow prep h => exact up (Nat.le_trans (F.reaches h) (F.passed prep (.head _)))
  | declCalled res w prep left => exact up (F.entry_le (Nat.le_trans (F.left left) (F.passed prep (.head _))))
  | assignLow prep h =>
    exact up (h.elim (F.own prep (.head _)) fun h => Nat.le_trans (F.reaches h) (F.passed prep (.tail _ (.head _))))
  | assignCalled prep left h =>
    exact h _ (F.called (up (Nat.le_trans (F.left left) (F.passed prep (.tail _ (.head _))))) (Nat.le_max_left _ _))
  | operand _ prep h => exact up (h.elim (F.own prep (.head _)) (F.own prep (.tail _ (.head _))))
  | @rewritten Γ Γ' op l₀ v₀ l v l₂ v₂ e _ _ prep hl hr run _ =>
    have left := Nat.le_trans (F.keep _ _ hl) (F.passed prep (.head _))
    have right : g v₂ ≤ weighAt r g (.opAssign op l₀ v₀) := by
      rcases hr with ⟨x, rfl⟩ | hr
      · exact F.name x
      · exact Nat.le_trans (F.keep _ _ hr) (F.passed prep (.tail _ (.head _)))
    exact up (F.leaf rfl rfl (List.forall_mem_cons.mpr ⟨left, List.forall_mem_singleton.mpr
      (Nat.le_trans (F.narrowed _ _ run) (by made F.1))⟩))
  | push _ prep h | step _ prep h =>
    have own {e} (he) := Nat.le_trans ((peak_le.mp (PassCodings.loopPrepared_kept F.1 prep).peak).1 e he) (peak_weigh (r := r))
    exact up (F.pushes h (own (.head _)) (by first | exact own (.tail _ (.head _)) | made F.1))

/-- **A prepared initializer in memory.** -/
theorem initializer (h : RaisedStatementInit.InitializerRequest C R sc a i) : ask r g i ≤ max k (g a) := by
  have up {m n : Nat} (h : m ≤ n) : m ≤ max k n := Nat.le_trans h (Nat.le_max_right _ _)
  cases h with
  | hoist reach q =>
    refine up (Nat.le_trans (F.request q) ?_)
    unfold StatementSliceBaseGeneralOrder.initializerHoist at reach
    repeat' split at reach
    all_goals first | exact Nat.le_refl _ | (cases reach; first | done | exact Nat.le_refl _ | exact F.mem (.head _))
  | argument eq _ ha q => subst eq; exact up (Nat.le_trans (F.request q) (F.mem (e := .call _ _) ha))
  | lateCopy => exact F.copy ..
  | called left asked =>
    have B := F.called (C := C) (up (F.left left)) (Nat.le_max_left k _)
    exact asked (ask r g · ≤ _) ⟨fun res w _ _ => B.result res w, B.capture, B.tree⟩
/-- **`T memory x = e;`**, the slice base, and `T storage x = e;`. -/
theorem declared {T : RawTy} {x : String} :
    (RaisedStatementInit.MemoryRequest C R T x e sc i → ask r g i ≤ max k (weighAt r g (.declMemory T x (some e)))) ∧
    (RaisedStatementInit.SliceBaseRequest C R x e sc i →
      ask r g i ≤ max k (weighAt r g (.declMemory (.named "#sliceBase") x (some e)))) ∧
    (RaisedStatementInit.StorageRequest C R T x e sc i → ask r g i ≤ weighAt r g (.declStorage T x (some e))) := by
  refine ⟨fun ⟨Γ, a, prep, q⟩ => ?_, fun h => ?_, fun h => ?_⟩
  · have := F.initializer q; have := F.passed prep (.head _); omega
  · cases h with
    | base q => have := F.request q; have := own_le (r := r) (g := g) (s := .declMemory (.named "#sliceBase") x (some e)) (.head _); omega
    | @declared Γ b E a _ path out typed prep q =>
      have := F.initializer q; have := F.passed prep (.head _); have := F.keep _ _ out
      have : weighAt r g (.declMemory (.array (rawTyW (exprShape C Γ b) E "[]")) x (some b)) ≤ g b :=
        F.leaf rfl rfl (by simp [RawStmt.exprs])
      have := own_le (r := r) (g := g) (s := .declMemory (.named "#sliceBase") x (some e)) (.head _); omega
  · cases h with
    | whole prep _ q => exact F.own prep (.head _) q
    | argument prep _ ha q => exact Nat.le_trans (F.request q) (Nat.le_trans (F.mem (e := .call _ _) ha) (F.passed prep (.head _)))
    | lateCopy => exact F.copy ..
    | result prep call typed shape =>
      refine F.entry_le (Nat.le_trans ?_ (F.passed prep (.head _)))
      cases call with
      | ordinary _ out => exact F.keep _ _ out
      | retained _ _ prepared len => exact F.call _ _ _ (F.prepared prepared)
end Fit

/-- The condition and the clauses that a loop hoists cost at most its expressions, at any measure where `&&` costs no more than its operands,
`true` nothing and a tuple as much as each part. -/
private theorem clauses_le (and : ∀ {a b n}, g a ≤ n → g b ≤ n → g (.binop .and a b) ≤ n) (yes : ∀ n, g (.bool true) ≤ n)
    (part : ∀ ds, ∀ d ∈ ds, g d ≤ g (.tuple ds)) {l : RawLoopSpec} (low : ∀ e ∈ l.exprs ++ [b], g e ≤ n) : ∀ e ∈ loopHoists l b, g e ≤ n := by
  have all (es : List RawExpr) (z) (hz : g z ≤ n) (h : ∀ e ∈ es, g e ≤ n) : g (RawExpr.andAll es z) ≤ n := by
    induction es with
    | nil => exact hz
    | cons e es ih => exact and (h e (.head _)) (ih fun e he => h e (.tail _ he))
  have clauses (inv : List RawExpr) (hi : ∀ i ∈ inv, i ∈ l.inv ∨ i = .bool true) : ∀ e ∈ clauseHoists { l with inv }, g e ≤ n := by
    have inn (i) (h : i ∈ inv) : g i ≤ n := by
      rcases hi i h with h | rfl
      · exact low _ (by simp [RawLoopSpec.exprs, h])
      · exact yes n
    intro e he
    simp only [clauseHoists, List.mem_append] at he
    rcases he with he | he | he
    · cases inv with
      | nil => cases he
      | cons i is =>
        cases List.mem_singleton.mp he
        refine all _ _ (inn _ ?_) fun e he => inn e (List.dropLast_subset _ he)
        rw [List.getLast?_eq_getLast (List.cons_ne_nil i is)]; exact List.getLast_mem _
    · split at he
      · rename_i ds dec
        exact Nat.le_trans (part ds e he) (low (.tuple ds) (by simp [RawLoopSpec.exprs, dec]))
      · exact low _ (by simp only [RawLoopSpec.exprs, List.mem_append]; exact .inl (.inr he))
    · exact low _ (by simp only [RawLoopSpec.exprs, List.mem_append]; exact .inl (.inl (.inr he)))
  intro e he
  simp only [loopHoists, List.mem_cons] at he
  rcases he with rfl | he
  · exact low _ (by simp)
  · unfold loopNormal at he; split at he
    · exact clauses [.bool true] (by simp) e he
    · exact clauses l.inv (fun _ => .inl) e he

namespace Fit
variable [FreshNames] (F : Fit R r g k sc) {Γ : ECtx}
include F
/-- **Every hoist of a lowered loop**: its condition and its clauses. -/
theorem lowered_loop {l l' : RawLoopSpec} {ss : List RawStmt} (prep : Prepared C sc Γ (.loop l a ss) (.loop l' b ss))
    (he : e ∈ loopHoists l' b) (q : Requests C R e i) : ask r g i ≤ weighAt r g (.loop l a ss) :=
  Nat.le_trans (F.request q) (clauses_le (fun ha hb => by made F.1) (fun _ => by made F.1) (fun _ _ => F.mem (e := .tuple _))
    (fun _ h => F.passed prep h) e he)

/-- **A push and a pop** `b.m(args)`, on any receiver. -/
theorem push {m : String} (h : EntryStatementPush.Asked C R m b args sc i) : ask r g i ≤ weighAt r g (.call (.field b m) args) := by
  have callee {Γ a as} (prep : Prepared C sc Γ (EntryStatementPush.own m b args) (EntryStatementPush.own m a as)) :
      g a ≤ weighAt r g (.call (.field b m) args) := Nat.le_trans (F.mem (e := .field a m) (.head _)) (F.passed prep (.head _))
  cases h with
  | copy | late => exact F.copy ..
  | getterArgument prep he q => exact Nat.le_trans (F.request q) (Nat.le_trans (F.mem (e := .call _ _) he) (callee prep))
  | ordinary prep _ he q =>
    rcases List.mem_cons.mp he with rfl | he
    · exact Nat.le_trans (F.request q) (callee prep)
    · exact F.own prep (.tail _ he) q
  | getter prep _ _ h => exact F.entry_le (Nat.le_trans (F.call _ _ _ (F.prepared h)) (callee prep))
  | hoistedGetter prep _ _ h => exact F.entry_le (Nat.le_trans (F.keep _ _ h) (callee prep))
  | argument prep _ q => exact F.own prep (.tail _ (.head _)) q
  | hoistedArgument prep _ _ _ h q => exact Nat.le_trans (F.request q) (Nat.le_trans (F.keep _ _ h) (F.passed prep (.tail _ (.head _))))
end Fit

/-! ## The two components with a floor -/
/-- **`leading` with the calls of a statement read off by `r`**; `leading` is the case `roots` (`compAt_roots`). -/
noncomputable abbrev leadingAt (r : RawStmt → List RawExpr) : Call → ElabScope → Nat := compAt r (fun sc => due (fun _ => False) (coders sc)) 1
/-- The same for `calls`. -/
noncomputable abbrev callsAt (r : RawStmt → List RawExpr) : Call → ElabScope → Nat := compAt r (fun sc => due (Spared sc)
  (DispatchReserve.charge (· = callValueName) 3 (SlicePayment.sliced LoopPayment.hoistWeights.call))) 1
/-- **What a list has to meet**: it lists nothing at the statements of `callless`, and all that `roots` does. -/
structure Lists (r : RawStmt → List RawExpr) : Prop where
  still : ∀ s, callless s = true → r s = []
  calls : ∀ s, ∀ e ∈ roots s, e ∈ r s
theorem roots_lists : Lists roots where
  still s h := by
    cases s <;> first | rfl | (cases h; done) | skip
    rename_i e as
    obtain ⟨b, rfl⟩ : ∃ b, e = .field b "push" := by unfold callless at h; split at h <;> simp_all
    cases b <;> simp [roots, builtinMember]
  calls _ _ h := h
/-- **`Fit` at both components**, for outputs without effects, as those of the measured knot are (`EntryTailDispatch.Kept`). -/
theorem fits (L : Lists r) (calm : ∀ e a, R e a → a.hasIncDec = false) (sc : ElabScope) :
    Fit R r (due (fun _ => False) (coders sc)) 1 sc ∧ Fit R r (due (Spared sc)
      (DispatchReserve.charge (· = callValueName) 3 (SlicePayment.sliced LoopPayment.hoistWeights.call))) 1 sc := by
  have fit {g} (K : Covers g 1 sc) : Fit R r g 1 sc :=
    { K.toConditions with
      scope := K.scope, still := L.still, calls := L.calls
      keep := fun e a h => Nat.le_trans (silent K.toConditions a (calm e a h)) (Nat.zero_le _) }
  exact ⟨fit leading_covers, fit calls_covers⟩
/-- Both measures read the names in scope alone. -/
theorem measure_names {sc' : ElabScope} (names : ∀ f, sc'.funs.any (·.1 == f) = sc.funs.any (·.1 == f)) :
    coders sc' = coders sc ∧ Spared sc' = Spared sc := by
  have all f : sc'.funs.all (·.1 != f) = sc.funs.all (·.1 != f) := by
    have := names f; simp only [List.any_eq_not_all_not, Bool.not_inj_iff] at this; simpa [bne] using this
  have : LeadingCount.lead sc' = LeadingCount.lead sc := funext fun f => by
    simp only [LeadingCount.lead, LeadingCount.counted, show CallCodings.coding sc' = CallCodings.coding sc from
      funext fun f => by simp only [CallCodings.coding, all]]
  exact ⟨by simp only [EntryTailDispatch.coders, this, Declared, names], funext fun f => by simp only [Spared, Declared, names]⟩
/-- **From a comparison at any `Fit` to both components**, at every reader `sc'` with the names of `sc`, such as one that differs in `top`,
`unchecked` or `overflow`. -/
theorem level {sc' : ElabScope} (L : Lists r) (calm : ∀ e a, R e a → a.hasIncDec = false)
    (names : ∀ f, sc'.funs.any (·.1 == f) = sc.funs.any (·.1 == f))
    (low : ∀ g, Fit R r g 1 sc → ask r g i ≤ max 1 (weighAt r g s)) :
    leadingAt r i sc' ≤ leadingAt r (.stmt s) sc ∧ callsAt r i sc' ≤ callsAt r (.stmt s) sc := by
  have ⟨F, H⟩ := fits L calm sc; have ⟨c, d⟩ := measure_names names
  simp only [compAt_le, c, d]; exact ⟨low _ F, low _ H⟩
/-- The three components at a statement in a block of its parent. -/
theorem nested_components {b : List RawStmt} {sc' : ElabScope}
    (names : ∀ f, sc'.funs.any (·.1 == f) = sc.funs.any (·.1 == f))
    (hb : b ∈ s.blocks) (ht : t ∈ b) :
    leadingAt r (.stmt t) sc' ≤ leadingAt r (.stmt s) sc ∧
    callsAt r (.stmt t) sc' ≤ callsAt r (.stmt s) sc ∧
    loops (.stmt t) sc' ≤ loops (.stmt s) sc := by
  obtain ⟨c, d⟩ := measure_names names
  refine ⟨?_, ?_, StatementLexLift.stays_nat_iff.mp
    (LoopPaymentCharges.nested_stays hb ht)⟩
  · simp only [leadingAt, compAt_le, c, ask]
    exact Nat.le_trans (nested hb ht) (Nat.le_max_right _ _)
  · simp only [callsAt, compAt_le, d, ask]
    exact Nat.le_trans (nested hb ht) (Nat.le_max_right _ _)

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryFloorStatement.Fit.unchecked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Fit.unchecked
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryFloorStatement.roots_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms roots_keeps
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryFloorStatement.Fit.loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Fit.loop
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryFloorStatement.Fit.own_sites' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Fit.own_sites
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryFloorStatement.Fit.writes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Fit.writes
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryFloorStatement.Fit.declared' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Fit.declared
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryFloorStatement.level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms level
end Solidity.ElabKnotLaws.RankClosed.EntryFloorStatement
