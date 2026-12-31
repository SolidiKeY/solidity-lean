import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryStatementCalls
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryStatementPush
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryStatementValue
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryTailDispatch
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedStatementCore
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedStatementErrors
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedStatementInit
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedStatementOwn
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedStatementTuples
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedStatementWrites
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementAbiDecodeTuples
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementLoopLowerReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementLoopPrepareReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementSliceTuplesGeneralOrder
import Solidity.Correctness.Elab.KnotStable.RankClosed.TryPushPaymentCharges
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.ValueCall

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
  (`Fit.loop`, `Fit.roots_adds`); the requests of every expression that the passes leave, so the hoists of the statement itself, `transfer`,
  and the operands of compound assignments, sends and `try` (`Fit.own`); `revert m;` and `require(c, m);` (`Fit.own_sites`, a `Fit` in each scope);
  initializations, assignments, their updates and wrapped pushes (`Fit.writes`); memory and storage declarations and the slice base
  (`Fit.declared`). The result of a call and its dispatch need the floor, all others are plain `≤`.
* **At the components**: `level` turns such a comparison into one at `leading` and one at `calls`.
* **More families**, at any `Fit`: `push` and `pop` (`Fit.push`), calls of a name (`Fit.named_le`), of any other callee
  (`Fit.computed_low`), `try` with its self call, checks and binders (`Fit.try_le`), sends (`Fit.send_le`), tuples that do not decode
  (`Fit.tuple_le`), tuples that decode `abi.decode(…)` and the resumed tuple of a slice (`Fit.decodes`, `Fit.resumes`, each with one
  premise on the decoders). `Asks` lists the requests but the decoding ones and those of the error statements. `Asks.low` compares them for
  any list that `unchecked` and the loops do not raise, and `Asks.stays` gives `leading` and `calls`. `decode_stays` gives them where a
  tuple decodes, if no function in scope is named `abi.decode`, and `sites_stay` at `revert m;` and `require(c, m);`. The flag that a send
  declares must be a name there: the grammar writes one, but `StatementClosed.Own.sendWrite` and `.sendNested` ask it of no flag.
* **Where a component rises** with the list `roots`. `reason_rises`: `leading`, at `require(c, string.concat(a, b));`, to the hoist of its
  reason; production asks for it (a `#guard`, a run and no proof). `encoder_rises`: `loops`, at `revert f(x);` on names, to any statement
  with a source loop, while `leading` and `calls` do not drop; production asks for one (the `#guard` of `EntryStatementValue`).
  `flag_rises`: `leading`, at a send that declares a flag which is no name. That production makes that request is not established. The
  repair is the premise of `Asks.flag`, so the two fields of `StatementClosed.Own` above must take it, or a list must charge the flag.
* **The repair of the error statements** is additive: `charged` lists the call of the error around calls of `#callValue`, as `errorRoots`
  of `EntryStatementValue` does for the entry scheme, with two at `revert` and four at `require` where that has one and two: enough for
  `Steep`, a drop at `calls`. Then `leading` rises at none of their requests and `calls` drops at each (`errors_drop`), whatever `loops`
  does, and the premises of both landed families hold (`errors_bounds`), if the outputs of the knot are in the relation `R` and have no
  effect. No request of the call tail changes its value (`charged_tail`), so `comp_stays` holds as it stands. `charged` meets `Lists` and
  `unchecked` does not raise it (`charged_keeps`).
* **`loops`** rises at no request of `Asks` but those of `b.push() **= r;` (`Asks.loops_stays`), if hoisting adds no `**`. There it does
  rise (`RaisedStatementWrites.push_power_rises`); neither Solidity nor `Syntax/Grammar.lean` has `**=`, but a raw statement can be built.
  `RaisedStatementOwn.cost_sites` is the landed bound of the same measure at `revert m;` and `require(c, m);`.

**Left open here**: for the list `charged`, that lowering a source loop adds no call, the premise `adds` of `Asks.low`; `loops` where a
tuple decodes; the statements that open the view of a slice, at every component; every strict drop but
`errors_drop` and the landed one of a lowered loop (`StatementLoopLowerReserve.lowers_payment`), so a drop where all three components tie is
left to a later one. That production makes no request of a statement but the listed ones is not proved here.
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
statements that are written, and lists what `roots` does. A larger list has to meet the last two. -/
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

/-- What a rewrite keeps of a callee: its name, its member, and the name whose member it is. -/
private def Alike : RawExpr → RawExpr → Prop
  | .name x, b => b = .name x
  | .field a m, b => ∃ a', b = .field a' m ∧ ∀ x, a = .name x ↔ a' = .name x
  | _, b => (∀ x, b ≠ .name x) ∧ ∀ a m, b ≠ .field a m
private theorem alike_refl (a : RawExpr) : Alike a a := by cases a <;> simp [Alike]
private theorem alike_name (h : Alike a b) (x : String) : a = .name x ↔ b = .name x := by
  cases a <;> simp only [Alike] at h
  case name y => subst h; simp
  case field => obtain ⟨_, rfl, _⟩ := h; simp
  all_goals exact ⟨nofun, fun e => absurd e (h.1 x)⟩
private theorem alike_fuel {F : RawExpr → Except String RawExpr} (node : ∀ a b, F a = .ok b → Alike a b ∧ ∀ c m, a = .field c m → b = a) :
    ∀ n a b, a.mapMFuel F n = .ok b → Alike a b := by
  intro n; induction n with
  | zero => intro a b run; cases run
  | succ n ih =>
    intro a b run
    rw [RawExpr.mapMFuel_succ] at run
    obtain ⟨mid, hm, run⟩ := bind_ok run
    obtain ⟨like, same⟩ := node a mid hm
    cases a
    case name x => cases like; cases run; rfl
    case field c m =>
      cases same _ _ rfl; obtain ⟨c', hc, run⟩ := bind_ok run; cases run
      exact ⟨c', rfl, alike_name (ih _ _ hc)⟩
    all_goals
      cases mid <;> first | exact absurd rfl (like.1 _) | exact absurd rfl (like.2 _ _) | skip
      all_goals
        (try dsimp only at run)
        (repeat' (obtain ⟨_, _, next⟩ := bind_ok run; clear run; have run := next; clear next))
        cases run; exact ⟨nofun, nofun⟩
private theorem alike_uncheck (run : a.uncheck = .ok b) : Alike a b := by
  refine alike_fuel (fun a b run => ?_) _ a b run
  obtain ⟨mid, hm, next⟩ := bind_ok run; clear run
  rcases ElabHoist.foldConst_same_or_lit a mid hm with rfl | lit
  · cases mid <;> cases next <;> simp [Alike]
  · cases a
    case name | field => cases hm; cases lit
    all_goals cases mid <;> first | (cases lit; done) | (cases next; simp [Alike])
private theorem alike_order {fs : List (Name × FunDecl)} (run : a.orderNamed fs = .ok b) : Alike a b := by
  refine alike_fuel (fun a b run => ?_) _ a b run
  cases a <;> dsimp only at run
  case call | named =>
    refine ⟨?_, nofun⟩
    repeat' first | (cases run; done) | (cases run; exact ⟨nofun, nofun⟩) | split at run | obtain ⟨_, _, run⟩ := bind_ok run
  all_goals cases run; exact ⟨alike_refl _, fun _ _ _ => rfl⟩
/-- **The call that a call statement makes** costs no more after such a rewrite. -/
private theorem alike_roots (h : Conditions g) (like : Alike a b) (callee : g b ≤ g a) (low : most g bs ≤ most g as) :
    most g (roots (.call b bs)) ≤ most g (roots (.call a as)) := by
  have same f : g (.call f bs) ≤ g (.call f as) := h.call _ _ _ low
  have whole : g (.call callValueName (b :: bs)) ≤ g (.call callValueName (a :: as)) := h.call _ _ _ (by simp only [most]; omega)
  cases a <;> simp only [Alike] at like
  case name x => subst like; simpa [roots, most] using same x
  case field a m =>
    obtain ⟨b, rfl, names⟩ := like
    by_cases n : ∃ x, a = .name x
    · obtain ⟨x, rfl⟩ := n; cases (names x).mp rfl
      simp only [roots]; repeat' split
      all_goals simp [most, same, whole]
    · have shape {e : RawExpr} {xs} (no : ∀ x, e ≠ .name x) : roots (.call (.field e m) xs) =
          if ["push", "pop", "transfer"].contains m then [] else [.call callValueName (.field e m :: xs)] := by
        cases e <;> first | exact absurd rfl (no _) | rfl
      rw [shape fun x e => n ⟨x, e⟩, shape fun x e => n ⟨x, (names x).mpr e⟩]; split <;> simp [most, whole]
  all_goals
    have : roots (.call b bs) = [.call callValueName (b :: bs)] := by
      cases b <;> first | exact absurd rfl (like.1 _) | exact absurd rfl (like.2 _ _) | rfl
    rw [this]; simpa [roots, most] using whole
attribute [local irreducible] RawExpr.uncheck in
/-- `rewrite` holds at `roots`. -/
theorem roots_keeps (h : Conditions g) : RaisedStatementCore.Keeps g roots := by
  intro s s' run
  have low := StatementCodings.uncheck_le (statements h)
  cases s
  case call e as =>
    rw [uncheckStmts.eq_def] at run
    simp only [RawStmt.mapExprsM, bind_assoc, pure_bind] at run
    obtain ⟨_, he, run⟩ := bind_ok run; obtain ⟨_, ha, run⟩ := bind_ok run
    obtain ⟨_, _, run⟩ := bind_ok run; cases run
    exact alike_roots h (alike_uncheck he) (low _ _ he) (maps low ha)
  all_goals
    try cases ‹OFMode›
    all_goals
      rw [uncheckStmts.eq_def] at run
      simp only [RawStmt.mapExprsM, bind_assoc, pure_bind] at run
      first
        | (cases run; done)
        | (repeat' (obtain ⟨_, _, next⟩ := bind_ok run; clear run; have run := next; clear next)
           cases run; exact Nat.zero_le _)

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
/-- `adds` holds at `roots`. -/
theorem roots_adds [FreshNames] {ss : List RawStmt} (source : sourceLoop s = true) (prep : LoopPrepared C sc Γ s s') (low : Lowers sc s' ss)
    (ht : t ∈ ss) : ∀ e ∈ t.flatMapDeep roots, e ∈ s.flatMapDeep roots := fun e he =>
  StatementLoopPrepareReserve.roots_prepared source prep ▸ StatementLoopLowerReserve.lowers_roots low t ht e he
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

/-! ### Call statements -/
section Calls
open StatementNamedCallGeneralOrder StatementComputedCallGeneralOrder
/-- The passes after the entry, on a list. -/
private theorem rest_args {xs ys zs : List RawExpr} (hy : xs.mapM (bytesPure C Γ) = .ok ys)
    (hz : ys.mapM (narrowPure C sc.unchecked Γ) = .ok zs) : most g zs ≤ most g xs :=
  Nat.le_trans (maps (TryPushCodings.narrowPure_le F.1) hz) (maps (TryPushCodings.bytesPure_le F.1) hy)
/-- **The call `f(as)`** that the passes make of `f(args);`, and a discarded built-in, cost no more than the statement. -/
theorem named_low : (∀ as, NamedPrepared C sc Γ f args as → g (.call f as) ≤ weighAt r g (.call (.name f) args)) ∧
    ∀ e, DiscardPrepared C sc Γ f args e → g e ≤ weighAt r g (.call (.name f) args) := by
  have fn := TryPushCodings.fnPure_le (C := C) (Γ := Γ) F.1
  have start {bs} (h : args.mapM (RawExpr.orderNamed sc.funs) = .ok bs) : g (.call f bs) ≤ weighAt r g (.call (.name f) args) :=
    Nat.le_trans (F.call _ _ _ (maps (TryPushCodings.orderNamed_le F.1 _) h)) (F.root_le (.head _))
  constructor
  · rintro as ⟨ordered, typed, widened, _, h₁, h₂, h₃, h₄⟩
    refine Nat.le_trans (F.call _ _ _ (F.rest_args h₃ h₄)) (Nat.le_trans ?_ (start h₁))
    unfold fnArgs at h₂; split at h₂
    · obtain rfl := eq_of_beq ‹_›; obtain ⟨v, hv, h₂⟩ := bind_ok h₂; obtain ⟨xs, rfl⟩ := EntryStatementCalls.fnPure_value hv
      cases h₂; exact fn _ _ hv
    · exact F.call _ _ _ (maps fn h₂)
  · rintro e ⟨_, _, _, _, h₁, h₂, h₃, h₄⟩
    exact Nat.le_trans (TryPushCodings.narrowPure_le F.1 _ _ h₄) (Nat.le_trans (TryPushCodings.bytesPure_le F.1 _ _ h₃)
      (Nat.le_trans (fn _ _ h₂) (start h₁)))
/-- **`f(args);`**. -/
theorem named_le (h : EntryStatementCalls.NamedSite C R f args sc Γ i) : ask r g i ≤ weighAt r g (.call (.name f) args) := by
  have ⟨low, discard⟩ := F.named_low (C := C) (Γ := Γ) (f := f) (args := args)
  cases h with
  | discard prep q => exact Nat.le_trans (F.request q) (discard _ prep)
  | builtin prep _ _ q => exact Nat.le_trans (F.request q) (low _ prep)
  | modular prep _ _ _ q =>
    refine Nat.le_trans (F.request q) (Nat.le_trans ?_ (low _ prep))
    exact F.node_le rfl fun a ha => F.mem (e := .call _ _) ha
  | argument prep _ ha q => exact Nat.le_trans (F.request q) (Nat.le_trans (F.mem (e := .call _ _) ha) (low _ prep))
  | lateCopy => exact F.copy ..
  | callRet prep _ _ q => exact F.entry_le (Nat.le_trans (F.call _ _ _ (F.prepared q)) (low _ prep))

omit F [FreshNames] in
/-- What the entry makes of a call statement is a call that the statement makes. -/
private theorem entry_roots (e : RawExpr) (as : List RawExpr) :
    (∀ es, entryValue (entryBuiltin C (.call e as)) = .eval es → ∀ a ∈ es, a ∈ roots (.call e as)) ∧
    ∀ f xs, entryValue (entryBuiltin C (.call e as)) = .call (.name f) xs → .call f xs ∈ roots (.call e as) := by
  cases e with
  | name f => simp only [entryBuiltin]; split <;> simp only [entryValue] <;> refine ⟨?_, ?_⟩ <;> rintro _ <;> simp_all [roots]
  | field b m =>
    cases b with
    | name x =>
      by_cases h : builtinMember x m = true
      · simp [entryBuiltin, entryValue, roots, h]
      · simp only [entryBuiltin, entryValue, roots, h]; constructor <;> simp <;> split <;> simp_all
    | _ => simp only [entryBuiltin, entryValue, roots]; constructor <;> split <;> simp_all
  | _ => simp [entryBuiltin, entryValue, roots]
/-- **`e(args);`**: a discarded built-in, and the call of `#callValue`, cost no more than the statement. -/
theorem computed_low : (∀ es es', PreparedCall C sc Γ (.call e args) (.eval es) (.eval es') → ∀ a ∈ es', g a ≤ weighAt r g (.call e args)) ∧
    ∀ as as', PreparedCall C sc Γ (.call e args) (.call (.name callValueName) as) (.call (.name callValueName) as') →
      g (.call callValueName as') ≤ weighAt r g (.call e args) := by
  have fn := TryPushCodings.fnPure_le (C := C) (Γ := Γ) F.1
  have order := TryPushCodings.orderNamed_le F.1 sc.funs
  constructor <;> rintro as as' ⟨_, _, _, _, _, _, h₁, path, h₂, h₃, h₄⟩ <;>
    obtain ⟨e', he, h₁⟩ := bind_ok h₁ <;> obtain ⟨args', ha, h₁⟩ := bind_ok h₁ <;> cases h₁ <;>
    have low := most_le.mp (Nat.le_trans (alike_roots F.1 (alike_order he) (order _ _ he) (maps order ha)) (most_le.mpr fun _ => F.root_le))
  · obtain ⟨h₂, _⟩ := lift_ok (sc := sc) h₂
    obtain ⟨_, k₂, eq⟩ := bind_ok h₂; cases eq; obtain ⟨_, h₃, eq⟩ := bind_ok h₃; cases eq
    obtain ⟨_, k₃, eq⟩ := bind_ok h₃; cases eq; obtain ⟨_, k₄, eq⟩ := bind_ok h₄; cases eq
    exact most_le.mp (Nat.le_trans (F.rest_args k₃ k₄) (Nat.le_trans (maps fn k₂)
      (most_le.mpr fun a ha => low a ((entry_roots _ _).1 _ path a ha))))
  · refine Nat.le_trans ?_ (low _ ((entry_roots _ _).2 _ _ path))
    unfold entryFn at h₂; simp only [beq_self_eq_true, if_true] at h₂
    change ((ElabM.lift (fnPure C Γ (.call callValueName as)) >>= fun v =>
      match v with
      | .call _ xs => pure (.call (.name callValueName) xs)
      | _ => pure (.call (.name callValueName) as)) : ElabM RawStmt) sc _ _ = _ at h₂
    cases hv : fnPure C Γ (.call callValueName as) with
    | error _ => rw [hv] at h₂; cases h₂
    | ok v =>
      obtain ⟨xs, rfl⟩ := EntryStatementCalls.fnPure_value hv
      rw [hv] at h₂; cases h₂; obtain ⟨_, h₃, eq⟩ := bind_ok h₃; cases eq
      simp only [RawStmt.mapExprsM, (bytesPure_other C Γ).2.1, pure_bind] at h₃
      obtain ⟨_, k₃, eq⟩ := bind_ok h₃; cases eq
      simp only [RawStmt.mapExprsM, (narrowPure_other C _ Γ).2.1, pure_bind] at h₄
      obtain ⟨_, k₄, eq⟩ := bind_ok h₄; cases eq
      exact Nat.le_trans (F.call _ _ _ (F.rest_args k₃ k₄)) (fn _ _ hv)
end Calls

/-! ### `try`, sends and tuples -/
/-- **`try`**: its operands, its self call, the checks that it writes, its blocks and binders. -/
theorem try_le {rets : List (RawTy × String)} {ok err pnc other : List RawStmt} {code : Option String} {sc' : ElabScope}
    (h : TryPushPaymentCharges.TryRequest C R e f args rets ok err code pnc other sc i sc') :
    ask r g i ≤ max k (weighAt r g (.tryCall e f args rets ok err code pnc other)) := by
  have up {m n : Nat} (h : m ≤ n) : m ≤ max k n := Nat.le_trans h (Nat.le_max_right _ _)
  have block {b t} (hb : b ∈ [ok, err, pnc, other]) (ht : t ∈ b) := up (nested (r := r) (g := g) (s := .tryCall e f args rets ok err code pnc other) hb ht)
  cases h with
  | operand prep ha q => exact up (F.own prep ha q)
  | @attempt raw _ declared _ _ simple =>
    have none : most g raw ≤ 0 := most_le.mpr fun a ha => by
      have := simple a ha; unfold TryDecreases.SimpleRaw at this
      split at this <;> first | contradiction | made F.1
    exact F.entry_le (Nat.le_trans (F.call f [] raw none) (Nat.le_trans (F.scope f [] declared nofun) (Nat.le_max_left _ _)))
  | check h =>
    refine F.leaf (by cases h <;> rfl) (by cases h <;> rfl) ?_
    cases h <;> (try unfold inTyCond) <;> simp only [RawStmt.exprs, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] <;> made F.1
  | own h =>
    rcases h with h | ⟨_, h⟩
    · exact block (.head _) h
    · exact block (.tail _ (.tail _ (.head _))) h
  | clause h =>
    rcases h with h | h | h
    · exact block (.tail _ (.head _)) h
    · exact block (.tail _ (.tail _ (.head _))) h
    · exact block (.tail _ (.tail _ (.tail _ (.head _)))) h
  | binder => exact F.leaf rfl rfl nofun
/-- **A send of value**: the writes of its flag, and the call of `receive`. Its operands are at `own`. A declared flag has to be a name,
the only form that production accepts, since the statement does not hold another one. -/
theorem send_le {T : Option RawTy} {x y a x' y' a' : RawExpr} {all : Bool} (prep : Prepared C sc Γ (.send T x y a all) (.send T x' y' a' all)) :
    ((∀ U, T = some U → ∃ z, x' = .name z) → ∀ b, weighAt r g (.assign x' (.bool b)) ≤ weighAt r g (.send T x y a all)) ∧
    ∀ v, R a' v → ∀ res w t c rn sf, ask r g (.callRet "receive" [v] res w t c rn sf) ≤ weighAt r g (.send T x y a all) := by
  refine ⟨fun flag b => F.leaf rfl rfl (List.forall_mem_cons.mpr ⟨?_, by made F.1⟩), fun v out _ _ _ _ _ _ => ?_⟩
  · cases T with
    | none => exact F.passed prep (.head _)
    | some U => obtain ⟨z, rfl⟩ := flag U rfl; exact F.name z
  · simp only [ask, entry, if_neg (show ¬ "receive" = callValueName by decide)]
    refine Nat.max_le.mpr ⟨Nat.le_trans (F.keep _ _ out) ?_, Nat.zero_le _⟩
    exact F.passed prep (by cases T <;> simp [RawStmt.exprs])

/-- **Tuple assignments and declarations** whose right side is no `abi.decode`. -/
theorem tuple_le {Δ : ECtx} (h : RaisedStatementTuples.Reached C R sc Γ Δ s i) : ask r g i ≤ max k (weighAt r g s) := by
  cases h with
  | declare => exact F.leaf rfl rfl nofun
  | @request s' d ts a _ prep to q =>
    have right : g a ≤ max k (weighAt r g s) := Nat.le_trans (F.passed prep (by cases to <;> simp [RawStmt.exprs])) (Nat.le_max_right _ _)
    have target t (ht : some t ∈ ts) : g t ≤ max k (weighAt r g s) := by
      cases to with
      | assign => exact Nat.le_trans (F.passed prep (by simp [RawStmt.exprs, ht])) (Nat.le_max_right _ _)
      | decl vs =>
        obtain ⟨v, _, eq⟩ := List.mem_map.mp ht
        cases v <;> cases eq; exact F.name _
    have floor : k ≤ max k (weighAt r g s) := Nat.le_max_left _ _
    clear prep to; generalize max k (weighAt r g s) = n at *
    have operand {f as h rest e} (eq : a = .call f as) (c : HoistCallTailDecreases.Callee sc f as h rest)
        (he : CallArm.Operand (h :: rest) e) : g e ≤ n :=
      Nat.le_trans (F.operand c (he.elim (fun h => (List.mem_cons.mp h).imp_right .inl) (.inr ∘ .inr))) (eq ▸ right)
    have assign {b} (hb : g b ≤ n) : weighAt r g (.tupleAssign ts b) ≤ n := F.leaf rfl rfl (by
      simp only [RawStmt.exprs, List.mem_append, List.mem_filterMap, id, exists_eq_right, List.mem_singleton]
      rintro e (he | rfl) <;> first | exact target e he | exact hb)
    cases q with
    | ternary c a b =>
      have part {x} (h : x ∈ [c, a, b]) := Nat.le_trans (F.mem (e := .ternary c a b) h) right
      exact weighAt_le.mpr ⟨List.forall_mem_singleton.mpr (part (.head _)), by simp [F.still (.ite ..) rfl],
        List.forall_mem_cons.mpr ⟨List.forall_mem_singleton.mpr (assign (part (.tail _ (.head _)))),
          List.forall_mem_singleton.mpr (List.forall_mem_singleton.mpr (assign (part (.tail _ (.tail _ (.head _))))))⟩⟩
    | component h =>
      have part {t e} (m : (t, e) ∈ ts.zip _) : g e ≤ n := Nat.le_trans (F.mem (e := .tuple _) (List.of_mem_zip m).2) right
      cases h <;> first
        | exact F.leaf rfl rfl (List.forall_mem_singleton.mpr (part ‹_›))
        | exact F.leaf rfl rfl (List.forall_mem_cons.mpr ⟨target _ (List.of_mem_zip ‹_›).1,
            List.forall_mem_singleton.mpr (by first | exact part ‹_› | exact F.name _)⟩)
    | callee ty y h => exact F.leaf rfl rfl (List.forall_mem_singleton.mpr (Nat.le_trans (F.mem (e := .call _ _) (.head _)) right))
    | capture h cap =>
      obtain ⟨e, T, y, he, rfl | rfl | rfl⟩ := cap <;>
        exact F.leaf rfl rfl (List.forall_mem_singleton.mpr (operand rfl h.1 he))
    | chain h ht names _ known fail =>
      exact F.chain (w := fun g => .tupleAssign ts (.call g _)) (operand rfl h.1 ht) (F.fail fail) _
        fun c hc => assign (Nat.le_trans (F.scope _ _ (known c hc) names) floor)
    | argument ha q => exact Nat.le_trans (F.request q) (Nat.le_trans (F.mem (e := .call _ _) ha) right)
    | lateCopy => exact F.copy ..
    | result _ h => exact F.entry_le (Nat.le_trans (F.call _ _ _ (F.prepared h)) right)
    | write x ht => exact F.leaf rfl rfl (List.forall_mem_cons.mpr ⟨target _ ht, List.forall_mem_singleton.mpr (F.name _)⟩)
end Fit

/-! ## All of them, at the two components -/
/-- **The requests that the comparisons cover**, of a statement at the reader `sc`. Not here: the error statements, a tuple that decodes,
and, at a custom error, all but the hoists of `own`. -/
inductive Asks [FreshNames] (C : Contract) (R : RawExpr → RawExpr → Prop) (sc : ElabScope) : RawStmt → Call → Prop
  /-- Branches, bodies, blocks, `checked`, the blocks of a `try`. -/
  | nested {s b t} : b ∈ s.blocks → t ∈ b → Asks C R sc s (.stmt t)
  | unchecked {ss body t} : uncheckStmts ss = .ok body → t ∈ body → Asks C R sc (.unchecked ss) (.stmt t)
  /-- A source loop, lowered. -/
  | lowered {Γ s s' ss t} : sourceLoop s = true → LoopPrepared C sc Γ s s' → Lowers sc s' ss → t ∈ ss → Asks C R sc s (.stmt t)
  /-- The clauses of a lowered loop. -/
  | clause {Γ l l' a b ss e i} : Prepared C sc Γ (.loop l a ss) (.loop l' b ss) → e ∈ loopHoists l' b → Requests C R e i →
      Asks C R sc (.loop l a ss) i
  /-- The hoists of what the passes leave: of any statement, `transfer`, compound assignments, sends and `try` included. -/
  | own {Γ s s' e i} : Prepared C sc Γ s s' → e ∈ s'.exprs → Requests C R e i → Asks C R sc s i
  | write {s i} : RaisedStatementWrites.Site C R sc s i → Asks C R sc s i
  | memory {T x e i} : RaisedStatementInit.MemoryRequest C R T x e sc i → Asks C R sc (.declMemory T x (some e)) i
  | sliceBase {x e i} : RaisedStatementInit.SliceBaseRequest C R x e sc i → Asks C R sc (.declMemory (.named "#sliceBase") x (some e)) i
  | storage {T x e i} : RaisedStatementInit.StorageRequest C R T x e sc i → Asks C R sc (.declStorage T x (some e)) i
  /-- `push` and `pop`. -/
  | push {m b args i} : m = "push" ∨ m = "pop" → EntryStatementPush.Asked C R m b args sc i → Asks C R sc (.call (.field b m) args) i
  | named {Γ f args i} : EntryStatementCalls.NamedSite C R f args sc Γ i → Asks C R sc (.call (.name f) args) i
  /-- A discarded built-in, at a callee that is no name. -/
  | discarded {Γ e args es es' a i} : EntryStatementCalls.Computed e → StatementComputedCallGeneralOrder.PreparedCall C sc Γ (.call e args) (.eval es) (.eval es') → a ∈ es' →
      Requests C R a i → Asks C R sc (.call e args) i
  /-- Any other callee: an argument of the call of `#callValue`, and its result. -/
  | argument {Γ e args as as' a i} : EntryStatementCalls.Computed e → StatementComputedCallGeneralOrder.PreparedCall C sc Γ (.call e args) (.call (.name callValueName) as)
      (.call (.name callValueName) as') → a ∈ as' → Requests C R a i → Asks C R sc (.call e args) i
  | result {Γ e args as as' bs} (res w t c rn sf) : EntryStatementCalls.Computed e → StatementComputedCallGeneralOrder.PreparedCall C sc Γ (.call e args)
      (.call (.name callValueName) as) (.call (.name callValueName) as') → HoistCallTailDecreases.Prepared R as' bs →
      Asks C R sc (.call e args) (.callRet callValueName bs res w t c rn sf)
  | try {e f args rets ok err code pnc other i sc'} : TryPushPaymentCharges.TryRequest C R e f args rets ok err code pnc other sc i sc' →
      Asks C R sc (.tryCall e f args rets ok err code pnc other) i
  /-- The write of a send's flag, which is a name if it is declared. -/
  | flag {Γ T x y a x' y' a' all} (b : Bool) : Prepared C sc Γ (.send T x y a all) (.send T x' y' a' all) →
      (∀ U, T = some U → ∃ z, x' = .name z) → Asks C R sc (.send T x y a all) (.stmt (.assign x' (.bool b)))
  /-- The body of `receive`. -/
  | receive {Γ T x y a x' y' a' all v} (res w t c rn sf) : Prepared C sc Γ (.send T x y a all) (.send T x' y' a' all) → R a' v →
      Asks C R sc (.send T x y a all) (.callRet "receive" [v] res w t c rn sf)
  | tuple {Γ Δ s i} : RaisedStatementTuples.Reached C R sc Γ Δ s i → Asks C R sc s i

/-- **None of them rises**, at any measure that fits, for a list whose calls neither the rewrite of `unchecked` nor the lowering of loops
raises. -/
theorem Asks.low [FreshNames] (F : Fit R r g k sc) (keeps : RaisedStatementCore.Keeps g r)
    (adds : ∀ {Γ s s' ss t}, sourceLoop s = true → LoopPrepared C sc Γ s s' → Lowers sc s' ss → t ∈ ss →
      ∀ e ∈ t.flatMapDeep r, e ∈ s.flatMapDeep r) (h : Asks C R sc s i) : ask r g i ≤ max k (weighAt r g s) := by
  have up {m n : Nat} (h : m ≤ n) : m ≤ max k n := Nat.le_trans h (Nat.le_max_right _ _)
  cases h with
  | nested hb ht => exact up (EntryFloorStatement.nested hb ht)
  | unchecked run ht => exact up (F.unchecked keeps run ht)
  | lowered source prep low ht => exact up (F.loop prep low ht (adds source prep low ht))
  | clause prep he q => exact up (F.lowered_loop prep he q)
  | own prep he q => exact up (F.own prep he q)
  | write h => exact F.writes h
  | memory h => exact F.declared.1 h
  | sliceBase h => exact (F.declared (T := .named "bytes")).2.1 h
  | storage h => exact up (F.declared.2.2 h)
  | push _ h => exact up (F.push h)
  | named h => exact up (F.named_le h)
  | discarded _ prep ha q => exact up (Nat.le_trans (F.request q) (F.computed_low.1 _ _ prep _ ha))
  | argument _ prep ha q =>
    exact up (Nat.le_trans (F.request q) (Nat.le_trans (F.mem (e := .call _ _) ha) (F.computed_low.2 _ _ prep)))
  | result _ _ _ _ _ _ _ prep h => exact up (F.entry_le (Nat.le_trans (F.call _ _ _ (F.prepared h)) (F.computed_low.2 _ _ prep)))
  | «try» h => exact F.try_le h
  | flag b prep name => exact up ((F.send_le prep).1 name b)
  | receive _ _ _ _ _ _ prep out => exact up ((F.send_le prep).2 _ out ..)
  | tuple h => exact F.tuple_le h
/-- The body of `receive` is read with the names of the send. -/
theorem receive_names (d : FunDecl) (f : String) : (StmtDecreases.receiveReader d sc).funs.any (·.1 == f) = sc.funs.any (·.1 == f) := by
  simp only [StmtDecreases.receiveReader, List.any_map]; congr 1; funext p; simp only [Function.comp]; split <;> rfl
/-- **`leading` and `calls` rise at none of them**, at every reader that has the names of the statement's, for outputs without effects.
A list other than `roots` needs the premises of `Asks.low`. -/
theorem Asks.stays [FreshNames] {sc' : ElabScope} (calm : ∀ e a, R e a → a.hasIncDec = false)
    (names : ∀ f, sc'.funs.any (·.1 == f) = sc.funs.any (·.1 == f)) (h : Asks C R sc s i) :
    leading i sc' ≤ leading (.stmt s) sc ∧ calls i sc' ≤ calls (.stmt s) sc := by
  simp only [leading, calls, ← compAt_roots]
  exact level roots_lists calm names fun _ F => h.low F (roots_keeps F.1) Fit.roots_adds
/-- **`leading` and `calls` rise at none of the requests of `revert m;` and `require(c, m);`**, nor at the hoists of a statement that only
hoists. `RaisedStatementOwn.cost_sites` is the landed bound of `loops` there. -/
theorem sites_stay [FreshNames] (L : Lists r) (calm : ∀ e a, R e a → a.hasIncDec = false) (S : RawStmt → Prop) :
    StatementOwnNested.Sites C R S fun i sc s parent =>
      leadingAt r i sc ≤ leadingAt r (.stmt s) parent ∧ callsAt r i sc ≤ callsAt r (.stmt s) parent := by
  have top sc := measure_names (sc := sc) (sc' := {sc with top := false}) fun _ => rfl
  have A := Fit.own_sites (C := C) (fun sc => (fits L calm sc).1) (fun sc => by rw [(top sc).1]) S
  have B := Fit.own_sites (C := C) (fun sc => (fits L calm sc).2) (fun sc => by rw [(top sc).2]) S
  have both {m n m' n' : Nat} (h : m ≤ n) (h' : m' ≤ n') : m - 1 ≤ n - 1 ∧ m' - 1 ≤ n' - 1 := by omega
  exact {
    own := fun _ _ _ _ a b c d e f g => both (A.own _ _ _ _ a b c d e f g) (B.own _ _ _ _ a b c d e f g)
    hoistOwn := fun _ _ _ _ a b c d e f g => both (A.hoistOwn _ _ _ _ a b c d e f g) (B.hoistOwn _ _ _ _ a b c d e f g)
    message := fun a b c => both (A.message a b c) (B.message a b c)
    reason := fun _ _ _ _ _ _ a b => both (A.reason _ _ _ _ _ _ a b) (B.reason _ _ _ _ _ _ a b)
    data := fun _ a _ _ _ b _ _ c d e => both (A.data _ a _ _ _ b _ _ c d e) (B.data _ a _ _ _ b _ _ c d e)
    held := fun _ _ _ _ _ a _ _ b c d => both (A.held _ _ _ _ _ a _ _ b c d) (B.held _ _ _ _ _ a _ _ b c d)
    read := fun a b c d e => both (A.read a b c d e) (B.read a b c d e) }

/-! ## Tuples that decode -/
section Decodes
open StatementAbiDecodeTuples (decodeDecls decodeAssigns)
variable {d : RawExpr} {ts : List RawExpr} {x : String}
private theorem decode_le (F : Fit R r g k sc) (decode : ∀ as bs, most g as ≤ most g bs → g (.call abiDecodeName as) ≤ g (.call "abi.decode" bs)) :
    (∀ vs, ∀ s ∈ decodeDecls C x vs d ts, weighAt r g s ≤ g (.call "abi.decode" [d, .tuple ts])) ∧
    ∀ ls, (∀ l, some l ∈ ls → g l ≤ n) → g (.call "abi.decode" [d, .tuple ts]) ≤ n → ∀ s ∈ decodeAssigns C x ls d ts, weighAt r g s ≤ n := by
  have own : g d ≤ g (.call "abi.decode" [d, .tuple ts]) := F.mem (e := .call _ _) (.head _)
  have data : ∀ s ∈ (if d.isSliceView then [] else [RawStmt.declMemory (.named "bytes") x (some d)]),
      weighAt r g s ≤ g (.call "abi.decode" [d, .tuple ts]) := by
    split
    · exact nofun
    · exact List.forall_mem_singleton.mpr (F.leaf rfl rfl (List.forall_mem_singleton.mpr own))
  have one i : g ((abiDecodeHeads C x ts (if d.isSliceView then d else .name x)).2 i) ≤ g (.call "abi.decode" [d, .tuple ts]) := by
    have type : g ts[i]! ≤ g (.tuple ts) := by
      by_cases h : i < ts.length
      · rw [getElem!_pos ts i h]; exact F.mem (e := .tuple ts) (List.getElem_mem h)
      · rw [getElem!_neg ts i h]; exact F.node_le (e := default) rfl (fun _ h => nomatch h)
    have view : g (if d.isSliceView then d else .name x) ≤ g d := by split <;> first | exact Nat.le_refl _ | exact F.name _
    refine decode _ _ ?_
    generalize ts[i]! = z at type ⊢
    refine most_le.mpr fun a ha => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact Nat.le_trans view (Nat.le_max_left _ _)
    · exact Nat.le_trans type (le_most (.tail _ (.head _)))
    all_goals made F.1
  refine ⟨fun vs s hs => ?_, fun ls left low s hs => ?_⟩ <;> rcases List.mem_append.mp hs with hs | hs
  · exact data s hs
  · obtain ⟨⟨v, i⟩, _, eq⟩ := List.mem_filterMap.mp hs
    obtain ⟨⟨T, y⟩, _, rfl⟩ := Option.map_eq_some_iff.mp eq
    have o := one i; dsimp only; generalize (abiDecodeHeads C x ts _).2 i = z at o ⊢; repeat' split
    all_goals exact F.leaf rfl rfl (List.forall_mem_singleton.mpr o)
  · exact Nat.le_trans (data s hs) low
  · obtain ⟨⟨l, i⟩, hl, eq⟩ := List.mem_filterMap.mp hs
    obtain ⟨l, rfl, rfl⟩ := Option.map_eq_some_iff.mp eq
    exact F.leaf rfl rfl (List.forall_mem_cons.mpr ⟨left l (List.fst_mem_of_mem_zipIdx hl),
      List.forall_mem_singleton.mpr (Nat.le_trans (one i) low)⟩)
/-- **The statements of a tuple that decodes** `abi.decode(d, (T, …))`: the capture of the data, and the declaration or assignment of each
component, in the form of the premises of `StatementAbiDecodeTuples.tupleDecl` and `tupleAssign`. -/
inductive DecodeSite [FreshNames] (C : Contract) (sc : ElabScope) : RawStmt → RawStmt → Prop
  | decl {Γ e e₁ d ts x s} (vs) : e.orderNamed sc.funs = .ok e₁ → fnPure C Γ e₁ = .ok (.call "abi.decode" [d, .tuple ts]) →
      s ∈ decodeDecls C x vs d ts → DecodeSite C sc (.tupleDecl vs e) s
  | assign {Γ ls ls₁ ls₂ e e₁ d ts x s} : (RawStmt.tupleAssign ls e).mapExprsM (·.orderNamed sc.funs) = .ok (.tupleAssign ls₁ e₁) →
      (RawStmt.tupleAssign ls₁ e₁).mapExprsM (fnPure C Γ) = .ok (.tupleAssign ls₂ (.call "abi.decode" [d, .tuple ts])) →
      s ∈ decodeAssigns C x ls₂ d ts → DecodeSite C sc (.tupleAssign ls e) s
/-- They cost no more than the tuple, if decoding one component costs no more than `abi.decode`. -/
theorem Fit.decodes [FreshNames] (F : Fit R r g k sc) (decode : ∀ as bs, most g as ≤ most g bs → g (.call abiDecodeName as) ≤ g (.call "abi.decode" bs))
    (h : DecodeSite C sc s t) : weighAt r g t ≤ weighAt r g s := by
  cases h with
  | decl vs h₁ h₂ hs => exact Nat.le_trans ((decode_le (n := 0) F decode).1 vs _ hs) (Nat.le_trans (TryPushCodings.fnPure_le F.1 _ _ h₂)
      (Nat.le_trans (TryPushCodings.orderNamed_le F.1 _ _ _ h₁) (own_le (.head _))))
  | assign h₁ h₂ hs =>
    have low := most_le.mp (Nat.le_trans (PassCodings.mapExprsM_kept (TryPushCodings.fnPure_le F.1) h₂).2
      (Nat.le_trans (PassCodings.mapExprsM_kept (TryPushCodings.orderNamed_le F.1 _) h₁).2 (most_le.mpr fun _ he => own_le (r := r) he)))
    exact (decode_le F decode).2 _ (fun l hl => low l (by simp [RawStmt.exprs, hl])) (low _ (by simp [RawStmt.exprs])) _ hs
/-- **A tuple that decodes a slice**, resumed on the opened view, if `abi.decode` of the view costs no more than `#sliceDecode`. The
statements that open the view are not compared. -/
theorem Fit.resumes (F : Fit R r g k sc) {view : RawExpr} {rest : List RawExpr} {v : SliceView} {pre : List RawStmt}
    (resume : ∀ b o l, g o ≤ g view → g l ≤ g view →
      g (.call "abi.decode" (.call sliceViewName [.name b, o, l] :: rest)) ≤ g (.call "#sliceDecode" (view :: rest)))
    {tuple : RawExpr → RawStmt} (form : (∃ vs, tuple = .tupleDecl vs) ∨ ∃ ls, tuple = .tupleAssign ls)
    (opened : inlineSliceOpen x view = .ok (v, pre)) :
    weighAt r g (StatementSliceTuplesGeneralOrder.resumed tuple rest v) ≤ weighAt r g (tuple (.call "#sliceDecode" (view :: rest))) := by
  have ends : g v.off ≤ g view ∧ g v.fin ≤ g view := by
    rcases ElabCallHeight.inlineSliceOpen_cases x view v pre opened with ⟨rfl, _⟩ | ⟨b, i, j, rfl⟩
    · exact ⟨F.mem (by simp [RawExpr.parts]), F.mem (by simp [RawExpr.parts])⟩
    · have ⟨a, b⟩ := ElabSliceOpen.inlineSliceOpen_raw_atoms x b i j v pre opened
      have free {e m} (h : ElabSliceOpen.BoundAtom e) : g e ≤ m := by
        unfold ElabSliceOpen.BoundAtom at h; split at h <;> first | (cases h; done) | made F.1
      exact ⟨free a, free b⟩
  have len : g v.len ≤ g view := by
    have := ends.1; have := ends.2
    unfold SliceView.len sliceSub; split <;> made F.1
  have low := resume v.base v.off v.len ends.1 len
  rcases form with ⟨vs, rfl⟩ | ⟨ls, rfl⟩ <;> refine F.leaf rfl rfl fun e he => ?_
  · cases List.mem_singleton.mp he; exact Nat.le_trans low (own_le (.head _))
  · rcases List.mem_append.mp he with he | he
    · exact own_le (List.mem_append_left _ he)
    · cases List.mem_singleton.mp he; exact Nat.le_trans low (own_le (List.mem_append_right _ (.head _)))
/-- One decoder is due no more than another, if it is charged no more, and nothing where the other is spared. -/
private theorem owed_low {D : String → Prop} {u : String → Nat} {f f' : String} {m n : Nat} (low : m ≤ max n 1) (le : u f ≤ u f')
    (free : D f' → u f = 0) (coder : f' ∈ CallCodings.coders) : owed D u f m ≤ owed D u f' n := by
  have out : ¬ Written f' := fun w => PassCodings.coding_unwritten w coder
  refine Nat.le_trans (m := u f + max m 1) (by unfold owed; (repeat' split) <;> omega) ?_
  unfold owed; rw [if_neg out]; split
  · have := free (And.right ‹_›); omega
  · omega
/-- The premise of `Fit.decodes` at a due. -/
private theorem due_decodes {D : String → Prop} {u : String → Nat} (le : u abiDecodeName ≤ u "abi.decode") (free : D "abi.decode" → u abiDecodeName = 0)
    (as bs) (h : most (due D u) as ≤ most (due D u) bs) : due D u (.call abiDecodeName as) ≤ due D u (.call "abi.decode" bs) := by
  simp only [← dues_most] at h; simp only [due]; exact owed_low (by omega) le free (by decide)
/-- The premise of `Fit.resumes` at a due. -/
private theorem due_resumes {D : String → Prop} {u : String → Nat} (le : u "abi.decode" ≤ u "#sliceDecode") (free : D "#sliceDecode" → u "abi.decode" = 0)
    (view : u sliceViewName = 0) {v : RawExpr} {rest : List RawExpr} (b : String) (o l : RawExpr) (ho : due D u o ≤ due D u v)
    (hl : due D u l ≤ due D u v) : due D u (.call "abi.decode" (.call sliceViewName [.name b, o, l] :: rest)) ≤ due D u (.call "#sliceDecode" (v :: rest)) := by
  have up m : owed D u sliceViewName m ≤ max m 1 := by unfold owed; rw [view]; (repeat' split) <;> omega
  simp only [due, dues]
  refine owed_low (Nat.max_le.mpr ⟨Nat.le_trans (up _) ?_, by omega⟩) le free (by decide); omega
/-- **Neither `leading` nor `calls` rises at the statements of a tuple that decodes**, nor at one that resumes on the opened view of a slice.
The first needs that no function in scope is named `abi.decode`. -/
theorem decode_stays [FreshNames] {sc' : ElabScope} (calm : ∀ e a, R e a → a.hasIncDec = false)
    (names : ∀ f, sc'.funs.any (·.1 == f) = sc.funs.any (·.1 == f))
    (h : (¬ Declared sc "abi.decode" ∧ DecodeSite C sc s t) ∨ ∃ (tuple : RawExpr → RawStmt) (view : RawExpr) (rest : List RawExpr) (x : String)
      (v : SliceView) (pre : List RawStmt), ((∃ vs, tuple = .tupleDecl vs) ∨ ∃ ls, tuple = .tupleAssign ls) ∧ inlineSliceOpen x view = .ok (v, pre) ∧
        s = tuple (.call "#sliceDecode" (view :: rest)) ∧ t = StatementSliceTuplesGeneralOrder.resumed tuple rest v) :
    leading (.stmt t) sc' ≤ leading (.stmt s) sc ∧ calls (.stmt t) sc' ≤ calls (.stmt s) sc := by
  have ⟨F, H⟩ := fits roots_lists calm sc; have ⟨c, d⟩ := measure_names names
  have first : LeadingCount.lead sc "abi.decode" ≤ LeadingCount.lead sc "#sliceDecode" := by
    simp only [LeadingCount.lead, LeadingCount.counted, show LeadingCount.shares "abi.decode" = ["#sliceDecode"] by decide,
      show LeadingCount.shares "#sliceDecode" = ["abi.decode"] by decide, List.all_cons, List.all_nil]
    cases CallCodings.coding sc "abi.decode" <;> cases CallCodings.coding sc "#sliceDecode" <;> decide
  have second (free : ¬ Declared sc "abi.decode") : LeadingCount.lead sc abiDecodeName ≤ LeadingCount.lead sc "abi.decode" := by
    have : CallCodings.coding sc "abi.decode" = true := by
      simp only [Declared, Bool.not_eq_true, List.any_eq_false] at free
      simp only [CallCodings.coding, show CallCodings.coders.contains "abi.decode" = true by decide, Bool.true_and, List.all_eq_true]
      intro p hp; simpa [bne] using free p hp
    simp only [LeadingCount.lead, LeadingCount.counted, show LeadingCount.shares "abi.decode" = ["#sliceDecode"] by decide,
      show LeadingCount.shares abiDecodeName = ["#sliceDecode"] by decide, this, Bool.true_and]
    cases CallCodings.coding sc abiDecodeName <;> simp
  have code {f} (h : f ≠ callValueName) : coders sc f = LeadingCount.lead sc f := if_neg fun k => h k.1
  have zero {f} (h : f ≠ callValueName) (z : SlicePayment.sliced LoopPayment.hoistWeights.call f = 0) :
      DispatchReserve.charge (· = callValueName) 3 (SlicePayment.sliced LoopPayment.hoistWeights.call) f = 0 := (if_neg h).trans z
  have even {f f'} (z : DispatchReserve.charge (· = callValueName) 3 (SlicePayment.sliced LoopPayment.hoistWeights.call) f = 0) :
      DispatchReserve.charge (· = callValueName) 3 (SlicePayment.sliced LoopPayment.hoistWeights.call) f ≤
        DispatchReserve.charge (· = callValueName) 3 (SlicePayment.sliced LoopPayment.hoistWeights.call) f' := by rw [z]; exact Nat.zero_le _
  have view : coders sc sliceViewName = 0 := (code (by decide)).trans (LeadingCount.lead_other (by decide))
  have le' : coders sc "abi.decode" ≤ coders sc "#sliceDecode" := by rw [code (by decide), code (by decide)]; exact first
  simp only [leading, calls, ← compAt_roots, compAt_le, c, d, ask]
  refine And.imp (Nat.le_trans · (Nat.le_max_right _ _)) (Nat.le_trans · (Nat.le_max_right _ _)) ?_
  rcases h with ⟨free, site⟩ | ⟨tuple, w, rest, x, v, pre, form, opened, rfl, rfl⟩
  · have le : coders sc abiDecodeName ≤ coders sc "abi.decode" := by rw [code (by decide), code (by decide)]; exact second free
    have none : DispatchReserve.charge (· = callValueName) 3 (SlicePayment.sliced LoopPayment.hoistWeights.call) abiDecodeName = 0 :=
      zero (by decide) (by decide)
    exact ⟨F.decodes (due_decodes le nofun) site, H.decodes (due_decodes (even none) fun _ => none) site⟩
  · have none : DispatchReserve.charge (· = callValueName) 3 (SlicePayment.sliced LoopPayment.hoistWeights.call) "abi.decode" = 0 :=
      zero (by decide) (by decide)
    exact ⟨F.resumes (due_resumes le' nofun view) form opened, H.resumes (due_resumes (even none) (fun _ => none)
      (zero (by decide) (by decide))) form opened⟩
end Decodes


/-! ## The error statements -/
section Errors
open StatementRequireErrorGeneralOrder (Bounds)
open StatementRevertErrorGeneralOrder (EncodingReady RevertErrorBounds)
open HoistBuiltinDecreases (Encoded Word OutputsWithin)
open HoistBuiltinDecreases.EncoderStatements (standard_covered bytes_shape)
open RaisedStatementErrors (Passed RequireSite RevertSite)
open ElabControlProof (Obs obs_pure obs_bind)
open HoistEncodeConditional (EncodingM)
variable [FreshNames] {Γ : ECtx} {c : RawExpr} {j : Call} {sc' : ElabScope}

omit [FreshNames] in
private theorem casts (H : Conditions g) : LoopPreparationPeak.ByteCasts g where
  literal _ _ := H.node_le rfl nofun
  widen m n e _ := by unfold widenBytes; made H
private theorem widened (H : Conditions g) (run : Widened C Γ f as bs) : most g bs ≤ most g as := by
  unfold Widened at run; split at run
  · exact run ▸ Nat.le_refl _
  rename_i d _
  have low : ∀ z ∈ d.params.zip as, g z.2 ≤ most g as := fun z hz => le_most (List.of_mem_zip hz).2
  generalize d.params.zip as = zs at run low; generalize most g as = m at low
  induction zs generalizing bs with
  | nil => cases run; exact Nat.zero_le _
  | cons z zs ih =>
    rw [List.mapM_cons] at run; obtain ⟨b, head, run⟩ := bind_ok run; obtain ⟨cs, tail, ⟨⟩⟩ := bind_ok run
    exact Nat.max_le.mpr ⟨Nat.le_trans (LoopPreparationPeak.toBytesAt_keep (casts H) _ _ _ _ head) (low z (.head _)),
      ih tail fun z hz => low z (.tail _ hz)⟩
private theorem after (H : Conditions g) (prep : StatementRequireErrorGeneralOrder.Prepared C sc Γ s s') :
    s'.blocks = s.blocks ∧ most g s'.exprs ≤ most g s.exprs := by
  obtain ⟨s₁, s₂, fn, bytes, narrow⟩ := prep
  exact ⟨(RawStmt.mapExprsM_blocks _ _ _ narrow).trans <| (RawStmt.bytesStmt_blocks C Γ _ _ bytes).trans
      (RawStmt.mapExprsM_blocks _ _ _ fn), (((PassCodings.mapExprsM_kept (TryPushCodings.fnPure_le H) fn).trans
    (PassCodings.bytesStmt_kept H bytes)).trans (PassCodings.mapExprsM_kept (TryPushCodings.narrowPure_le H) narrow)).2⟩
private theorem error_args (H : Conditions g) (run : ErrorArgs C sc Γ f args as) : most g as ≤ most g args := by
  obtain ⟨_, _, _, _, order, wide, fn, bytes, narrow⟩ := run
  exact Nat.le_trans (after H ⟨_, _, fn, bytes, narrow⟩).2 (Nat.le_trans (widened H wide)
    (PassCodings.mapExprsM_kept (TryPushCodings.orderNamed_le H _) order).2)

namespace Fit
variable (F : Fit R r g k sc)
include F
omit [FreshNames] in
private theorem word {V : RawExpr → Prop} (low : ∀ a, V a → g a ≤ n) (w : Word V e) : g e ≤ n := by
  induction w with
  | input h => exact low _ h
  | _ => made F.1
omit [FreshNames] in
/-- A statement of the ABI encoder costs at most the values that it writes. -/
theorem encoded {V : RawExpr → Prop} (low : ∀ a, V a → g a ≤ n) (enc : Encoded V t) : weighAt r g t ≤ n := by
  induction enc with
  | word _ _ k w =>
    have := F.word low w
    refine F.leaf rfl rfl (List.forall_mem_singleton.mpr ?_); unfold AbiKind.word; made F.1
  | memory _ _ w => exact F.leaf rfl rfl (List.forall_mem_singleton.mpr (F.word low w))
  | assign w w' => exact F.leaf rfl rfl (List.forall_mem_cons.mpr ⟨F.word low w, List.forall_mem_singleton.mpr (F.word low w')⟩)
  | byte _ w w' =>
    have := F.word (n := n) (V := fun _ => False) nofun w'
    exact F.leaf rfl rfl (List.forall_mem_cons.mpr ⟨F.word low w, List.forall_mem_singleton.mpr (by made F.1)⟩)
  | loop w _ ih =>
    exact weighAt_le.mpr ⟨by simpa [RawStmt.exprs, RawLoopSpec.exprs] using F.word low w, by simp [F.still (.whileLoop ..) rfl],
      List.forall_mem_singleton.mpr ih⟩
/-- **`revert f(args);`**: every request costs at most the arguments, whatever `r` lists for the statement. -/
theorem revert_site {K : DecodeKnot C} (within : OutputsWithin R K) (site : RevertSite C R K f args sc i sc') :
    sc' = sc ∧ ask r g i ≤ most g args := by
  cases site with
  | argument run ha q => exact ⟨rfl, Nat.le_trans (F.request q) (Nat.le_trans (le_most ha) (error_args F.1 run))⟩
  | @encode as _ _ values _ _ _ _ _ _ _ _ run ready reached =>
    have low : ∀ v ∈ values, g v ≤ most g args := by
      obtain ⟨_, _, _, _, _, _, _, _, _, eager, _⟩ := ready.prefixRun
      refine (?_ : ElabControlProof.Obs (eagerArgsWith C (callBodyRec C K).hoist as false _) (fun out => ∀ v ∈ out.2, g v ≤ most g args)) _ _ _ _ _ _ eager
      unfold eagerArgsWith
      refine obs_bind (HoistBuiltinDecreases.obs_forIn (I := (∀ v ∈ ·.2, g v ≤ most g args)) _ _ nofun ?_) fun _ h => obs_pure h
      rintro ⟨a, i⟩ ha v hv
      refine obs_bind (P := (g ·.2 ≤ most g args)) (fun sc' st m v st' m' run' => Nat.le_trans
        (F.keep _ _ (within a sc' v ⟨st, m, st', m', run'⟩)) (Nat.le_trans (le_most (List.fst_mem_of_mem_zipIdx ha)) (error_args F.1 run)))
        fun ⟨Q, b⟩ hout => ?_
      refine obs_bind (P := fun _ => True) (fun _ _ _ _ _ _ _ => trivial) fun _ _ => ?_
      simp only [Bool.false_and, Bool.false_eq_true, if_false]
      refine obs_bind (P := (g ·.2 ≤ most g args)) (fun _ _ _ _ _ _ run => ?_) fun out' hout' => obs_pure ?_
      · rcases HoistCallTailDecreases.forceArg_output (R := fun a b => b = a) rfl _ _ _ _ _ _ _ run with ⟨x, h⟩ | h
        · exact h ▸ F.name x
        · exact h ▸ hout
      rintro _ (⟨⟨⟩⟩ | ⟨⟨⟩⟩)
      exact List.forall_mem_append.mpr ⟨hv, List.forall_mem_singleton.mpr hout'⟩
    obtain ⟨same, enc⟩ := (standard_covered (V := (g · ≤ most g args)) false _ _ _ low (fun _ eq => by
      cases eq; made F.1) _ sc _ _).1 _ _ _ _ _ reached
    exact ⟨same, F.encoded (fun _ h => h) enc⟩
  | memory run ready encoded shape reached =>
    obtain ⟨x, rfl⟩ := ElabControlProof.encode_result_name C _ true false _ _ _ sc _ _ _ _ _ encoded
    obtain ⟨same, enc⟩ := (bytes_shape (V := (· = .name x)) rfl _ sc _ _).1 _ _ _ _ _ reached
    exact ⟨same, F.encoded (fun _ eq => by cases eq; exact F.name x) enc⟩
/-- **`require(c, f(args));`**: every request costs at most the condition and the arguments, the error call of a name that is no custom
error, or `revert f(as);` for arguments that cost no more. -/
theorem require_site {st : ECtx × Nat} (site : RequireSite C R c f args sc st i sc')
    (args_le : most g (c :: args) ≤ n) (call_le : lookupBy f C.errors = none → g (.call f args) ≤ n)
    (error_le : ∀ bs, most g bs ≤ most g (c :: args) → weighAt r g (.revertErr f bs) ≤ n) : ask r g i ≤ n := by
  have route {s} (pass : Passed C c f args sc st s) : most g s.exprs ≤ n ∧ ∀ b ∈ s.blocks, ∀ t ∈ b, weighAt r g t ≤ n := by
    obtain ⟨s₀, ⟨c', os, bs, _, _, order, wide, last⟩, prep⟩ := pass
    have ordered := (PassCodings.mapExprsM_kept (TryPushCodings.orderNamed_le F.1 _) order).2
    have low := widened F.1 (widen_ok wide).1
    simp only [RawStmt.exprs, most] at ordered args_le error_le
    have evals : weighAt r g (.eval bs) ≤ n := F.leaf rfl rfl (most_le.mp (by show most g bs ≤ n; omega))
    have rev : weighAt r g .revert ≤ n := F.fail (.inl rfl)
    have err := error_le bs (by omega)
    have ⟨same, keep⟩ := after F.1 prep; rw [same]
    suffices most g s₀.exprs ≤ n ∧ ∀ b ∈ s₀.blocks, ∀ t ∈ b, weighAt r g t ≤ n from ⟨Nat.le_trans keep this.1, this.2⟩
    rcases last with ⟨none, rfl⟩ | ⟨_, total, _, _, _, rfl⟩
    · refine ⟨?_, nofun⟩
      obtain ⟨_, _, order⟩ := bind_ok order; obtain ⟨os', each, ⟨⟩⟩ := bind_ok order
      have wide := (widen_ok wide).1; simp only [Widened, none] at wide; subst wide
      have := F.call f _ _ (maps (TryPushCodings.orderNamed_le F.1 _) each); have := call_le none
      simp only [RawStmt.exprs, most]; omega
    · unfold RawStmt.requireWith
      repeat' split
      all_goals exact ⟨by simp only [RawStmt.exprs, most]; omega, by simp [RawStmt.blocks, *]⟩
  have own {s a} (pass : Passed C c f args sc st s) (h : a ∈ s.exprs) : g a ≤ n := Nat.le_trans (le_most h) (route pass).1
  cases site with
  | hoist pass ha q => exact Nat.le_trans (F.request q) (own pass ha)
  | branch pass h => exact h.elim ((route pass).2 _ (.head _) _) ((route pass).2 _ (.tail _ (.head _)) _)
  | literal pass => exact F.leaf rfl rfl (List.forall_mem_singleton.mpr (own pass (.tail _ (.head _))))
  | holder x pass _ out => exact F.leaf rfl rfl (List.forall_mem_singleton.mpr (Nat.le_trans (F.keep _ _ out) (own pass (.tail _ (.head _)))))
  | read => exact F.leaf rfl rfl (List.forall_mem_singleton.mpr (F.name _))
end Fit
end Errors

/-! ## The repair: the error calls, listed -/
/-- `as` inside a call of `#callValue`. -/
abbrev held (as : List RawExpr) : RawExpr := .call callValueName as
/-- **The calls to add at the two error statements**: the call of the error around two calls of `#callValue` on the arguments, and for
`require` around four, on the condition too. -/
def errorCalls : RawStmt → List RawExpr
  | .revertErr f as => [.call f [held [held as]]]
  | .requireErr c f as => [.call f [held [held [held [held (c :: as)]]]]]
  | _ => []
/-- `roots` with them. -/
def charged (s : RawStmt) : List RawExpr := roots s ++ errorCalls s
theorem charged_lists : Lists charged where
  still s h := by unfold charged; rw [roots_lists.still s h]; cases s <;> first | rfl | cases h
  calls _ _ h := List.mem_append_left _ h
/-- **The call tail reads the same value**, so `comp_stays` holds for this list as it stands: the tail asks for no error statement. -/
theorem charged_tail {G : ElabScope → RawExpr → Nat} {f : String} {args : List RawExpr} (h : TailLexLift.TailRequest C R sc f args i) :
    compAt charged G k i sc = comp G k i sc := by
  rw [← compAt_roots]
  have same {s : RawStmt} (eq : s.flatMapDeep charged = s.flatMapDeep roots) : compAt charged G k (.stmt s) sc = compAt roots G k (.stmt s) sc := by
    simp only [compAt, ask, weighAt, eq]
  have leaf {s : RawStmt} (own : errorCalls s = []) (blocks : s.blocks = []) : compAt charged G k (.stmt s) sc = compAt roots G k (.stmt s) sc :=
    same (by simp [RawStmt.flatMapDeep_eq, blocks, charged, own])
  have asks {a i} (q : Requests C R a i) : compAt charged G k i sc = compAt roots G k i sc := by
    rcases RaisedStatementOwn.requests_shape q with ⟨_, rfl⟩ | ⟨s, rfl, e⟩
    · rfl
    · exact same ((RaisedStatementOwn.emitted_none (fun s plain => by cases s <;> first | rfl | cases plain) e).trans
        (RaisedStatementOwn.emitted_roots e).symm)
  have chain (tag dst as) {fail : RawStmt} (h : fail.flatMapDeep charged = fail.flatMapDeep roots) (cs : List (String × Nat)) :
      (CallArm.memoryChain tag dst as fail cs).flatMapDeep charged = (CallArm.memoryChain tag dst as fail cs).flatMapDeep roots := by
    induction cs with
    | nil => exact h
    | cons c cs ih =>
      have one l r : (RawStmt.assign l r).flatMapDeep charged = (RawStmt.assign l r).flatMapDeep roots := by
        simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, charged, errorCalls]
      change (RawStmt.ite _ [.assign _ _] [CallArm.memoryChain tag dst as fail cs]).flatMapDeep charged = (RawStmt.ite _ [.assign _ _] [_]).flatMapDeep roots
      rw [RawStmt.flatMapDeep_eq, RawStmt.flatMapDeep_eq (f := roots)]
      simp [RawStmt.blocks, ih, one, charged, errorCalls]; rfl
  cases h with
  | conversion _ _ q | argument _ _ _ q | base _ q => exact asks q
  | declaredResult | valueResult | redirect => rfl
  | lateCopy | push => exact leaf rfl rfl
  | structCapture => unfold ElabV3.StructLiterals.capture; split <;> exact leaf rfl rfl
  | structWrite _ _ hs =>
    simp only [ElabV3.StructLiterals.writes, List.mem_cons, List.mem_map] at hs
    rcases hs with rfl | ⟨_, _, rfl⟩ <;> exact leaf rfl rfl
  | dispatchCapture _ _ hs =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; rcases hs with rfl | rfl | rfl | rfl <;> exact leaf rfl rfl
  | @dispatchTree _ _ _ _ tag dst ys cands _ _ _ _ _ =>
    refine same (chain _ _ _ ?_ cands)
    split <;> simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, charged, errorCalls, CallArm.panicRevert]

attribute [local irreducible] RawExpr.uncheck in
/-- **The rewrite of `unchecked` does not raise its calls**, as `Fit.unchecked` asks. That lowering a source loop adds none, as `Fit.loop`
asks, is not proved for this list. -/
theorem charged_keeps (h : Conditions g) : RaisedStatementCore.Keeps g charged := by
  have join {xs ys : List RawExpr} : most g (xs ++ ys) = max (most g xs) (most g ys) := by
    induction xs with
    | nil => exact (Nat.zero_max _).symm
    | cons x xs ih => simp only [List.cons_append, most, ih, Nat.max_assoc]
  intro s s' run
  have base := roots_keeps h s s' run
  have low := StatementCodings.uncheck_le (statements h)
  have up {f as bs} (le : most g as ≤ most g bs) : most g [.call f as] ≤ most g [.call f bs] :=
    Nat.max_le.mpr ⟨Nat.le_trans (h.call _ _ _ le) (Nat.le_max_left _ _), Nat.zero_le _⟩
  unfold charged; rw [join, join]
  refine Nat.max_le.mpr ⟨Nat.le_trans base (Nat.le_max_left _ _), Nat.le_trans ?_ (Nat.le_max_right _ _)⟩
  cases s
  case revertErr f as =>
    rw [uncheckStmts.eq_def] at run
    simp only [RawStmt.mapExprsM, bind_assoc, pure_bind] at run
    obtain ⟨_, ha, run⟩ := bind_ok run; obtain ⟨_, _, run⟩ := bind_ok run; cases run
    exact up (up (up (maps low ha)))
  case requireErr c f as =>
    rw [uncheckStmts.eq_def] at run
    simp only [RawStmt.mapExprsM, bind_assoc, pure_bind] at run
    obtain ⟨_, hc, run⟩ := bind_ok run; obtain ⟨_, ha, run⟩ := bind_ok run; obtain ⟨_, _, run⟩ := bind_ok run; cases run
    have := low _ _ hc; have := maps low ha
    exact up (up (up (up (up (by simp only [most]; omega)))))
  all_goals
    try cases ‹OFMode›
    all_goals
      rw [uncheckStmts.eq_def] at run
      simp only [RawStmt.mapExprsM, bind_assoc, pure_bind] at run
      first
        | (cases run; done)
        | (repeat' (obtain ⟨_, _, next⟩ := bind_ok run; clear run; have run := next; clear next)
           cases run; exact Nat.zero_le _)

section Repaired
open HoistBuiltinDecreases (OutputsWithin)
open RaisedStatementErrors (RequireSite RevertSite)
variable [FreshNames] {c : RawExpr} {j : Call} {sc' : ElabScope} {st : ECtx × Nat}
/-- **What makes the added calls cost more**: two calls of `#callValue` cost more than what they hold, and a call more than one of the
same name on arguments that cost less, each above the floor. -/
structure Steep (g : RawExpr → Nat) (k : Nat) : Prop where
  holds : ∀ as, max k (most g as) < g (held [held as])
  call : ∀ f as bs, max k (most g as) < most g bs → max k (g (.call f as)) < g (.call f bs)
omit [FreshNames] in
private theorem revert_eq : weighAt charged g (.revertErr f as) = max (most g as) (g (.call f [held [held as]])) := by
  simp [weighAt, RawStmt.flatMapDeep_eq, charged, roots, errorCalls, peak, RawStmt.exprs, RawStmt.blocks, most]
omit [FreshNames] in
private theorem require_eq : weighAt charged g (.requireErr c f as) =
    max (most g (c :: as)) (g (.call f [held [held [held [held (c :: as)]]]])) := by
  simp [weighAt, RawStmt.flatMapDeep_eq, charged, roots, errorCalls, peak, RawStmt.exprs, RawStmt.blocks, most]
/-- **With the added calls no request of the two error statements rises**, at any `Fit`, and each drops, above the floor, where `g` is
`Steep`. -/
theorem errors_low {K : DecodeKnot C} (F : Fit R charged g k sc) (within : OutputsWithin R K)
    (site : (∃ f as, j = .stmt (.revertErr f as) ∧ RevertSite C R K f as sc i sc') ∨
      ∃ c f as st, j = .stmt (.requireErr c f as) ∧ RequireSite C R c f as sc st i sc') :
    ask charged g i ≤ ask charged g j ∧ (Steep g k → max k (ask charged g i) < ask charged g j) := by
  have hold {xs} : most g xs ≤ g (held xs) := F.part (.call _ xs)
  have mono {xs ys} (h : most g xs ≤ most g ys) : g (held [held xs]) ≤ g (held [held ys]) :=
    F.call _ _ _ (Nat.max_le.mpr ⟨Nat.le_trans (F.call _ _ _ h) (Nat.le_max_left _ _), Nat.zero_le _⟩)
  rcases site with ⟨f, as, rfl, site⟩ | ⟨c, f, as, st, rfl, site⟩ <;> change _ ≤ weighAt charged g _ ∧ (_ → _ < weighAt charged g _)
  · have low := (F.revert_site within site).2
    rw [revert_eq]; refine ⟨by omega, fun S => ?_⟩
    have := S.holds as; have := F.mem (e := .call f [held [held as]]) (.head _); omega
  · have one := hold (xs := c :: as); have two := hold (xs := [held (c :: as)]); have three := hold (xs := [held [held (c :: as)]])
    have four := hold (xs := [held [held [held (c :: as)]]])
    have top := F.mem (e := .call f [held [held [held [held (c :: as)]]]]) (.head _)
    have args : most g as ≤ most g (c :: as) := Nat.le_max_right _ _
    rw [require_eq]; simp only [most, Nat.max_zero] at one two three four args ⊢
    constructor
    · refine F.require_site site (Nat.le_max_left _ _) (fun _ => Nat.le_trans (F.call _ _ _ ?_) (Nat.le_max_right _ _)) fun bs low => ?_
      · simp only [most]; omega
      · rw [revert_eq]
        have : g (held [held bs]) ≤ g (held [held (c :: as)]) := mono low
        have := F.call f [held [held [held [held (c :: as)]]]] [held [held bs]] (by simp only [most]; omega)
        simp only [most] at low; omega
    · intro S
      have base := S.holds (c :: as); have next := S.holds [held [held (c :: as)]]
      simp only [most, Nat.max_zero] at base next
      suffices ask charged g i ≤ g (.call f [held [held [held [held (c :: as)]]]]) - 1 by omega
      have under {xs} (low : max k (most g xs) < g (held [held [held [held (c :: as)]]])) :
          max k (g (.call f xs)) < g (.call f [held [held [held [held (c :: as)]]]]) :=
        S.call f xs _ (by simp only [most, Nat.max_zero]; exact low)
      refine F.require_site site (by simp only [most]; omega) (fun _ => ?_) fun bs low => ?_
      · have := under (xs := as) (by omega); omega
      · have : g (held [held bs]) ≤ g (held [held (c :: as)]) := mono low
        have := under (xs := [held [held bs]]) (by simp only [most]; omega)
        rw [revert_eq]; simp only [most] at low; omega
omit [FreshNames] in
/-- **`calls` is `Steep`.** -/
theorem calls_steep : Steep (due (Spared sc) (DispatchReserve.charge (· = callValueName) 3
    (SlicePayment.sliced LoopPayment.hoistWeights.call))) 1 where
  holds as := by
    have out : ¬ Written callValueName := (DispatchReserve.callable_written callValueName · (.inl rfl))
    have three : DispatchReserve.charge (· = callValueName) 3 (SlicePayment.sliced LoopPayment.hoistWeights.call) callValueName = 3 := by
      simp only [DispatchReserve.charge, if_true]; decide
    have step m : max m 1 ≤ owed (Spared sc) (DispatchReserve.charge (· = callValueName) 3
        (SlicePayment.sliced LoopPayment.hoistWeights.call)) callValueName m ∧ (0 < m → 3 + m ≤ owed (Spared sc)
        (DispatchReserve.charge (· = callValueName) 3 (SlicePayment.sliced LoopPayment.hoistWeights.call)) callValueName m) := by
      unfold owed; rw [if_neg out, three]; split <;> omega
    simp only [due, dues, ← dues_most, Nat.max_zero]
    generalize dues _ _ as = m
    have one := step m; have two := (step _).2 (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right m 1)) one.1)
    omega
  call f as bs h := by
    simp only [due, ← dues_most, owed] at h ⊢
    repeat' split
    all_goals omega
/-- **The repair at the components**: with the added calls, `leading` rises at no request of the two error statements and `calls` drops
at each, so what follows them, such as `loops`, is not compared there. -/
theorem errors_drop {K : DecodeKnot C} (within : OutputsWithin R K) (calm : ∀ e a, R e a → a.hasIncDec = false)
    (site : (∃ f as, j = .stmt (.revertErr f as) ∧ RevertSite C R K f as sc i sc') ∨
      ∃ c f as st, j = .stmt (.requireErr c f as) ∧ RequireSite C R c f as sc st i sc') :
    leadingAt charged i sc' ≤ leadingAt charged j sc ∧ callsAt charged i sc' < callsAt charged j sc := by
  have ⟨F, H⟩ := fits charged_lists calm sc
  have ⟨u, d⟩ := measure_names (sc := sc) (sc' := sc') fun f => by
    rcases site with ⟨_, _, _, site⟩ | ⟨_, _, _, _, _, site⟩
    · rw [(F.revert_site within site).1]
    · cases site <;> rfl
  have low := (errors_low F within site).1; have less := (errors_low H within site).2 calls_steep
  simp only [compAt, u, d]; omega
/-- **So both premises of the landed families hold**, in every order that puts a request first where `leading` does not rise and `calls`
drops. -/
theorem errors_bounds {α : Type} [WellFoundedRelation α] [DecidableRel (WellFoundedRelation.rel (α := α))] {ρ : Call → ElabScope → α}
    (within : OutputsWithin R (knotWith (ElabV3.weightedRank C ρ) C)) (calm : ∀ e a, R e a → a.hasIncDec = false)
    (first : ∀ i j sc' sc, leadingAt charged i sc' ≤ leadingAt charged j sc → callsAt charged i sc' < callsAt charged j sc →
      WellFoundedRelation.rel (ρ i sc') (ρ j sc)) :
    StatementRevertErrorGeneralOrder.RevertErrorBounds C R ρ ∧
      ∀ c f as sc st, StatementRequireErrorGeneralOrder.Bounds C R ρ c f as sc st := by
  have revert {f as sc i sc'} (site : RevertSite C R (knotWith (ElabV3.weightedRank C ρ) C) f as sc i sc') :
      sc' = sc ∧ WellFoundedRelation.rel (ρ i sc') (ρ (.stmt (.revertErr f as)) sc) :=
    have low := errors_drop within calm (.inl ⟨_, _, rfl, site⟩)
    ⟨((fits charged_lists calm sc).1.revert_site within site).1, first _ _ _ _ low.1 low.2⟩
  have require {c f as sc st i sc'} (site : RequireSite C R c f as sc st i sc') :
      WellFoundedRelation.rel (ρ i sc') (ρ (.stmt (.requireErr c f as)) sc) :=
    have low := errors_drop within calm (.inr ⟨_, _, _, _, rfl, site⟩); first _ _ _ _ low.1 low.2
  exact ⟨{
      argument := fun _ _ _ _ _ run _ ha _ q => (revert (.argument run ha q)).2
      encode := fun _ _ _ _ _ run _ _ _ _ _ ready _ _ _ _ _ reached =>
        have ⟨same, low⟩ := revert (.encode run ready reached); same ▸ .right _ (same ▸ low)
      memory := fun _ _ _ _ _ run _ _ _ _ _ ready _ _ _ _ encoded shape _ _ _ _ _ reached =>
        have ⟨same, low⟩ := revert (.memory run ready encoded shape reached); same ▸ .right _ (same ▸ low) }, fun _ _ _ _ _ => {
      hoist := fun l p m q => require (.hoist ⟨_, l, p⟩ m q), branch := fun l p m => require (.branch ⟨_, l, p⟩ m)
      literal := fun l p m => require (.literal ⟨_, l, p⟩ m), holder := fun x l p m r => require (.holder x ⟨_, l, p⟩ m r)
      read := fun x l p m => require (.read x ⟨_, l, p⟩ m) }⟩
end Repaired
/-! ## Where a component rises with the landed list -/
section Rises
variable [FreshNames] {β : Type} [WellFoundedRelation β] {q : Call → ElabScope → β}
omit [FreshNames] in
private theorem rank_low {i j : Call} {sc' : ElabScope} (h : WellFoundedRelation.rel (EntryTailDispatch.rank q i sc') (EntryTailDispatch.rank q j sc)) :
    leading i sc' < leading j sc ∨ leading i sc' = leading j sc ∧ (calls i sc' < calls j sc ∨ calls i sc' = calls j sc ∧ loops i sc' ≤ loops j sc) := by
  rcases Prod.lex_def.mp h with h | ⟨a, h⟩
  · exact .inl h
  rcases Prod.lex_def.mp h with h | ⟨b, h⟩
  · exact .inr ⟨a, .inl h⟩
  exact .inr ⟨a, .inr ⟨b, (Prod.lex_def.mp h).elim Nat.le_of_lt fun h => Nat.le_of_eq h.1⟩⟩
/-- The arguments of `string.concat(a, b)`. -/
private abbrev two : List RawExpr := [.name "a", .name "b"]
omit [FreshNames] in
/-- The due of a reason that no function in scope declares. -/
private theorem concat_two (free : ¬ Declared sc "string.concat") : due (fun _ => False) (coders sc) (.call "string.concat" two) = 2 := by
  have : sc.funs.all (·.1 != "string.concat") = true := by
    simp only [Declared, Bool.not_eq_true, List.any_eq_false, List.all_eq_true] at free ⊢; simpa [bne] using free
  have one : coders sc "string.concat" = 1 := by
    rw [EntryTailDispatch.coders, DispatchReserve.charge, if_neg (by simp [show ¬ "string.concat" = callValueName by decide])]
    simp only [LeadingCount.lead, LeadingCount.counted, CallCodings.coding, this,
      show LeadingCount.shares "string.concat" = [] by decide, show CallCodings.coders.contains "string.concat" = true by decide]; rfl
  simp [due, dues, owed, one, show ¬ Written "string.concat" from fun w => PassCodings.coding_unwritten w (by decide)]
omit [FreshNames] in
/-- **`leading` rises at `require(c, string.concat(a, b));`** from the statement to the hoist of its reason, for a `c` that costs nothing
and no function in scope of that name, so the rank does not drop. -/
theorem reason_rises (free : ¬ Declared sc "string.concat") :
    leading (.stmt (.requireErr (.name "c") "string.concat" two)) sc < leading (.hoist (.call "string.concat" two)) sc ∧
    ¬ WellFoundedRelation.rel (EntryTailDispatch.rank q (.hoist (.call "string.concat" two)) sc)
      (EntryTailDispatch.rank q (.stmt (.requireErr (.name "c") "string.concat" two)) sc) := by
  have : leading (.hoist (.call "string.concat" two)) sc = 1 := by simp only [leading, comp, concat_two free]
  have : leading (.stmt (.requireErr (.name "c") "string.concat" two)) sc = 0 := by
    simp [leading, comp, weigh, RawStmt.flatMapDeep_eq, RawStmt.exprs, RawStmt.blocks, roots, peak, most, due]
  exact ⟨by omega, fun low => by have := rank_low low; omega⟩
omit [FreshNames] in
/-- **`leading` rises at a send that declares its flag**, if the flag is no name, to the write of the flag: the statement does not list a
declared flag among its expressions. This is why `Asks.flag` asks for a name. -/
theorem flag_rises (free : ¬ Declared sc "string.concat") (T : RawTy) (b all : Bool) :
    leading (.stmt (.send (some T) (.call "string.concat" two) (.name "r") (.name "a") all)) sc <
      leading (.stmt (.assign (.call "string.concat" two) (.bool b))) sc := by
  have : 1 ≤ leading (.stmt (.assign (.call "string.concat" two) (.bool b))) sc :=
    Nat.le_sub_of_add_le (Nat.le_trans (Nat.le_of_eq (concat_two free).symm) (own_le (r := roots) (.head _)))
  have : leading (.stmt (.send (some T) (.call "string.concat" two) (.name "r") (.name "a") all)) sc = 0 := by
    simp [leading, comp, weigh, RawStmt.flatMapDeep_eq, RawStmt.exprs, RawStmt.blocks, roots, peak, most, due]
  omega
/-- After `bool c; string memory a = "a"; string memory b = "a";` production asks for that hoist at that statement: every other request is
answered by production's own arms. This is a run, no proof. -/
private def asked : Option String :=
  let C : Contract := { vars := [] }
  match (do
    let _ ← elabStmtsP C (.decl (.named "bool") "c" none ::
      ["a", "b"].map fun x => .declMemory (.named "string") x (some (.call "string" [.bytesLit [97]])))
    knotF C (fun
      | .hoist (.call "string.concat" [.name "a", .name "b"]) => throw "reached"
      | .hoist e => Solidity.hoist C e
      | .stmt s => elabStmtP C s
      | .callRet f as res w t c rn sf => elabCallRet C f as res w t c rn sf)
      (.stmt (.requireErr (.name "c") "string.concat" two))) { funs := [] } ([], 0) {} with
  | .ok _ => none | .error e => some e
#guard asked == some "reached"
omit [FreshNames] in
/-- **`loops` rises at `revert f(x, …);`** on names, to any statement with a source loop, such as one that an encoder writes, where `leading`
and `calls` cannot drop. So the rank does not drop. -/
theorem encoder_rises (loop : 0 < ElabLoopMeasure.stmtCount t) (names : ∀ a ∈ as, ∃ x, a = .name x) :
    loops (.stmt (.revertErr f as)) sc < loops (.stmt t) sc ∧
    ¬ WellFoundedRelation.rel (EntryTailDispatch.rank q (.stmt t) sc) (EntryTailDispatch.rank q (.stmt (.revertErr f as)) sc) := by
  have none {g : RawExpr → Nat} (h : ∀ x, g (.name x) = 0) : most g as = 0 := Nat.le_zero.mp (most_le.mpr fun a ha => by
    obtain ⟨x, rfl⟩ := names a ha; exact Nat.le_of_eq (h x))
  have parent {g : RawExpr → Nat} (h : ∀ x, g (.name x) = 0) : weigh g (.revertErr f as) = 0 := by
    simp [weigh, RawStmt.flatMapDeep_eq, RawStmt.exprs, RawStmt.blocks, roots, peak, most, none h]
  have one : leading (.stmt (.revertErr f as)) sc = 0 := by simp [leading, comp, parent, due]
  have two : calls (.stmt (.revertErr f as)) sc = 0 := by simp [calls, comp, parent, due]
  have three : loops (.stmt (.revertErr f as)) sc = 0 := by
    have : most (SlicePayment.cost fun _ => 0) as = 0 := none fun _ => rfl
    simpa [loops, SlicePayment.paymentAt, SlicePayment.stmtCost, ElabLoopMeasure.stmtCount, peak, RawStmt.exprs] using this
  have more : 0 < loops (.stmt t) sc := Nat.lt_of_lt_of_le loop (Nat.le_add_left _ _)
  exact ⟨by omega, fun low => by have := rank_low low; omega⟩
end Rises

/-! ## The third component -/
section Loops
open DispatchReserve (raised value scheme)
open StatementLexLift (stays_nat_iff)
open LoopPaymentCharges (OutputsKeep)
/-- The scheme of `loops`: every charge is zero. -/
private abbrev zero : ElabScope → DispatchReserve.Scheme := fun _ => scheme (fun _ => 0) (fun _ => 0) .payment
private theorem zero_raised : raised (fun _ => False) 0 (fun _ _ => 0) .payment = zero := by
  funext _; simp only [raised, Nat.max_self]; congr 1; funext f; simp [DispatchReserve.charge]
/-- **`loops` rises at none of the requests of `Asks`**, if hoisting adds no `**`, but for `b.push() **= r;`, where it can
(`RaisedStatementWrites.push_power_rises`). -/
theorem Asks.loops_stays [FreshNames] {sc' : ElabScope} (keep : OutputsKeep (fun _ => 0) R)
    (power : ∀ b r, s ≠ .pushOpAssign .pow b r) (h : Asks C R sc s i) : loops i sc' ≤ loops (.stmt s) sc := by
  rw [show loops i sc' = loops i sc by cases i <;> rfl]
  have free : PassPaymentCharges.FreeWrites fun _ => 0 := ⟨fun _ _ _ => rfl⟩
  have passes {Γ s s'} (prep : Prepared C sc Γ s s') := PassPaymentCharges.prepared_peak free prep
  have same : loops = value zero := (DispatchReserve.value_payment _).symm
  have request {e i} (q : Requests C R e i) : loops i sc ≤ SlicePayment.cost (fun _ => 0) e :=
    stays_nat_iff.mp (LoopPaymentCharges.requests_stays (sc := sc) (sc' := sc) rfl keep q)
  have own {Γ s s' e} (prep : Prepared C sc Γ s s') (he : e ∈ s'.exprs) : SlicePayment.cost (fun _ => 0) e ≤ loops (.stmt s) sc :=
    Nat.le_trans ((peak_le.mp (passes prep)).1 e he) (Nat.le_add_right _ _)
  have leaf {s n} (count : ElabLoopMeasure.stmtCount s = 0) (blocks : s.blocks = [])
      (all : ∀ e ∈ s.exprs, SlicePayment.cost (fun _ => 0) e ≤ n) : loops (.stmt s) sc ≤ n := by
    refine Nat.le_trans (Nat.le_of_eq (congrArg (peak _ s + ·) count)) (peak_le.mpr ⟨all, by simp [blocks]⟩)
  have init : RaisedStatementInit.Admits C R (fun _ => False) (zero sc) sc ∧
      RaisedStatementInit.Reads C R (value zero) (zero sc) sc := by
    have := RaisedStatementInit.raised_premises (C := C) (R := R) (K := fun _ => False) (r := 0) (u := fun _ _ => 0) (p := .payment)
      (sc := sc) (fun _ _ => id) (fun _ _ => rfl) (fun _ => Nat.le_refl _) (by rw [zero_raised]; exact keep)
    rwa [zero_raised] at this
  have calls : EntryStatementCalls.Suits R (fun _ _ => 0) .payment sc := ⟨fun _ _ => rfl, fun _ => Nat.le_refl _, keep⟩
  cases h with
  | nested hb ht => exact stays_nat_iff.mp (LoopPaymentCharges.nested_stays (sc := sc) (sc' := sc) hb ht)
  | unchecked run ht => exact stays_nat_iff.mp (LoopPaymentCharges.unchecked_stays _ _ sc run _ ht)
  | lowered source prep low ht =>
    have less := StatementLoopLowerReserve.lowers_payment (fun _ _ => 0) (fun _ _ => 0) (StatementLoopLowerReserve.prepared_loop source prep) low _ ht
    rw [same]; exact Nat.le_of_lt (Nat.lt_of_lt_of_le less
      (StatementLoopPrepareReserve.value_prepared (S := zero) source (PassPaymentCharges.passes_keep free sc _) prep))
  | clause prep he q =>
    refine Nat.le_trans (request q) (clauses_le (g := SlicePayment.cost fun _ => 0) (fun ha hb => ?_) (fun _ => Nat.zero_le _) (fun ds d hd => ?_)
      (fun _ h => own prep h) _ he)
    · exact Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) (Nat.max_le.mpr ⟨ha, hb⟩)
    · exact ElabV3.part_potential_le _ (.tuple ds) d hd
  | own prep he q => exact Nat.le_trans (request q) (own prep he)
  | write h =>
    have := RaisedStatementWrites.site_le (RaisedStatementWrites.raised_meets (C := C) (Rel := R) (K := fun _ => False) (r := 0) (u := fun _ _ => 0)
      ⟨fun _ _ => id, fun _ _ _ => rfl, fun _ _ => Nat.le_refl _⟩ .payment (by rw [zero_raised]; exact fun _ => keep))
      (fun _ _ _ _ _ _ _ _ _ _ => by rw [zero_raised]; exact Nat.le_refl _) (fun b r eq => absurd eq (power b r)) h
    rw [zero_raised] at this; rw [same]; exact this
  | memory h => rw [same]; exact RaisedStatementInit.memory_le init.1 init.2 (fun _ _ _ _ => Nat.le_refl _) h
  | sliceBase h => rw [same]; exact RaisedStatementInit.sliceBase_le init.1 init.2 (fun _ _ _ _ => Nat.le_refl _) h
  | storage h => rw [same]; exact RaisedStatementInit.storage_le init.1 init.2 (fun _ _ _ _ => Nat.le_refl _) h
  | push m h => rw [same]; exact EntryStatementPush.Suits.le (.refl zero) (p := .payment) ⟨⟨_, _, rfl⟩, fun _ => Nat.le_refl _, fun _ _ => rfl, keep⟩ m h
  | named h => rw [same]; exact calls.named_le h
  | discarded c prep ha q =>
    rw [same]; exact Nat.le_trans (calls.request q) (Nat.le_trans (EntryStatementCalls.cost_le ha) ((calls.computed c).1 _ prep))
  | argument c prep ha q =>
    rw [same]; exact Nat.le_trans (calls.request q) (Nat.le_trans (EntryStatementCalls.cost_le ha)
      (Nat.le_trans (Nat.le_add_left _ _) ((calls.computed c).2 _ prep)))
  | result _ _ _ _ _ _ c prep h =>
    rw [same, EntryStatementCalls.callRet_value]
    exact Nat.le_trans (Nat.add_le_add_left (calls.prepared h) _) ((calls.computed c).2 _ prep)
  | «try» h => have := stays_nat_iff.mp (TryPushPaymentCharges.try_stays rfl keep (fun _ _ => passes) _ _ h); cases i <;> exact this
  | @flag _ T _ _ _ x' _ _ _ b prep name =>
    refine leaf rfl rfl (List.forall_mem_cons.mpr ⟨?_, List.forall_mem_singleton.mpr (Nat.zero_le _)⟩)
    cases T with
    | none => exact own prep (.head _)
    | some U => obtain ⟨z, rfl⟩ := name U rfl; exact Nat.zero_le _
  | @receive _ T _ _ _ _ _ _ _ _ _ _ _ _ _ _ prep out =>
    exact Nat.max_le.mpr ⟨Nat.le_trans (keep _ _ out) (own prep (by cases T <;> simp [RawStmt.exprs])), Nat.zero_le _⟩
  | tuple h =>
    rw [same]; exact RaisedStatementTuples.reached_le ⟨init.1.pays, fun p => init.1.passes _ _ _ p, fun q => init.2.request _ _ q, init.1.keep⟩
      (fun _ _ _ => Nat.le_refl _) h
end Loops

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
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryFloorStatement.Asks.low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Asks.low
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryFloorStatement.Asks.stays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Asks.stays
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryFloorStatement.sites_stay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sites_stay
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryFloorStatement.decode_stays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms decode_stays
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryFloorStatement.charged_tail' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms charged_tail
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryFloorStatement.charged_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms charged_keeps
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryFloorStatement.errors_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms errors_low
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryFloorStatement.errors_drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms errors_drop
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryFloorStatement.errors_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms errors_bounds
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryFloorStatement.reason_rises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms reason_rises
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryFloorStatement.flag_rises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms flag_rises
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryFloorStatement.encoder_rises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms encoder_rises
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryFloorStatement.Asks.loops_stays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Asks.loops_stays
end Solidity.ElabKnotLaws.RankClosed.EntryFloorStatement
