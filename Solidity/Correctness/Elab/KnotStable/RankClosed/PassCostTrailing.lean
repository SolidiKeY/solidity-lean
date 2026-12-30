import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Layered.Fn
import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Layered.Names
import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Layered.NarrowPass
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementOwnNested
import Solidity.Correctness.Elab.KnotStable.RankClosed.PassPaymentCharges
import Solidity.Correctness.Elab.KnotStable.RankClosed.PassCodings

/-!
# A component for the statement ties where the passes raise the last component

Four passes (`orderNamed`, `fnPure`, `bytesPure`, `narrowPure`) prepare a statement before its expressions
are hoisted. `FreshCallValue.refined C` can rise there while the leading and payment components tie.

* **The ties are reached.** `tied` gives them at every `DispatchReserve.scheme` whose `Written` names are
  free, and `refined_rises` the rise: from `if (x[y] == b)` to the hoist of `uint8(#bytesIndex(x, y, 32))`
  (sites `own`, `hoistOwn`), and from `revert(arr[u + v])` and `require(c, arr[u + v])` in `unchecked` to the
  holder of `arr[(u + v) % 256]` (`data`, `held`). That production makes these requests is evaluated on one
  contract (`#guard`), not proved.
* **The repair at the sites** is `pending C`, between payment and `refined C` (`repaired`), lexicographically:
  revert data, the nesting `nest` of the nodes that count for a level, and the weight `layer` at the deepest
  level. It is not given in `Nat`, so it is no base component where one in `Nat` is asked for. It drops at
  all seven of `StatementOwnNested.Sites`, tie or not (`sites_fall`), and the repaired rank with it where the
  earlier components stay (`repaired_first`).
* **The transfers**: at a tie of the earlier components a drop of `refined C` stays a drop exactly where
  `pending C` does not rise (`repaired_iff`). It does not from a hoist to its `Requests` (`requests_stay`; a
  statement of `Generated` is below, `generated_falls`), to the `.callRet` of the hoisted call
  (`callRet_stays`) or from a statement to one of its blocks (`nested_stays`).
* **The obstruction**: it does rise from the hoist of `#bytesPrefix4(bytes(d))` to the first conditional that
  its arm generates, where `refined C` drops (`prefix_rises`). So `repaired` is no rank for the whole
  elaborator: a component before `refined C` must not rise there. The statements that the other call arms
  generate and lowered loops are not decided.

The premise `Passes C`, the bounds of `fnPure` and `bytesPure`, holds (`passes`). Named premises: `keep`, that an admitted output does
not exceed its input in `Pass C 1`; `raw`, that hoisting a literal of `revertRaw` leaves nothing that
counts for a level. They are not proved of production, and they are finer than bounds on
`RankPotential.weight`. `Solidity.Goals.elabKernelTotal` is not proved.
-/
namespace Solidity.ElabKnotLaws.RankClosed.PassCostTrailing
open Semantics ElabV2 ElabAgree RankPotential StmtDecreases HoistCallTailDecreases
open ElabNarrowBounds (obs_pure obs_any)
open LoopCodings (most most_le peak peaks peak_le peaks_le)
open StatementLexLift (pair Stays rel_iff)
open FreshCallValue (refined)
open DispatchReserve (value scheme Scheme)
open StatementOwnNested (Sites)
/-- No rank: only `nest` and `layer` of `Pass` are used here. -/
@[reducible] def noRanks : Ranks := ⟨fun _ => 0, 0, 0, fun _ => rfl⟩
attribute [local instance] noRanks
mutual
theorem flat : ∀ e : RawExpr, codec e = 0
  | .num _ | .name _ | .bool _ | .env _ => rfl
  | .field a _ | .unop _ a | .incDec _ a | .newArr _ a => by simp [codec_eqs, flat a]
  | .index a b | .assign a b => by simp [codec_eqs, flat a, flat b]
  | .binop op a b | .opAssign op a b => by
    cases op <;> simp [codec_eqs, flat a, flat b, opRank, Ranks.power]
  | .ternary a b c | .modular _ a b c => by simp [codec_eqs, flat a, flat b, flat c]
  | .call _ as | .named _ _ as | .tuple as => by simp [codec_eqs, flats as, Ranks.call]
theorem flats : ∀ as : List RawExpr, codecs as = 0
  | [] => rfl
  | a :: as => by simp [codecs_eqs, flat a, flats as]
end
variable {C : Contract} {P : Nat} {R : RawExpr → RawExpr → Prop} {a b c v w e : RawExpr} {as bs : List RawExpr}
theorem pass (h : ∀ N, nest a ≤ N → nest b ≤ N ∧ layer C N b ≤ P * layer C N a) : Pass C P a b :=
  .of (by rw [flat, flat]; exact Nat.le_refl _) h
/-- Below the cutoff a list weighs nothing. -/
theorem layers_low {N : Nat} (h : nests as < N) : layers C N as = 0 :=
  Nat.le_zero.mp (layers_le.mpr fun _ ha =>
    Nat.le_of_eq (layer_low (Nat.lt_of_le_of_lt (nests_le.mp (Nat.le_refl _) _ ha) h)))
/-- `ElabNarrowBounds.Obs`: every value that `x` returns meets `Q`. -/
abbrev NarrowObs {α : Type} (x : Except String α) (Q : α → Prop) : Prop := ElabNarrowBounds.Obs x Q
/-- **Premises**: `fnPure` and `bytesPure` nest nothing deeper and multiply a weight by at most 1 and 8. -/
structure Passes [FreshNames] (C : Contract) : Prop where
  fn : ∀ Γ e, NarrowObs (fnPure C Γ e) (Pass C 1 e)
  bytes : ∀ Γ e, NarrowObs (bytesPure C Γ e) (Pass C 8 e)
/-- `v` nests no deeper than `a` and weighs at most `2` more: `a` or its widening. -/
def Wide (C : Contract) (a v : RawExpr) : Prop := nest v ≤ nest a ∧ ∀ N, layer C N v ≤ layer C N a + 2
/-- What a pass and a widening leave of `a`. -/
def Loose (C : Contract) (a v : RawExpr) : Prop :=
  nest v ≤ nest a ∧ ∀ N, nest a ≤ N → layer C N v ≤ 8 * layer C N a + 2
theorem Wide.loose (w : Wide C v e) (h : Pass C 8 a v) : Loose C a e :=
  ⟨Nat.le_trans w.1 (h _ (Nat.le_refl _)).1, fun N low => by have := w.2 N; have := (h N low).2.2; omega⟩

theorem obs_throw {α : Type} {Q : α → Prop} {m : String} : NarrowObs (throw m) Q := nofun
theorem obs_throw_bind {α β : Type} {m : String} {f : α → Except String β} {Q : β → Prop} :
    NarrowObs (throw m >>= f) Q := nofun
theorem widened [FreshNames] {Γ : ECtx} (n : Option Nat) (o v : RawExpr) :
    NarrowObs (toBytesAt? C Γ n o v) (Wide C v) := by
  have same : Wide C v v := ⟨Nat.le_refl _, fun _ => Nat.le_add_right ..⟩
  have wide (m l : Nat) : Wide C v (widenBytes m l v) := by
    have c : castName (tyName .uint (8 * l)) = true := cast_width .uint (.inr rfl) _
    refine ⟨by simp only [widenBytes, nest, nests, outer, c]; simp, fun N => ?_⟩
    have := layer_facts C N v
    simp only [widenBytes, nest, nests, layer, layers, gate, outer, c, Bool.true_or, if_true, Bool.false_eq_true,
      if_false]
    repeat' split
    all_goals omega
  have lit (k : Nat) : Wide C v (.num k) :=
    ⟨Nat.zero_le _, fun N => by simp only [layer, gate]; split <;> omega⟩
  unfold toBytesAt? toBytesAt
  repeat' first
    | with_reducible first | exact obs_throw | exact obs_throw_bind
    | rw [pure_bind]
    | with_reducible first | exact obs_pure same | exact obs_pure (lit _) | exact obs_pure (wide _ _)
    | with_reducible refine obs_any fun _ => ?_
    | dsimp only
    | split
theorem Loose.passed (h : Loose C a v) : Pass C 10 a v := pass fun N low => by
  have := h.1; have := h.2 N low; have := layer_facts C N v; have := layer_pos (C := C) (N := N) (e := a); omega
/-- Each expression of `s'` is what a pass left of one of `s`. -/
def From (C : Contract) (P : Nat) (s s' : RawStmt) : Prop :=
  ∀ v ∈ s'.exprs, ∃ e ∈ s.exprs, Pass C P e v
theorem From.trans {Q : Nat} {s s' t : RawStmt} (h : From C P s t) (k : From C Q t s') : From C (Q * P) s s' :=
  fun v hv => have ⟨m, hm, x⟩ := k v hv; have ⟨e, he, y⟩ := h m hm; ⟨e, he, y.trans x⟩
theorem mapped {s s' : RawStmt} {F : RawExpr → Except String RawExpr} (hP : 1 ≤ P)
    (hF : ∀ e, NarrowObs (F e) (Pass C P e)) (run : s.mapExprsM F = .ok s') : From C P s s' := fun v hv => by
  obtain ⟨e, he, rfl | step⟩ := RawStmt.mapExprsM_origin F s s' run v hv
  · exact ⟨_, he, (Pass.refl _).mono hP⟩
  · exact ⟨e, he, hF e v step⟩

section
variable [FreshNames] {Γ : ECtx} {sc : ElabScope} {s s' : RawStmt}
theorem bytesStmt_from (passes : Passes C) (run : bytesStmt C Γ s = .ok s') : From C 10 s s' := by
  unfold bytesStmt at run
  obtain ⟨mid, step, finish⟩ := StmtDecreases.bind_ok run
  have h := mapped (by decide) (passes.bytes Γ) step
  have old {x} (hx : x ∈ mid.exprs) : ∃ e ∈ s.exprs, Pass C 10 e x :=
    have ⟨e, he, p⟩ := h x hx; ⟨e, he, p.mono (by decide)⟩
  have new {n o x y} (hx : x ∈ mid.exprs) (hy : toBytesAt? C Γ n o x = .ok y) :
      ∃ e ∈ s.exprs, Pass C 10 e y :=
    have ⟨e, he, p⟩ := h x hx; ⟨e, he, ((widened _ _ _ y hy).loose p).passed⟩
  split at finish
  case h_5 => cases finish; exact fun _ => old
  all_goals
    obtain ⟨c, conv, ⟨⟩⟩ := StmtDecreases.bind_ok finish
    simp only [From, RawStmt.exprs, Option.toList_some, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true]
    first
      | exact ⟨old (by simp [RawStmt.exprs]), new (by simp [RawStmt.exprs]) conv⟩
      | exact new (by simp [RawStmt.exprs]) conv
/-- **Preparing a statement** nests its expressions no deeper, and multiplies a weight by at most 70. -/
theorem prepared_from (passes : Passes C) (run : Prepared C sc Γ s s') : From C 70 s s' := by
  obtain ⟨_, _, _, named, fns, bytes, narrow⟩ := run
  exact (((mapped (by decide) (orderNamed_pass C _) named).trans (mapped (by decide) (passes.fn Γ) fns)).trans
    (bytesStmt_from passes bytes)).trans (mapped (by decide) (narrowPure_pass C _ _) narrow)
end

/-! ## The component -/
mutual
/-- `2` where a statement holds a `requireReason`, `1` where it holds a `revertReason` or a `revertRaw` of
no literal. The statements of `Generated` hold none. -/
def alarm : RawStmt → Nat
  | .requireReason .. => 2
  | .revertReason _ => 1
  | .revertRaw m => if m.bytesLit?.isSome then 0 else 1
  | .ite _ t e => max (alarms t) (alarms e)
  | .unchecked b | .checked _ b | .block b | .whileLoop _ _ b | .doWhile _ b _ | .loop _ _ b => alarms b
  | .tryCall _ _ _ _ ok err _ pnc other => max (alarms ok) (max (alarms err) (max (alarms pnc) (alarms other)))
  | .forLoop _ i _ u b => max (alarms i) (max (alarms b) (alarms u))
  | _ => 0
def alarms : List RawStmt → Nat
  | [] => 0
  | s :: ss => max (alarm s) (alarms ss)
end
/-- What a request reads first: the `alarm` of a statement. -/
def data : Call → Nat
  | .stmt s => alarm s
  | _ => 0
/-- How deep a request nests the nodes that count for a level. -/
def turn : Call → Nat
  | .hoist e => nest e
  | .callRet f as .. => nest (.call f as)
  | .stmt s => peak nest s
/-- The weight at one level. A statement pays `71`: `70` for its own preparation, and one. -/
def load (C : Contract) (N : Nat) : Call → Nat
  | .hoist e => layer C N e
  | .callRet f as .. => layer C N (.call f as)
  | .stmt s => 71 * peak (layer C N) s + 1
/-- **The rewrites that are still to come**, as a lexicographic triple. -/
def pending (C : Contract) (i : Call) (_ : ElabScope) : (Nat × Nat) × Nat :=
  ((data i, turn i), load C (turn i) i)
/-- `i` is below `(d, N)` with weight `m` at the level `N`. -/
theorem pending_iff {i j : Call} {sc sc' : ElabScope} :
    WellFoundedRelation.rel (pending C i sc) (pending C j sc') ↔ data i < data j ∨ data i = data j ∧
      (turn i < turn j ∨ turn i = turn j ∧ load C (turn j) i < load C (turn j) j) := by
  show Prod.Lex (Prod.Lex _ _) _ _ _ ↔ _
  simp only [Prod.lex_def, pending, Prod.mk.injEq]
  show (data i < data j ∨ data i = data j ∧ turn i < turn j) ∨ _ ∧ load C _ i < load C _ j ↔ _
  by_cases k : turn i = turn j <;> (try rw [k]) <;> omega
/-- Parts that do not rise in turn do not rise together. -/
theorem stays_of {i j : Call} {sc sc' : ElabScope} (d : data i ≤ data j)
    (n : data i = data j → turn i ≤ turn j) (l : data i = data j → turn i = turn j → load C (turn j) i ≤ load C (turn j) j) :
    Stays (pending C) i sc (pending C j sc') := by
  by_cases e : data i = data j ∧ turn i = turn j ∧ load C (turn j) i = load C (turn j) j
  · exact .inr (by simp only [pending, e])
  · exact .inl (pending_iff.mpr (by omega))
theorem part_le {a e : RawExpr} (h : a ∈ e.parts) :
    nest a ≤ nest e ∧ layer C (nest e) a ≤ layer C (nest e) e := by
  have many (as : List RawExpr) (h : a ∈ as) (N) : nest a ≤ nests as ∧ layer C N a ≤ layers C N as :=
    ⟨nests_le.mp (Nat.le_refl _) a h, layers_le.mp (Nat.le_refl _) a h⟩
  have m := many _ h (nest e); have f := layer_facts C (nest e) a
  revert m f; generalize hN : nest e = N
  cases e <;> simp only [RawExpr.parts, nests, layers, nest] at hN ⊢ <;> intro m f <;>
    simp only [layer, gate] <;> repeat' split
  all_goals omega

/-- Compare a generated statement with its hoist: first the levels, then the weights at the top one. -/
local macro "settle" : tactic => `(tactic|
  (simp only [data, alarm, alarms, turn, load, peak, peaks, most, RawStmt.exprs, RawLoopSpec.exprs,
     Option.toList_some, Option.toList_none, List.nil_append, List.append_nil, List.map_nil, List.flatMap_nil,
     List.flatten_nil, nest, nests, outer, Nat.max_zero, Nat.zero_max, Nat.zero_add, Nat.max_self,
     Bool.false_eq_true, if_false, if_true, true_and] at *
   try omega))
theorem or_tie {t m x y : Nat} (le : t ≤ m) (tie : t = m → x < y) : t < m ∨ t = m ∧ x < y :=
  (Nat.lt_or_eq_of_le le).imp_right fun h => ⟨h, tie h⟩
/-- A byte literal is a request of one level, and costs little there. -/
theorem lit_eq (bs : List Nat) : nest (.bytesLit bs) = 1 ∧ layer C 1 (.bytesLit bs) = 1024 ∧
    (RawExpr.bytesLit bs).bytesLit?.isSome = true := by
  have f : castName bytesLitName = false := builtin_plain (by decide)
  have h : hashName bytesLitName = false := builtin_open (by decide)
  have z : nests (bs.map RawExpr.num) = 0 := Nat.le_zero.mp (nests_le.mpr (by simp [nest]))
  have y : layers C 1 (bs.map RawExpr.num) = 0 := layers_low (by omega)
  refine ⟨by simp [RawExpr.bytesLit, nest, f, h, z], by simp [RawExpr.bytesLit, layer, seat, gate, f, h, z, y,
    show bytesLitName ≠ bytesIndexName by decide], ?_⟩
  simp only [RawExpr.bytesLit, RawExpr.bytesLit?, beq_self_eq_true, if_true]
  clear z y
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨_, ih⟩ := Option.isSome_iff_exists.mp ih; rw [List.map_cons, List.mapM_cons, ih]; rfl
/-- **A statement that hoisting `e` generates is below that hoist**, if hoisting a part gives no more. -/
theorem generated_falls (keep : ∀ e v, R e v → Pass C 1 e v) {s : RawStmt} (g : Generated R e s)
    (sc sc' : ElabScope) : WellFoundedRelation.rel (pending C (.stmt s) sc) (pending C (.hoist e) sc') := by
  have out {a a'} (o : Output R a a') : nest a' ≤ nest a := by
    exact o.elim (fun ⟨_, h⟩ => h ▸ Nat.zero_le _) fun o => (keep _ _ o _ (Nat.le_refl _)).1
  refine pending_iff.mpr (.inr ?_)
  cases g with
  | @power a b a' b' s T r i ha hb hs =>
    have := out ha; have := out hb
    obtain ⟨bs, hbs⟩ : ∃ bs, bs = (encodePanic 0x11).map UInt8.toNat := ⟨_, rfl⟩
    rw [powerBlock, ← hbs] at hs
    have ⟨x, y, z⟩ := lit_eq (C := C) bs
    generalize RawExpr.bytesLit bs = p at hs x y z
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> settle
    · refine ⟨by simp [z], or_tie (by omega) fun tie => ?_⟩
      rw [show 1 + max (nest a) (nest b) = 1 by omega]
      simp [layer, outer, nest, gate, y, show nest a' = 0 by omega, show nest b' = 0 by omega]
      omega
  | @shortCircuit op a b a' s x short ha hs =>
    have := (keep _ _ ha _ (Nat.le_refl _)).1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    cases op <;> cases short <;> rcases hs with rfl | rfl <;>
      (try simp only [show (BinOp.and == BinOp.and) = true from rfl,
        show (BinOp.or == BinOp.and) = false from rfl]) <;> settle
  | @ternary c a b c' s T x hc hs =>
    have := (keep _ _ hc _ (Nat.le_refl _)).1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> settle <;> refine or_tie (by omega) fun _ => ?_ <;>
      generalize hN : max (nest c) (max (nest a) (nest b)) = N at * <;>
      (have := (keep _ _ hc N (by omega)).2.2; have := layer_facts C N a; have := layer_facts C N b
       simp only [layer, gate, hN, Nat.lt_irrefl, if_false]; repeat' split
       all_goals omega)
  | assign o => have := out o; settle
  | opAssign => settle
/-- `i` holds no computed revert data and does not exceed the hoist of `e`. -/
def Under (C : Contract) (i : Call) (e : RawExpr) : Prop :=
  data i = 0 ∧ turn i ≤ nest e ∧ (turn i = nest e → load C (nest e) i ≤ layer C (nest e) e)
/-- Whatever hoisting `e` requests does not exceed that hoist. -/
theorem requests_under (keep : ∀ e v, R e v → Pass C 1 e v) {i : Call}
    (q : Requests C R e i) : Under C i e := by
  induction q with
  | call => exact ⟨rfl, Nat.le_refl _, fun _ => Nat.le_refl _⟩
  | named f ns args =>
    generalize ho : List.map _ _ = outs
    have size : outs.length = (C.structFields f).length := by simp [← ho]
    have low : nests outs ≤ nests args := nests_le.mpr fun a ha => by
      rw [← ho] at ha
      obtain ⟨g, _, rfl⟩ := List.mem_map.mp ha
      cases h : lookupBy g (ns.zip args) with
      | none => exact Nat.zero_le _
      | some a => exact nests_le.mp (Nat.le_refl _) _ (List.of_mem_zip (lookupBy_eq_some_mem h)).2
    refine ⟨rfl, by simp only [turn, nest]; split <;> omega, fun _ => ?_⟩
    have z : layers C (1 + nests args) outs = 0 := layers_low (by omega)
    have m := seat_mono C f (n := outs.length) (m := max ns.length (C.structFields f).length) (by omega)
    have hash (h : hashName f = true) : 8192 ≤ seat C f outs.length := by
      have x : f ≠ bytesIndexName := fun e => by rw [e, index_plain.2] at h; cases h
      have y : f ≠ bytesLitName := fun e => by rw [e, builtin_open (by decide)] at h; cases h
      have := Nat.mul_pos (n := unit C) (by unfold unit; omega)
        (Nat.pow_pos (n := ElabCallHeight.cost f) (show 0 < 4096 by decide))
      simp only [seat, x, y, if_false, Nat.pow_succ, ← Nat.mul_assoc]; omega
    have := seat_pos C f outs.length
    simp only [load, nest, layer, gate, z, Nat.lt_irrefl, if_false]
    repeat' split
    all_goals first | omega | (have := hash ‹_›; omega)
  | @operand e a i ha _ ih =>
    have ⟨n, l⟩ := part_le (C := C) (a := a) (e := e) (by cases e <;> simp_all [operands, RawExpr.parts])
    refine ⟨ih.1, Nat.le_trans ih.2.1 n, fun tie => ?_⟩
    have same : nest a = nest e := by have := ih.2.1; omega
    exact Nat.le_trans (same ▸ ih.2.2 (by omega)) l
  | @generated e s g =>
    have := pending_iff.mp (generated_falls keep g { funs := [] } { funs := [] })
    simp only [data, turn, load] at this
    exact ⟨by simp only [data]; omega, by simp only [turn]; omega, fun t => by simp only [turn, load] at *; omega⟩

variable {sc sc' : ElabScope} {i j : Call}
/-- **The `Requests` of a hoist** do not rise. Those of the call arms are not among them (`prefix_rises`). -/
theorem requests_stay (keep : ∀ e v, R e v → Pass C 1 e v) {i : Call} (q : Requests C R e i) :
    Stays (pending C) i sc (pending C (.hoist e) sc') := by
  have ⟨d, n, l⟩ := requests_under keep q; exact stays_of (Nat.le_of_eq d) (fun _ => n) fun _ => l
/-- **To the `.callRet` of the hoisted call** nothing changes. -/
theorem callRet_stays (f : String) (as : List RawExpr) (res w t c r s) :
    Stays (pending C) (.callRet f as res w t c r s) sc (pending C (.hoist (.call f as)) sc') := .inr rfl
/-- **To a statement of a block** the pending rewrites do not rise, at any scopes. -/
theorem nested_stays {s t : RawStmt} {b : List RawStmt} (hb : b ∈ s.blocks) (ht : t ∈ b) :
    Stays (pending C) (.stmt t) sc' (pending C (.stmt s) sc) := by
  have inner (g) : peak g t ≤ peak g s := TryPushCodings.peak_child hb ht
  have mem {b : List RawStmt} (ht : t ∈ b) : alarm t ≤ alarms b := by
    induction ht <;> simp only [alarms] <;> omega
  have a : alarm t ≤ alarm s := by
    cases s <;> simp only [RawStmt.blocks, List.mem_cons, List.not_mem_nil, or_false] at hb <;>
      (try rcases hb with rfl | hb) <;> (try rcases hb with rfl | hb) <;> (try rcases hb with rfl | rfl) <;>
      (try subst hb) <;> (try cases hb) <;> have := mem ht <;> simp only [alarm] <;> omega
  exact stays_of a (fun _ => inner nest) fun _ _ =>
    Nat.succ_le_succ (Nat.mul_le_mul_left 71 (inner (layer C (peak nest s))))
/-- The earlier components `d`, then the rewrites that are still to come, then `refined C`. -/
abbrev repaired {α : Type} [WellFoundedRelation α] (C : Contract) (d : Call → ElabScope → α) :=
  pair (fun i sc => (d i sc, pending C i sc)) (refined C)
theorem irrefl {α : Type} [w : WellFoundedRelation α] (x : α) : ¬w.rel x x := fun h =>
  (w.wf.apply x).rec (motive := fun y _ => w.rel y y → False) (fun _ _ ih h => ih _ h h) h
/-- **What stands before the pending rewrites only has to stay.** -/
theorem repaired_first {α : Type} [WellFoundedRelation α] {d : Call → ElabScope → α}
    (h : Stays d i sc (d j sc')) (low : WellFoundedRelation.rel (pending C i sc) (pending C j sc')) :
    WellFoundedRelation.rel (repaired C d i sc) (repaired C d j sc') :=
  rel_iff.mpr (.inl (Prod.lex_def.mpr (h.imp_right (⟨·, low⟩))))
/-- **The transfer**: where the earlier components tie and `refined C` drops, the repaired rank drops exactly
if the pending rewrites do not rise. -/
theorem repaired_iff {α : Type} [WellFoundedRelation α] {d : Call → ElabScope → α}
    (tie : d i sc = d j sc') (low : refined C i sc < refined C j sc') :
    WellFoundedRelation.rel (repaired C d i sc) (repaired C d j sc') ↔
      Stays (pending C) i sc (pending C j sc') := by
  refine rel_iff.trans ⟨?_, ?_⟩
  · rintro (h | ⟨h, -⟩)
    · rcases Prod.lex_def.mp h with h | ⟨-, h⟩
      · exact absurd (show WellFoundedRelation.rel (d i sc) (d j sc') from h) (tie ▸ irrefl _)
      · exact .inl h
    · exact .inr (congrArg Prod.snd h)
  · rintro (h | h)
    · exact .inl (Prod.lex_def.mpr (.inr ⟨tie, h⟩))
    · exact .inr ⟨Prod.ext tie h, low⟩

section
variable [FreshNames] {Γ : ECtx} {s s' : RawStmt} {S : RawStmt → Prop}

/-- What an expression of the prepared statement requests is strictly below the statement. -/
theorem under_falls (passes : Passes C) (prep : Prepared C sc Γ s s') (he : e ∈ s'.exprs) {i : Call}
    (h : Under C i e) : WellFoundedRelation.rel (pending C i sc) (pending C (.stmt s) sc) := by
  obtain ⟨x, hx, p⟩ := prepared_from passes prep e he
  have top (g) : g x ≤ peak g s := (peak_le.mp (Nat.le_refl (peak g s))).1 x hx; have n := top nest
  have m := (p _ (Nat.le_refl _)).1
  refine pending_iff.mpr ?_
  show data i < alarm s ∨ data i = alarm s ∧ (turn i < peak nest s ∨ turn i = peak nest s ∧ _ < 71 * _ + 1)
  have d := h.1; have := h.2.1
  refine (Nat.eq_zero_or_pos (alarm s)).symm.imp (by omega) fun z => ⟨by omega, or_tie (by omega) fun tie => ?_⟩
  have same : nest e = peak nest s := by omega
  have l := h.2.2 (by omega); have w := (p (peak nest s) (by omega)).2.2; have := top (layer C (peak nest s))
  show load C (peak nest s) i < 71 * peak (layer C (peak nest s)) s + 1
  rw [same] at l; omega
/-- **The seven sites fall in the pending rewrites alone**, whatever stands before and after them. -/
theorem sites_fall (passes : Passes C) (keep : ∀ e v, R e v → Pass C 1 e v)
    (raw : ∀ m m' v Γ sc, S (.revertRaw m) → m.bytesLit?.isSome = true →
      Prepared C sc Γ (.revertRaw m) (.revertRaw m') → R m' v → nest v = 0) :
    Sites C R S fun i sc s sc' => WellFoundedRelation.rel (pending C i sc) (pending C (.stmt s) sc') where
  own _ _ _ _ _ prep e he _ r hr := under_falls passes prep he
    (requests_under (R := Eq) (fun _ _ h => h ▸ .refl _) (ReceiverPushDecreases.requests_mem e r hr))
  hoistOwn _ _ _ _ _ _ prep _ he _ req := under_falls passes prep he (requests_under keep req)
  message c m sc := pending_iff.mpr (.inr ⟨rfl, or_tie (Nat.zero_le _) fun tie => by
    have := layer_pos (C := C) (N := peak nest (.requireMsg c m)) (e := c) (by simp [peak, most, RawStmt.exprs])
    simp only [load, peak, most, RawStmt.exprs, turn] at *; omega⟩)
  reason _ _ _ _ _ _ _ _ := pending_iff.mpr (.inl (Nat.lt_succ_self 1))
  data w form m m' v x Γ sc chosen prep out := pending_iff.mpr (by
    rcases form with rfl | rfl
    · exact .inl Nat.zero_lt_one
    · by_cases lit : m.bytesLit?.isSome
      · refine .inr ⟨by simp [data, alarm, lit], .inl ?_⟩
        have z := raw m m' v Γ sc chosen lit prep out
        obtain ⟨as, rfl⟩ : ∃ as, m = .call bytesLitName as := by
          unfold RawExpr.bytesLit? at lit
          repeat' split at lit
          · exact ⟨_, congrArg (RawExpr.call · _) (eq_of_beq ‹_›)⟩
          all_goals cases lit
        show peak nest (holder "bytes" x v) < _
        simp [turn, peak, most, RawStmt.exprs, z, nest, builtin_plain (f := bytesLitName) (by decide),
          builtin_open (f := bytesLitName) (by decide)]
        omega
      · exact .inl (by simp [data, alarm, lit]))
  held _ _ _ _ _ _ _ _ _ _ _ := pending_iff.mpr (.inl (Nat.zero_lt_two))
  read _ _ _ _ _ := pending_iff.mpr (.inl (Nat.lt_succ_self 1))

/-- **The repaired rank falls at the seven sites** where the earlier components stay. -/
theorem repaired_sites {α : Type} [WellFoundedRelation α] {d : Call → ElabScope → α}
    (stays : Sites C R S fun i sc s sc' => Stays d i sc (d (.stmt s) sc'))
    (falls : Sites C R S fun i sc s sc' => WellFoundedRelation.rel (pending C i sc) (pending C (.stmt s) sc')) :
    Sites C R S fun i sc s sc' => WellFoundedRelation.rel (repaired C d i sc) (repaired C d (.stmt s) sc') where
  own _ _ _ _ x p _ h q _ r := repaired_first (stays.1 _ _ _ _ x p _ h q _ r) (falls.1 _ _ _ _ x p _ h q _ r)
  hoistOwn _ _ _ _ x y p _ h _ q :=
    repaired_first (stays.2 _ _ _ _ x y p _ h _ q) (falls.2 _ _ _ _ x y p _ h _ q)
  message _ _ _ := repaired_first (stays.3 ..) (falls.3 ..)
  reason _ _ _ _ _ _ p l := repaired_first (stays.4 _ _ _ _ _ _ p l) (falls.4 _ _ _ _ _ _ p l)
  data _ f _ _ _ _ _ _ s p o :=
    repaired_first (stays.5 _ f _ _ _ _ _ _ s p o) (falls.5 _ f _ _ _ _ _ _ s p o)
  held _ _ _ _ _ _ _ _ s p o :=
    repaired_first (stays.6 _ _ _ _ _ _ _ _ s p o) (falls.6 _ _ _ _ _ _ _ _ s p o)
  read _ _ _ _ s := repaired_first (stays.7 _ _ _ _ s) (falls.7 _ _ _ _ s)
end

/-! ## The bounds of `fnPure` and `bytesPure` -/
section Bounds
open ElabNarrowBounds (obs_bind)
variable {a' b' c' o : RawExpr}
/-- A primitive conversion counts for no level. -/
theorem free_name {T : String}
    (h : (bytesTy? T).isSome ∨ (castTy? T).isSome ∨ T = "bool" ∨ T = "address") :
    (castName T || hashName T) = true := by
  have r : codecRank T = 0 := Decidable.byContradiction fun r => by
    have ⟨a, b, c, d⟩ := codec_untyped r
    simp_all
  rcases h with h | h | rfl | rfl <;> simp_all [castName, hashName]

/-- **What an encoder's arguments gain is not seen**: the call counts for a level above them. -/
theorem encoded {f : String} (enc : encodeBuiltin f = true) (len : bs.length = as.length)
    (h : nests bs ≤ nests as) : Pass C 1 (.call f as) (.call f bs) := pass fun N low => by
  have r := encoder_rank enc
  have x : castName f = false := by simp [castName, r]
  have y : hashName f = false := by simp [hashName, r]
  simp only [nest, layer, x, y, len, Bool.or_self, Bool.false_eq_true, if_false] at low ⊢
  rw [layers_low (as := bs) (by omega), layers_low (as := as) (by omega)]
  unfold gate; split <;> split <;> omega

variable [FreshNames] {Γ : ECtx}
abbrev Within (C : Contract) (P : Nat) (F : RawExpr → Except String RawExpr) (e : RawExpr) : Prop :=
  ∀ a, a.nodes < e.nodes → NarrowObs (F a) (Pass C P a)
omit [FreshNames] in
theorem all_within {F : RawExpr → Except String RawExpr}
    (step : ∀ e, Within C P F e → NarrowObs (F e) (Pass C P e)) (e : RawExpr) : NarrowObs (F e) (Pass C P e) :=
  step e fun a _ => all_within step a
termination_by e.nodes
omit [FreshNames] in
theorem Within.many {F : RawExpr → Except String RawExpr} (ih : Within C P F e)
    (n : RawExpr.nodesList as < e.nodes) : NarrowObs (as.mapM F) (RankPotential.Args C P as) := fun bs run =>
  pass_list as bs (fun a ha => ih a (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ (by
    have := RawExpr.nodes_lt_of_mem ha; omega)) n)) run
omit [FreshNames] in
/-- A map over any list whose outputs each meet a bound. -/
theorem obs_mapM {α : Type} {Q : RawExpr → Prop} {F : α → Except String RawExpr} {xs : List α}
    (h : ∀ x ∈ xs, NarrowObs (F x) Q) : NarrowObs (xs.mapM F) fun out => out.length = xs.length ∧ ∀ b ∈ out, Q b := by
  induction xs with
  | nil => exact obs_pure ⟨rfl, nofun⟩
  | cons x xs ih =>
    rw [List.mapM_cons]
    exact obs_bind (h x (by simp)) fun _ hb => obs_bind (ih fun x hx => h x (by simp [hx]))
      fun _ hs => obs_pure ⟨by simp [hs.1], List.forall_mem_cons.mpr ⟨hb, hs.2⟩⟩
omit [FreshNames] in
theorem obs_ite {α : Type} {c : Prop} [Decidable c] {x y : Except String α} {Q : α → Prop}
    (yes : NarrowObs x Q) (no : NarrowObs y Q) : NarrowObs (if c then x else y) Q := by split <;> assumption

/-- Rebuild a node over what the pass left of its parts. -/
local macro "rebuild" : tactic => `(tactic| (repeat' first
  | assumption
  | exact (Pass.refl _).mono (by decide) | exact (num_pass _ _).mono (by decide)
  | with_reducible first
    | refine Pass.field (by decide) ?_ _ | refine Pass.unop (by decide) ?_ _ | refine Pass.incDec (by decide) ?_ _
    | refine Pass.newArr (by decide) ?_ _ | refine Pass.ternary (by decide) ?_ ?_ ?_
    | refine Pass.index (by decide) ?_ ?_ | refine Pass.modular (by decide) ?_ ?_ ?_ _
    | refine Pass.assign (by decide) ?_ ?_ | refine Pass.opAssign (by decide) ?_ ?_ _
    | refine RankPotential.Args.tuple (by decide) ?_ | refine RankPotential.Args.call (by decide) ?_ _ | refine RankPotential.Args.named (by decide) ?_ _ _))
/-- Follow a pass to the values that it returns; `more` handles its recursive calls. -/
local macro "walk " " with " more:tacticSeq : tactic => `(tactic|
  repeat' first
    | with_reducible first | exact obs_throw | exact obs_throw_bind
    | (with_reducible refine obs_pure ?_; rebuild; done)
    | rw [pure_bind]
    | ($more)
    | with_reducible refine obs_ite ?_ ?_
    | split)
local macro "descend " ih:term : tactic => `(tactic| first
  | with_reducible refine obs_bind ($ih _ (by simp only [RawExpr.nodes]; omega)) fun _ _ => ?_
  | with_reducible refine obs_bind (Within.many $ih (by simp only [RawExpr.nodes]; omega)) fun _ _ => ?_)

omit [FreshNames] in
/-- The operator node, for a pass that leaves literals. -/
theorem binop_step {F : RawExpr → Except String RawExpr} (num : ∀ v, F (.num v) = pure (.num v))
    (hP : 1 ≤ P) (op : BinOp) (ha : NarrowObs (F a) (Pass C P a)) (hb : NarrowObs (F b) (Pass C P b)) :
    NarrowObs (do pure (.binop op (← F a) (← F b))) (Pass C P (.binop op a b)) := fun out run => by
  obtain ⟨a', ra, run⟩ := RankPotential.bind_ok run
  obtain ⟨b', rb, run⟩ := RankPotential.bind_ok run
  cases run
  exact (ha _ ra).binop hP (hb _ rb) op fun k hk => by rw [hk, num] at rb; cases rb; rfl

theorem fnCall_pass (f : String) (a : RawExpr) (as : List RawExpr)
    (ih : Within C 1 (fnPure C Γ) (.call f (a :: as))) :
    NarrowObs (fnPure C Γ (.call f (a :: as))) (Pass C 1 (.call f (a :: as))) := by
  have small {b : RawExpr} (hb : b ∈ a :: as) : b.nodes < (RawExpr.call f (a :: as)).nodes :=
    RawExpr.measure_nodes.part _ b hb
  have many := ih.many (as := as) (by simp only [RawExpr.nodes, RawExpr.nodesList]; omega)
  have external {r s} (hm : extMember? C Γ a = some (r, s)) :
      NarrowObs (fnPure C Γ r) (fun v => Pass C 1 a (.field v s)) := fun v hv => by
    have low := ih r (Nat.lt_of_le_of_lt (Nat.le_of_lt (extMember?_nodes hm)) (small List.mem_cons_self)) v hv
    obtain ⟨x, rfl, hx⟩ := receiver_pass hm
    exact Pass.field (by decide) (hx.trans low) s
  have inner := ih a (small List.mem_cons_self)
  have hash (x : RawExpr) : nest (.call "bytes24" [x]) = nest x := by simp [nest, nests, bytes24]
  by_cases enc : (f == "abi.encodeCall") = true
  · rw [fnPure_encodeCall C Γ f a as enc]
    extract_lets last
    have tail (a' : RawExpr) (ha : Pass C 1 a a') : NarrowObs (last a') (Pass C 1 (.call f (a :: as))) := by
      dsimp -zeta only [last]
      split
      case h_2 => exact nofun
      rename_i t
      extract_lets +onlyGivenNames actual
      have arg {b} (hb : b ∈ actual) : b.nodes + 1 < (RawExpr.call f [a, t]).nodes ∧ nest b ≤ nest t := by
        have := encodeCallActual_nodes hb
        have := RawExpr.nodes_pos a
        refine ⟨by simp only [RawExpr.nodes, RawExpr.nodesList]; omega, ?_⟩
        dsimp only [actual] at hb
        split at hb
        · simpa only [nest] using nests_le.mp (Nat.le_refl _) b hb
        · cases List.mem_singleton.mp hb; exact Nat.le_refl _
      clear_value actual
      split
      case h_2 => exact nofun
      refine obs_ite ?_ nofun
      rw [pure_bind]
      refine obs_bind (obs_mapM (Q := fun b => nest b ≤ nest t) fun x hx => ?_) fun bs hs => obs_pure
          (encoded (by rw [eq_of_beq enc]; decide) rfl ?_)
      · have ⟨n, low⟩ := arg (List.of_mem_zip hx).2
        refine obs_bind (P := fun c => c.nodes < (RawExpr.call f [a, t]).nodes ∧ nest c ≤ nest t)
          (fun c hc => ?_) fun c hc => obs_bind (ih c hc.1) fun d hd => ?_
        · rcases ElabV3.FreshBounds.encodeCallArg_primitive hc with rfl | ⟨rfl, cast⟩
          · exact ⟨by omega, low⟩
          · refine ⟨by simp only [RawExpr.nodes, RawExpr.nodesList] at *; omega, ?_⟩
            simpa only [nest, nests, free_name cast, if_true, Nat.zero_add, Nat.max_zero] using low
        · have := (hd _ (Nat.le_refl _)).1
          split <;> refine obs_pure ?_ <;> (try rw [hash]) <;> omega
      · have := (ha _ (Nat.le_refl _)).1
        have := nests_le.mpr hs.2
        simp only [nests, nest]; omega
    split <;> with_reducible first | exact obs_bind inner tail | exact obs_bind (external ‹_›) fun _ => tail _
  by_cases built : (encodeBuiltin f && (lookupBy f C.funs).isNone) = true
  · rw [fnPure_encodeBuiltin C Γ f a as enc built]
    refine obs_bind (obs_mapM (Q := fun b => nest b ≤ nests (a :: as)) fun b hb =>
      obs_bind (ih b (small hb)) fun b' low => ?_) fun _ hs => obs_pure
        (encoded (Bool.and_eq_true_iff.mp built).1 hs.1 (nests_le.mpr hs.2))
    have low : nest b' ≤ nests (a :: as) :=
      Nat.le_trans (low _ (Nat.le_refl _)).1 (nests_le.mp (Nat.le_refl _) b hb)
    have wrapped := (hash b').symm ▸ low
    clear many external inner ih small; dsimp only
    walk with first | with_reducible exact obs_pure low | with_reducible exact obs_pure wrapped
  have last (a') (ha : Pass C 1 a a') : NarrowObs (do pure (RawExpr.call f (a' :: (← as.mapM (fnPure C Γ)))))
      (Pass C 1 (.call f (a :: as))) :=
    obs_bind many fun _ hs => obs_pure ((RankPotential.Args.cons ha hs).call (by decide) f)
  by_cases value : (f == callValueName) = true
  · rw [fnPure_callValue C Γ f a as enc built value]; dsimp only
    split <;> with_reducible first | exact obs_bind inner last | exact obs_bind (external ‹_›) fun _ => last _
  · rw [fnPure_call_cons C Γ f a as enc built value]; with_reducible exact obs_bind inner last

/-- **Lowering function values** nests nothing deeper and adds no weight at the deepest level. -/
theorem fnPure_pass (e : RawExpr) : NarrowObs (fnPure C Γ e) (Pass C 1 e) := by
  refine all_within (fun e ih => ?_) e
  cases e with
  | call f as =>
    cases as with
    | nil => rw [fnPure_call_nil]; exact obs_pure (.refl _)
    | cons a as => exact fnCall_pass f a as ih
  | field a f => exact fun out run => field_pass C Γ a out f ih run
  | binop op a b =>
    rw [fnPure_binop]
    exact binop_step (fnPure_other C Γ).1 (by decide) op (ih a (by simp only [RawExpr.nodes]; omega))
      (ih b (by simp only [RawExpr.nodes]; omega))
  | _ =>
    simp only [fnPure_other C Γ, fnPure_named, fnPure_tuple, fnPure_index, fnPure_unop,
      fnPure_ternary, fnPure_incDec, fnPure_newArr, fnPure_modular, fnPure_assign, fnPure_opAssign]
    walk with descend ih

omit [FreshNames] in
/-- A node that counts for a level hides the weight of its parts. -/
theorem hidden {a' b' : RawExpr} (ha : nest a' ≤ nest a) (hb : nest b' ≤ nest b) :
    Pass C 8 (.index a b) (.index a' b') ∧ Pass C 8 (.assign a b) (.assign a' b') ∧
    (∀ op, Pass C 8 (.opAssign op a b) (.opAssign op a' b')) ∧
    ∀ k, Pass C 8 (.index a b) (.call "uint8" [.call bytesIndexName [a', b', .num k]]) := by
  have c : castName "uint8" = true := cast_width .uint (.inr rfl) 8
  have ⟨i, j⟩ := index_plain
  refine ⟨?_, ?_, fun op => ?_, fun k => ?_⟩ <;> refine pass fun N low => ?_ <;>
    (have := layer_facts C N a'; have := layer_facts C N b'
     simp only [nest, nests, layer, layers, gate, c, i, j, seat] at low ⊢
     weigh)

omit [FreshNames] in
theorem shallow {k : Nat} (h : nest a' ≤ nest a) :
    Pass C 8 (.index a b) (.call "uint8" [.binop .mod (.binop .shr a' (.num k)) (.num 256)]) := by
  have c : castName "uint8" = true := cast_width .uint (.inr rfl) 8
  refine pass fun N low => ?_
  have := layer_facts C N a'
  simp only [nest, nests, layer, layers, gate, c, outer] at low ⊢
  weigh

omit [FreshNames] in
theorem Loose.ternary {a' b' c' : RawExpr} (hc : Pass C 8 c c') (ha : Loose C a a') (hb : Loose C b b') :
    Pass C 8 (.ternary c a b) (.ternary c' a' b') := pass fun N low => by
  simp only [nest] at low
  have := hc.at (N := N) (by omega)
  have := ha.1; have := ha.2 N (by omega); have := hb.1; have := hb.2 N (by omega)
  have := layer_facts C N a'; have := layer_facts C N b'; have := layer_facts C N c'
  weigh

omit [FreshNames] in
theorem Loose.binop {a' b' : RawExpr} {op : BinOp} (plain : ∀ x, outer op x = false)
    (ha : Loose C a a') (hb : Loose C b b') : Pass C 8 (.binop op a b) (.binop op a' b') := pass fun N low => by
  simp only [nest, plain] at low
  have := ha.1; have := ha.2 N (by simp at low; omega); have := hb.1; have := hb.2 N (by simp at low; omega)
  have := layer_facts C N a'; have := layer_facts C N b'
  simp only [nest, layer, plain, gate]
  weigh

omit [FreshNames] in
/-- A call over arguments that a pass left and a conversion widened. -/
theorem loose_call (f : String) (len : bs.length = as.length) (n : nests bs ≤ nests as)
    (l : ∀ N, nests as ≤ N → layers C N bs ≤ 8 * layers C N as + 2) :
    Pass C 8 (.call f as) (.call f bs) := pass fun N low => by
  simp only [nest] at low
  have := l N (by split at low <;> omega)
  have a0 : nests as < N → layers C N as = 0 := layers_low
  have b0 : nests bs < N → layers C N bs = 0 := layers_low
  have := seat_pos C f as.length
  simp only [nest, layer, len, gate]
  cases x : castName f <;> cases y : hashName f <;> simp only [x, y, Bool.or_true, Bool.or_false, Bool.or_self, Bool.false_eq_true, if_false, if_true] at low ⊢ <;>
    repeat' split
  all_goals omega

omit [FreshNames] in
theorem obs_have {α β : Type} {Q : β → Prop} {j : α → Except String β} {y : Except String β}
    (hj : ∀ u, NarrowObs (j u) Q) (rest : (∀ u, NarrowObs (j u) Q) → NarrowObs y Q) : NarrowObs y Q := rest hj
/-- Bound a join point `j` once for all its uses. -/
local macro "join " j:ident hj:ident : tactic => `(tactic| focus (
  extract_lets +onlyGivenNames $j:ident
  refine obs_have (j := $j) (fun _ => ?_) fun $hj => ?_
  dsimp -zeta only [$j:ident]
  rotate_left; clear_value $j:ident; rotate_left))

omit [FreshNames] in
/-- A conversion to `bytesN` counts for no level, and may become a shift, a cast or a prefix. -/
theorem converted {f : String} (ty : (bytesTy? f).isSome) (h : Pass C 8 a v) (p q : Nat) :
    Pass C 8 (.call f [a]) v ∧ Pass C 8 (.call f [a]) (widenBytes p q v) ∧
    Pass C 8 (.call f [a]) (.call (tyName .uint p) [v]) ∧
    Pass C 8 (.call f [a]) (.call (tyName .uint p) [.binop .shr v (.num q)]) ∧
    Pass C 8 (.call f [a]) (.call ("#bytesPrefix" ++ toString p) [.call "bytes" [v]]) := by
  have c (n) : castName (tyName .uint n) = true := cast_width .uint (.inr rfl) n
  have d : castName f = false := have ⟨_, e⟩ := Option.isSome_iff_exists.mp ty; bytes_plain e
  have e : hashName f = true := by have := free_name (.inl ty); simpa [d] using this
  have g : castName "bytes" = true := rfl
  have i := prefix_hash p
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> refine pass fun N low => ?_ <;>
    (simp only [nest, nests, d, e, Bool.or_true, if_true, Nat.zero_add, Nat.max_zero] at low
     have := h.at low
     have := layer_facts C N v
     have := layer_facts C N a
     simp only [widenBytes, nest, nests, layer, layers, gate, outer, c, d, e, g, i, Bool.true_or, Bool.or_true,
       if_true, Bool.false_eq_true, if_false]
     repeat' split
     all_goals omega)

omit [FreshNames] in
/-- A call weighs no less than its argument. -/
theorem argument (f : String) (h : Pass C 8 a v) : Pass C 8 (.call f [a]) v := pass fun N low => by
  have := seat_pos C f 1
  simp only [nest, nests, Nat.max_zero] at low
  have := h.at (N := N) (by omega)
  have := layer_facts C N v
  simp only [nests, layer, layers, List.length_cons, List.length_nil, gate]
  repeat' split
  all_goals omega

omit [FreshNames] in
theorem single {o : RawExpr} (h : RankPotential.Args C 8 [o] [a]) : Pass C 8 o a := pass fun N low => by
  have := h.1; have := h.2.2.2 N; simp only [nests, layers] at *; omega
omit [FreshNames] in
theorem argument_of {f : String} (h : RankPotential.Args C 8 as [a]) : Pass C 8 (.call f as) a := by
  obtain ⟨o, rfl⟩ := List.length_eq_one_iff.mp h.2.1.symm
  exact argument f (single h)

theorem bytesCall_pass (f : String) (as : List RawExpr) (ih : Within C 8 (bytesPure C Γ) (.call f as)) :
    NarrowObs (bytesPure C Γ (.call f as)) (Pass C 8 (.call f as)) := by
  by_cases array : f = "#array"
  · subst array; rw [bytesPure_call_array]; exact obs_pure ((Pass.refl _).mono (by decide))
  have many := ih.many (as := as) (by simp only [RawExpr.nodes]; omega)
  rw [bytesPure_call C Γ f as array]
  extract_lets +onlyGivenNames mark
  have hm (o a : RawExpr) : nest (mark o a) = nest a := by
    dsimp only [mark]; split <;> simp [nest, nests, mark_cast]
  clear_value mark
  have marks (os vs : List RawExpr) : nests ((os.zip vs).map fun (o, a) => mark o a) ≤ nests vs :=
    nests_le.mpr fun b hb => by
      obtain ⟨⟨o, a⟩, hz, rfl⟩ := List.mem_map.mp hb
      exact hm o a ▸ nests_le.mp (Nat.le_refl _) a (List.of_mem_zip hz).2
  have back {b w} (e : as = [w]) (n : b.nodes < (RawExpr.call f as).nodes) (le : Pass C 1 w b) :
      NarrowObs (bytesPure C Γ b >>= fun v => pure (RawExpr.call f [.call "bytes" [v]])) (Pass C 8 (.call f as)) :=
    obs_bind (ih b n) fun v hv => obs_pure (by
      have g : castName "bytes" = true := rfl
      have low := le.trans hv
      subst e
      refine loose_call f rfl ?_ fun N ln => ?_
      · have := (low _ (Nat.le_refl _)).1; simp only [nests, nest, g, Bool.true_or, if_true]; omega
      · simp only [nests] at ln; have := (low N (by omega)).2.2;
        have := layer_facts C N v; simp only [layers, layer, g, Bool.true_or, if_true, gate, nests]; split <;> omega)
  join body hbody
  · refine obs_bind many fun bs hs => ?_
    join user huser
    · have plain : NarrowObs (pure (RawExpr.call f bs)) (Pass C 8 (.call f as)) :=
        obs_pure (RankPotential.Args.call (by decide) hs f)
      split; case h_2 => exact plain
      dsimp only
      split; · exact plain
      rename_i same
      have same := Decidable.not_not.mp (fun hn => same (bne_iff_ne.mpr hn))
      rw [pure_bind]
      refine obs_bind (obs_mapM (Q := fun v => nest v ≤ nests bs ∧ ∀ N, layer C N v ≤ layers C N bs + 2)
        fun x hx v hv => ?_) fun vs hv => obs_pure (loose_call f (by simp [hv.1, hs.2.1, same])
          (Nat.le_trans (nests_le.mpr fun v m => (hv.2 v m).1) hs.1) fun N low =>
            Nat.le_trans (layers_le.mpr fun v m => (hv.2 v m).2 N) (Nat.add_le_add_right (hs.2.2.2 N low) 2))
      have w := widened _ _ _ v hv
      have m := (List.of_mem_zip hx).2
      exact ⟨Nat.le_trans w.1 (nests_le.mp (Nat.le_refl _) _ m), fun N => Nat.le_trans (w.2 N)
        (Nat.add_le_add_right (layers_le.mp (Nat.le_refl _) _ m) 2)⟩
    join abi habi
    · split
      · rename_i enc
        refine obs_pure ((encoded (Bool.and_eq_true_iff.mp enc).1 (by simp [hs.2.1]) (Nat.le_trans ?_ hs.1)).mono (by decide))
        refine nests_le.mpr fun b hb => ?_
        obtain ⟨⟨o, a⟩, hz, rfl⟩ := List.mem_map.mp hb
        refine Nat.le_trans ?_ (nests_le.mp (Nat.le_refl _) a (List.of_mem_zip hz).2)
        dsimp only
        split
        · simpa only [nest] using marks _ _
        · exact Nat.le_of_eq (hm _ _)
      · exact huser ⟨⟩
    join dyn hdyn
    · walk with with_reducible first
        | exact habi ⟨⟩
        | exact obs_pure (argument_of hs)
    split; case h_2 => rw [pure_bind]; exact hdyn ⟨⟩
    split; case h_2 => exact obs_throw_bind
    rename_i o a pair
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj pair
    have low := single hs
    have ty : (bytesTy? f).isSome := by simp [*]
    clear hs huser habi hdyn many ih back marks hm
    walk with first
      | with_reducible exact obs_pure (converted ty low 0 0).1
      | with_reducible exact obs_pure (converted ty low _ _).2.1
      | with_reducible exact obs_pure (converted ty low _ 0).2.2.1
      | with_reducible exact obs_pure (converted ty low _ _).2.2.2.1
      | with_reducible exact obs_pure (converted ty low _ 0).2.2.2.2
      | with_reducible refine obs_any fun _ => ?_
      | dsimp only
  join erc herc; · walk with with_reducible exact hbody ⟨⟩
  extract_lets +onlyGivenNames isBytes; clear_value isBytes
  join bytes hbytes; · walk with with_reducible exact herc ⟨⟩
  join strings hstrings; · walk with with_reducible exact hbytes ⟨⟩
  have inner (v) : Pass C 1 (.call "bytes" [v]) v := pass fun N low => by
    have := layer_facts C N v
    have g : castName "bytes" = true := rfl
    simp only [nest, nests, layer, layers, gate, g, Bool.true_or, if_true] at low ⊢
    repeat' split
    all_goals omega
  walk with first
    | with_reducible exact hstrings ⟨⟩
    | with_reducible refine back rfl ?_ (.refl _)
      simp only [RawExpr.nodes, RawExpr.nodesList]; omega
    | with_reducible refine back rfl ?_ (inner _)
      simp only [RawExpr.nodes, RawExpr.nodesList]; omega
    | dsimp only

/-- **Rewriting bytes** nests nothing deeper and multiplies the weight at the deepest level by at most 8. -/
theorem bytesPure_pass (e : RawExpr) : NarrowObs (bytesPure C Γ e) (Pass C 8 e) := by
  refine all_within (fun e ih => ?_) e
  have deep {x v} (h : Pass C 8 x v) : nest v ≤ nest x := (h _ (Nat.le_refl _)).1
  cases e with
  | call f as => exact bytesCall_pass f as ih
  | field a f =>
    by_cases len : f = "length"
    · subst len; rw [bytesPure_field_length]; walk with first | descend ih | dsimp only
    · rw [bytesPure_field C Γ a f len]; walk with descend ih
  | binop op a b =>
    rw [bytesPure_binop]
    have plain := binop_step (bytesPure_other C Γ).1 (P := 8) (by decide) op (ih a (by simp only [RawExpr.nodes]; omega))
      (ih b (by simp only [RawExpr.nodes]; omega))
    have wide (free : ∀ x, outer op x = false) (n) : NarrowObs (do
        let a' ← bytesPure C Γ a
        let b' ← bytesPure C Γ b
        return .binop op (← toBytesAt? C Γ n a a') (← toBytesAt? C Γ n b b')) (Pass C 8 (.binop op a b)) := by
      descend ih; descend ih
      exact obs_bind (widened _ _ _) fun _ u => obs_bind (widened _ _ _) fun _ v =>
        obs_pure (Loose.binop free (u.loose ‹_›) (v.loose ‹_›))
    cases op <;> first | exact plain | exact wide (fun _ => rfl) _
  | index a b =>
    rw [bytesPure_index]
    descend ih; descend ih
    rename_i a' ha b' hb
    have h {x} (k : nest x ≤ nest b) := hidden (C := C) (deep ha) k
    have hash : nest (.call "keccak256" [b']) ≤ nest b := by
      simpa [nest, nests, keccak_hash] using deep hb
    have read (n : Nat) : NarrowObs (bytesAt n a' b') (Pass C 8 (.index a b)) := by
      unfold bytesAt
      walk with first | exact obs_pure (shallow (deep ha)) | exact obs_pure ((h (deep hb)).2.2.2 _)
    walk with first
      | with_reducible exact obs_bind (read _) fun _ low => obs_pure low
      | with_reducible exact obs_pure (h hash).1
      | exact obs_bind (widened _ _ _) fun _ u => obs_pure (h (Nat.le_trans u.1 (deep hb))).1
      | dsimp only
  | ternary c a b =>
    rw [bytesPure_ternary]; dsimp only
    descend ih; descend ih
    refine obs_bind (widened _ _ _) fun _ u => ?_
    descend ih
    exact obs_bind (widened _ _ _) fun _ v => obs_pure (Loose.ternary ‹_› (u.loose ‹_›) (v.loose ‹_›))
  | assign l r =>
    rw [bytesPure_assign]
    descend ih; descend ih
    exact obs_bind (widened _ _ _) fun _ u => obs_pure (hidden (deep ‹_›) (Nat.le_trans u.1 (deep ‹_›))).2.1
  | opAssign op l r =>
    rw [bytesPure_opAssign]
    descend ih; descend ih
    exact obs_bind (widened _ _ _) fun _ u => obs_pure ((hidden (deep ‹_›) (Nat.le_trans u.1 (deep ‹_›))).2.2.1 op)
  | unop op a =>
    rw [bytesPure_unop]
    descend ih
    rename_i v low
    have inv (k : Nat) : Pass C 8 (.unop op a) (.binop .subW (.num k) v) := pass fun N ln => by
      simp only [nest] at ln
      have := low.at ln; have := layer_facts C N v
      simp only [nest, layer, gate, outer, Bool.false_eq_true, if_false]
      repeat' split
      all_goals omega
    walk with first | with_reducible exact obs_pure (inv _) | dsimp only
  | _ =>
    simp only [bytesPure_other C Γ, bytesPure_incDec, bytesPure_newArr, bytesPure_modular, bytesPure_named, bytesPure_tuple]
    walk with descend ih
/-- **The two premises of `Passes` hold.** -/
theorem passes : Passes C := ⟨fun _ => fnPure_pass, fun _ => bytesPure_pass⟩
end Bounds

/-! ## The ties are reached -/
/-- `if (x[y] == b) {}`, where `x` is a `bytes32` and `b` a `bytes1`. -/
def test : RawStmt := .ite (byteTest (.name "y")) [] []
/-- `arr[u +% v]`, the sum of two `uint8` in `unchecked`. -/
def element : RawExpr := .index (.name "arr") (.binop .addW (.name "u") (.name "v"))
/-- What the passes make of `element`. -/
def wrapped : RawExpr := .index (.name "arr") (.binop .mod (.binop .addW (.name "u") (.name "v")) (.num 256))
/-- `y == 0`. -/
def zero : RawExpr := .binop .eqB (.name "y") (.num 0)
/-- Evaluate the charges of the written statements. -/
local macro "tie" : tactic => `(tactic|
  simp [value, Scheme.weight, test, element, wrapped, zero, byteAt, byteTest, holder, peak, peaks, most,
    ElabV3.exprPotential, ElabV3.exprPotentials, scheme, RawStmt.exprs, RawStmt.flatMapDeep_eq, RawStmt.blocks,
    DispatchReserve.roots, ElabLoopMeasure.stmtCount, ElabLoopMeasure.listCount, SlicePayment.withCalls,
    LoopPayment.hoistWeights, OutputCodings.callWeights, *])
/-- **The requests tie with their statements** in the leading and the payment component `p`, wherever the
names that the passes write are free. Nothing is asked of the reserve or of `#callValue`. -/
theorem tied {S : ElabScope → Scheme} {c h : String → Nat} {p : DispatchReserve.Part}
    (part : S sc = scheme c h p) (free : ∀ f, TryPushCodings.Written f → c f = 0) (x : String) :
    value S (.hoist (byteAt (.name "y"))) sc = value S (.stmt test) sc ∧
    (∀ w, w = RawStmt.revertReason ∨ w = RawStmt.revertRaw →
      value S (.stmt (holder "bytes" x wrapped)) sc = value S (.stmt (w element)) sc) ∧
    value S (.stmt (holder "string" x wrapped)) sc = value S (.stmt (.requireReason zero element)) sc := by
  have byte : c "uint8" = 0 := free _ (.fixed (by simp))
  have index : c bytesIndexName = 0 := free _ (.fixed (by simp))
  refine ⟨?_, ?_, ?_⟩ <;> (try rintro w (rfl | rfl)) <;> cases p <;> tie
/-- Evaluate `refined C` on the written statements. -/
local macro "cost" : tactic => `(tactic|
  simp [refined, test, element, wrapped, zero, byteAt, byteTest, holder, stmtCost, own, charges, charge, hoistCost,
    nested, nestedList, weight, weights, binary, callReserve, FreshCallValue.selfCall?, ElabV3.statementCallExprs,
    BinOp.shortCircuits, RawStmt.exprs, RawExpr.bytesLit?, direct, *])
/-- **`refined C` rises there**, in every contract and scope. -/
theorem refined_rises (x : String) :
    refined C (.stmt test) sc < refined C (.hoist (byteAt (.name "y"))) sc ∧
    (∀ w, w = RawStmt.revertReason ∨ w = RawStmt.revertRaw →
      refined C (.stmt (w element)) sc < refined C (.stmt (holder "bytes" x wrapped)) sc) ∧
    refined C (.stmt (.requireReason zero element)) sc < refined C (.stmt (holder "string" x wrapped)) sc := by
  have : 16 ≤ unit C := by unfold unit; omega
  have u : ("uint8" == bytesLitName) = false := by decide
  refine ⟨?_, ?_, ?_⟩
  · cost
    rw [if_neg (fun h => absurd h.1 (by decide)), show ElabCallHeight.cost "uint8" = 1 by decide +kernel,
      show ElabCallHeight.cost bytesIndexName = 6 by decide +kernel]
    omega
  · rintro w (rfl | rfl) <;> cost
  · cost

/-- The first conditional that the `#bytesPrefix` arm generates for the bytes `b`, with the result in `w`. -/
def prefixStep (b w : String) : RawStmt := .ite (.binop .lt (.num 0) (.field (.name b) "length"))
  [.assign (.name w) (.binop .add (.binop .mul (.name w) (.num 256)) (.call "uint8" [.index (.name b) (.num 0)]))]
  [.assign (.name w) (.binop .mul (.name w) (.num 256))]
/-- `#bytesPrefix4(bytes(d))`, which `bytesPure` writes for `bytes4(d)`. -/
def prefixed : RawExpr := .call "#bytesPrefix4" [.call "bytes" [.name "d"]]
/-- **`pending C` rises below a `#bytesPrefix`** where `refined C` drops, so `repaired_iff` fails there. -/
theorem prefix_rises (b w : String) : refined C (.stmt (prefixStep b w)) sc < refined C (.hoist prefixed) sc ∧
    ¬ Stays (pending C) (.stmt (prefixStep b w)) sc (pending C (.hoist prefixed) sc) := by
  have c : castName "uint8" = true := cast_width .uint (.inr rfl) 8
  have h : hashName "#bytesPrefix4" = true := prefix_hash 4
  have t : turn (.hoist prefixed) = 0 ∧ turn (.stmt (prefixStep b w)) = 1 := by
    simp [turn, prefixed, prefixStep, peak, peaks, most, RawStmt.exprs, nest, nests, outer, c, h,
      show castName "bytes" = true from rfl]
  refine ⟨?_, fun h => ?_⟩
  · have one : 1 ≤ ElabCallHeight.cost "#bytesPrefix4" := by
      unfold ElabCallHeight.cost; split <;> first | decide | (split <;> decide)
    have := Nat.mul_le_mul_left (unit C) one; have : 16 ≤ unit C := by unfold unit; omega
    simp only [prefixStep, prefixed]; cost
    rw [show ElabCallHeight.cost "uint8" = 1 by decide +kernel, if_neg (by decide : "uint8" ≠ callValueName),
      show ElabCallHeight.cost "bytes" = 1 by decide +kernel, if_neg (fun h => absurd h.1 (by decide))]
    omega
  · rcases h with h | h
    · have := pending_iff.mp h; simp only [t, show data (.hoist prefixed) = 0 from rfl] at this; omega
    · have := congrArg (·.1.2) h; simp only [pending, t] at this; omega

/-! ## Production on an empty contract -/
private def world : Contract := { vars := [], funs := [] }
private def run : Nat → DecodeKnot world
  | 0 => fun _ => throw "fuel"
  | n + 1 => fun i => knotF world (run n) i
/-- Stops at the first holder, and at the first hoist if `stop`. -/
private def spy (stop : Bool) : DecodeKnot world
  | .hoist e => if stop then throw s!"hoist {e.toStr}" else run 30 (.hoist e)
  | .stmt (.declMemory (.named T) _ (some e)) => throw s!"{T} {e.toStr}"
  | .stmt (.ite c _ _) => throw s!"if {c.toStr}"
  | i => run 30 i
/-- `byteCtx` with a memory array `arr` of strings and memory bytes `d`. -/
private def locals : ECtx := byteCtx ++ [("arr", .mem (.array (.ref (.array (.prim .uint))))
  (((elabTyW world (.array (.named "string"))).toOption.map (·.2)).getD [])), ("d", .mem (.array (.prim .uint)) dynBytesRows)]
private def asks (stop : Bool) (i : Call) : String :=
  match knotF world (spy stop) i { funs := [], unchecked := true, top := false } (locals, 0) {} with
  | .ok _ => "" | .error e => e

#guard ownHoisted test && hoistOnly { funs := [] } test && quiet (.binop .eqB (byteAt (.name "y")) (.name "b"))
#guard asks true (.stmt test) == "hoist " ++ (byteAt (.name "y")).toStr
#guard [RawStmt.revertReason, .revertRaw].all fun w => asks false (.stmt (w element)) == "bytes " ++ wrapped.toStr
#guard asks false (.stmt (.requireReason zero element)) == "string " ++ wrapped.toStr
#guard asks false (.stmt (.revertRaw (.bytesLit [1, 2]))) == ""  -- no holder at a literal
#guard asks false (.hoist prefixed) == "if 0 < d.length"

/-- info: 'Solidity.ElabKnotLaws.RankClosed.PassCostTrailing.sites_fall' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sites_fall
/-- info: 'Solidity.ElabKnotLaws.RankClosed.PassCostTrailing.passes' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms passes
end Solidity.ElabKnotLaws.RankClosed.PassCostTrailing

/-! ## A grade that pays for the byte prefix: `graded C` in place of `pending C`

`graded C` keeps what `pending C` has at the sites and transfers, and drops to every statement a byte prefix
generates (`early_falls`). It is still no component for the whole elaborator: it rises from the hoist of
`keccak256(b)` of a plain `b` to the word it declares (`keccak_rises`). `keccak256` cannot simply stop being plain, because
`bytesPure` writes `m[keccak256(k)]` for `m[k]`. Other call arms, prepared arguments of `.callRet` and lowered loops
are not decided. -/
namespace Solidity.ElabKnotLaws.RankClosed.PrefixClass
open Semantics ElabV2 ElabAgree RankPotential LoopPreparationPeak LoopCodings
open StmtDecreases (Prepared)
open Correctness.Lowering.Total.FunctionTypeParserLaws.Str (startsWith_mk)
open Correctness.Lowering.Total.FunctionTypeParserLaws (startsWith_lit)
attribute [local instance] PassCostTrailing.noRanks
open PassCostTrailing

def plainName (f : String) : Bool := castName f || f == "keccak256" || f == bytesIndexName
def plainOp : BinOp → Bool
  | .pow | .and | .or | .div => false
  | _ => true
mutual
/-- `0` at the plain expressions, `1` at any other. -/
def rough : RawExpr → Nat
  | .num _ | .name _ | .bool _ | .env _ => 0
  | .field a m => if m = "length" then rough a else 1
  | .index a b => max (rough a) (rough b)
  | .unop _ a => rough a
  | .binop op a b => if plainOp op then max (rough a) (rough b) else 1
  | .call f as => if plainName f then roughs as else 1
  | _ => 1
def roughs : List RawExpr → Nat
  | [] => 0
  | a :: as => max (rough a) (roughs as)
end
mutual
theorem rough_le : ∀ e, rough e ≤ 1
  | .num _ | .name _ | .bool _ | .env _ => by simp [rough]
  | .field a _ => by have := rough_le a; simp only [rough]; split <;> omega
  | .index a b => by have := rough_le a; have := rough_le b; simp only [rough]; omega
  | .unop _ a => by have := rough_le a; simp only [rough]; omega
  | .binop _ a b => by have := rough_le a; have := rough_le b; simp only [rough]; split <;> omega
  | .call _ as => by have := roughs_le as; simp only [rough]; split <;> omega
  | .ternary .. | .incDec .. | .newArr .. | .modular .. | .named .. | .tuple .. | .assign .. | .opAssign .. => by
    simp [rough]
theorem roughs_le : ∀ as, roughs as ≤ 1
  | [] => by simp [roughs]
  | a :: as => by have := rough_le a; have := roughs_le as; simp only [roughs]; omega
end
theorem args_le {as bs : List RawExpr} (h : ArgsLE rough bs as) : roughs bs ≤ roughs as := by
  induction h <;> simp only [roughs] <;> omega
theorem constructors : Constructors rough := by
  constructor
  case call => intro f as bs h; have := args_le h; simp only [rough]; split <;> omega
  all_goals intros; simp only [rough]; (try split) <;> omega
theorem far_plain {f : String} (c : castName f = false) (k : f ≠ "keccak256") (b : f ≠ bytesIndexName) :
    plainName f = false := by simp [plainName, c, k, b]
theorem castTy_none {f : String} (u : f.startsWith "uint" = false) (i : f.startsWith "int" = false)
    (a : f ≠ "address") : castTy? f = none := by
  have : narrowTy? f = none := by unfold narrowTy?; simp only [u, i, Bool.false_eq_true, if_false]; rfl
  unfold castTy?; rw [this]; dsimp only; split <;> first
    | rfl | contradiction | (rw [startsWith_mk] at u; cases u; done) | (rw [startsWith_mk] at i; cases i; done)
theorem mod_plain {f : String} (h : f = "addmod" ∨ f = "mulmod") : plainName f = false := by
  refine far_plain ?_ (by rcases h with rfl | rfl <;> decide) (by rcases h with rfl | rfl <;> decide)
  have w : (List.range 257).all (fun n => f != tyName .uint n && f != tyName .int n) = true := by
    rcases h with rfl | rfl <;> decide +kernel
  have w : ((List.range 257).any fun n => f == tyName .uint n || f == tyName .int n) = false := by
    simp only [List.any_eq_false, List.all_eq_true, Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, beq_iff_eq] at w ⊢
    exact fun n hn => not_or.mpr (w n hn)
  have m : f.startsWith "#abiBytes" = false := by rcases h with rfl | rfl <;> exact (startsWith_mk _ _).trans rfl
  have c : castTy? f = none := by
    rcases h with rfl | rfl <;> exact castTy_none ((startsWith_mk _ _).trans rfl) ((startsWith_mk _ _).trans rfl) (by decide)
  unfold castName; rw [w, m, c]; rcases h with rfl | rfl <;> decide
theorem orderTerms : OrderTerms rough where
  modular f op a b k h := by
    have : plainName f = false := by
      refine mod_plain ?_
      unfold ModOp.ofName? at h; split at h <;> first | exact .inl rfl | exact .inr rfl | cases h
    simp [rough, this]
  select f ns args ps := by have := rough_le (.call f (ps.map fun p => (lookupBy p (ns.zip args)).getD (.num 0))); simpa only [rough] using this
theorem type_plain (p : PrimTy) (hp : p = .int ∨ p = .uint) (n : Nat) : plainName (tyName p n) = true := by
  simp [plainName, cast_width p hp n]
theorem byteCasts : ByteCasts rough where
  literal _ _ := Nat.zero_le _
  widen m n e _ := by unfold widenBytes; simp [rough, roughs, plainOp, type_plain]

variable [FreshNames] {C : Contract} {Γ : ECtx}
omit [FreshNames] in
theorem plain_cons {f : String} (h : castName f = true) : plainName f = true := by simp [plainName, h]
omit [FreshNames] in
theorem one_plain {f : String} (h : plainName f = true) (a : RawExpr) : rough (.call f [a]) = rough a := by
  simp only [rough, h, if_true, roughs]; omega
omit [FreshNames] in
theorem fixed_rough {f : String} {n : Nat} (hf : bytesTy? f = some n) : plainName f = false := by
  have k : f.startsWith "bytes" = true := by
    cases k : f.startsWith "bytes" with
    | true => rfl
    | false => unfold bytesTy? at hf; rw [k] at hf; cases hf
  exact far_plain (bytes_plain hf) (by rintro rfl; exact Bool.false_ne_true (((startsWith_mk _ _).trans rfl).symm.trans k))
    (by rintro rfl; exact Bool.false_ne_true (((startsWith_mk _ _).trans rfl).symm.trans k))
omit [FreshNames] in
theorem byteAt_plain (n : Nat) (b i y : RawExpr) (run : bytesAt n b i = .ok y) : rough y ≤ rough (.index b i) := by
  have u (a) := one_plain (type_plain .uint (.inr rfl) 8) a
  rw [show tyName .uint 8 = "uint8" by decide] at u
  have v : plainName bytesIndexName = true := by simp [plainName]
  unfold bytesAt at run
  repeat' split at run
  all_goals cases run
  all_goals rw [u]
  · simp only [rough, plainOp, if_true]; omega
  · simp only [rough, v, if_true, roughs]; omega
theorem byteTerms : ByteTerms C Γ rough where
  wrap a := Nat.le_of_eq (one_plain (plain_cons rfl) a)
  erase f a _ := by simp only [rough, roughs]; have := rough_le a; split <;> omega
  fixed f n o a out hf _ := by simp only [rough, fixed_rough hf]; exact rough_le _
  mark n a := Nat.le_of_eq (one_plain (plain_cons (mark_cast n)) a)
  byteIndex := byteAt_plain
  hash a := Nat.le_of_eq (one_plain (by simp [plainName]) a)
  complement _ _ := by simp only [rough, plainOp, if_true]; omega
theorem bytesPure_plain : Keeps rough (bytesPure C Γ) := bytesPure_keep constructors byteCasts byteTerms

theorem receiver_le {h r : RawExpr} {f : String} (hm : extMember? C Γ h = some (r, f)) :
    ∃ a, h = .field a f ∧ rough r ≤ rough a := by
  unfold extMember? at hm
  split at hm
  · split at hm
    · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hm
      obtain ⟨r', hr, rfl, rfl⟩ := hm
      refine ⟨_, rfl, ?_⟩
      unfold extRecv? at hr
      repeat' split at hr
      all_goals cases hr
      all_goals first | exact Nat.le_refl _ | (have := rough_le r'; simp only [rough] at *; repeat' split <;> omega)
    · cases hm
  · cases hm
omit [FreshNames] in
theorem plain_call {f : String} (h : plainName f = true) : ¬(f == "abi.encodeCall") = true ∧
    ¬(encodeBuiltin f && (lookupBy f C.funs).isNone) = true ∧ ¬(f == callValueName) = true := by
  have z : encodeBuiltin f = false := by
    simp only [plainName, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (h | rfl) | rfl
    · simp only [castName, Bool.and_eq_true, beq_iff_eq] at h
      have := h.1; unfold codecRank at this
      cases e : encodeBuiltin f <;> simp_all
    · decide +kernel
    · decide +kernel
  have w : f ≠ callValueName := by rintro rfl; rw [far_plain (builtin_plain (by decide)) (by decide) (by decide)] at h; cases h
  have v : f ≠ "abi.encodeCall" := by rintro rfl; cases z
  simp [z, w, v]
omit [FreshNames] in
theorem mapM_le {F : RawExpr → Except String RawExpr} {as bs : List RawExpr}
    (keep : ∀ a ∈ as, ∀ b, F a = .ok b → rough b ≤ rough a) (run : as.mapM F = .ok bs) :
    roughs bs ≤ roughs as := by
  induction as generalizing bs with
  | nil => cases run; exact Nat.le_refl _
  | cons a as ih =>
    rw [List.mapM_cons] at run
    obtain ⟨b, hb, run⟩ := StmtDecreases.bind_ok run
    obtain ⟨cs, hc, run⟩ := StmtDecreases.bind_ok run
    cases run
    have := keep a (.head _) b hb; have := ih (fun x hx => keep x (.tail _ hx)) hc
    simp only [roughs]; omega
theorem fnPure_plain (e out : RawExpr) (run : fnPure C Γ e = .ok out) : rough out ≤ rough e := by
  have ih (a : RawExpr) (_ : a.nodes < e.nodes) (b : RawExpr) (hb : fnPure C Γ a = .ok b) := fnPure_plain a b hb
  have top := rough_le out
  cases e <;> simp only [RawExpr.nodes] at ih
  case ternary | incDec | newArr | modular | named | tuple | assign | opAssign => simpa only [rough] using top
  case field a m =>
    by_cases l : m = "length"
    · subst l
      rw [fnPure_field] at run
      simp only [show (("length" == "selector") || ("length" == "address")) = false by decide, Bool.false_eq_true,
        if_false, pure_bind] at run
      split at run
      · rename_i r g hm
        obtain ⟨a', e', le⟩ := receiver_le hm
        cases e'
        split at run
        · obtain ⟨b, hb, run⟩ := StmtDecreases.bind_ok run
          have := ih r (by have := extMember?_nodes hm; simp only [RawExpr.nodes] at this; omega) b hb
          cases run; simp [rough, plainOp]; omega
        · cases run
      · obtain ⟨b, hb, run⟩ := StmtDecreases.bind_ok run
        have := ih a (by omega) b hb
        cases run; simpa [rough] using this
    · simpa only [rough, if_neg l] using top
  case call f args =>
    cases p : plainName f with
    | false => simpa only [rough, p] using top
    | true =>
      cases args with
      | nil => rw [fnPure_call_nil] at run; cases run; exact Nat.le_refl _
      | cons h args =>
        have ⟨x, y, z⟩ := plain_call (C := C) p
        rw [fnPure_call_cons C Γ f h args x y z] at run
        obtain ⟨b, hb, run⟩ := StmtDecreases.bind_ok run
        obtain ⟨bs, hs, run⟩ := StmtDecreases.bind_ok run
        cases run
        have := ih h (by have := RawExpr.nodes_lt_of_mem (List.mem_cons_self (a := h) (l := args)); omega) b hb
        have := mapM_le (fun a ha => ih a (by have := RawExpr.nodes_lt_of_mem (List.mem_cons_of_mem h ha); omega)) hs
        simp only [rough, p, if_true, roughs]; omega
  case binop op a b =>
    rw [fnPure_binop] at run
    obtain ⟨x, hx, run⟩ := StmtDecreases.bind_ok run
    obtain ⟨y, hy, run⟩ := StmtDecreases.bind_ok run
    have := ih a (by omega) x hx; have := ih b (by omega) y hy
    cases run; simp only [rough]; split <;> omega
  case index a b =>
    rw [fnPure_index] at run
    obtain ⟨x, hx, run⟩ := StmtDecreases.bind_ok run
    obtain ⟨y, hy, run⟩ := StmtDecreases.bind_ok run
    have := ih a (by omega) x hx; have := ih b (by omega) y hy
    cases run; simp only [rough]; omega
  case unop op a =>
    rw [fnPure_unop] at run
    obtain ⟨x, hx, run⟩ := StmtDecreases.bind_ok run
    have := ih a (by omega) x hx
    cases run; simpa only [rough] using this
  all_goals
    simp only [(fnPure_other C Γ).1, (fnPure_other C Γ).2.1, (fnPure_other C Γ).2.2.1, (fnPure_other C Γ).2.2.2] at run
    cases run; exact Nat.le_refl _
termination_by e.nodes
decreasing_by assumption

omit [FreshNames] in
theorem word_plain (a : RawExpr) : rough (match a.litVal? with
    | some v => .num (v % ((2 ^ 256 : Nat) : Int)).toNat
    | none => .call "uint" [a]) ≤ rough a := by
  split
  · exact Nat.zero_le _
  · exact Nat.le_of_eq (one_plain (plain_cons uint_cast) a)
omit [FreshNames] in
theorem uint_one (a : RawExpr) : rough (.call "uint" [a]) = rough a := one_plain (plain_cons uint_cast) a
omit [FreshNames] in
theorem int_one (n : Nat) (a : RawExpr) : rough (.call (tyName .int n) [a]) = rough a :=
  one_plain (type_plain .int (.inl rfl) n) a
omit [FreshNames] in
theorem cast_pair (n : Nat) {op op' : BinOp} {a b a' b' : RawExpr} (o : plainOp op' = true) (p : plainOp op = true)
    (ha : rough a' ≤ rough a) (hb : rough b' ≤ rough b) :
    rough (.call (tyName .int n) [.binop op' a' b']) ≤ rough (.binop op a b) := by
  rw [int_one]; simp only [rough, o, p, if_true]; omega
theorem unsigned (unc : Bool) (e out : RawExpr) (p : PrimTy) (n : Nat)
    (signed : (p == .int) = false) (typed : intTyOf C Γ e = some (p, n))
    (run : narrowWrapNode C unc Γ e = .ok out) : rough out ≤ rough e := by
  cases e
  case binop op a b =>
    by_cases wide : 256 ≤ n
    · simp [narrowWrapNode, typed, signed, wide, pure, Except.pure, bind, Except.bind] at run
      exact Nat.le_of_eq (run ▸ rfl)
    · cases op <;> simp [narrowWrapNode, typed, signed, wide, pure, Except.pure] at run
      all_goals
        repeat' (obtain ⟨_, _, run⟩ := StmtDecreases.bind_ok run)
        cases run
        first | exact Nat.le_refl _ | (simp only [rough, plainOp, if_true, Nat.max_zero]; exact Nat.le_refl _)
  case unop op a =>
    cases op <;> by_cases wide : 256 ≤ n <;>
      simp [narrowWrapNode, typed, signed, wide, pure, Except.pure, bind, Except.bind] at run
    all_goals
      rw [← run]
      first | exact Nat.le_refl _ | (simp only [rough, plainOp, if_true, Nat.zero_max]; exact Nat.le_refl _)
  all_goals
    simp [narrowWrapNode, typed, signed, pure, Except.pure, bind, Except.bind] at run
    exact Nat.le_of_eq (run ▸ rfl)
theorem words (unc : Bool) (op : BinOp) (a b out : RawExpr) (n : Nat)
    (arm : op = .addW ∨ op = .subW ∨ op = .mulW)
    (typed : intTyOf C Γ (.binop op a b) = some (.int, n))
    (run : narrowWrapNode C unc Γ (.binop op a b) = .ok out) : rough out ≤ rough (.binop op a b) := by
  rcases arm with rfl | rfl | rfl <;> cases unc <;>
    simp [narrowWrapNode, typed, pure, Except.pure] at run
  all_goals
    repeat' (obtain ⟨_, _, run⟩ := StmtDecreases.bind_ok run)
    repeat' split at run
    all_goals
      cases run
      refine cast_pair n rfl rfl ?_ ?_
      all_goals first | exact word_plain _ | exact Nat.zero_le _ | exact Nat.le_of_eq (uint_one _)
theorem signed_binop (unc : Bool) (op : BinOp) (a b out : RawExpr) (n : Nat)
    (typed : intTyOf C Γ (.binop op a b) = some (.int, n))
    (run : narrowWrapNode C unc Γ (.binop op a b) = .ok out) : rough out ≤ rough (.binop op a b) := by
  by_cases word : op = .addW ∨ op = .subW ∨ op = .mulW
  · exact words unc op a b out n word typed run
  by_cases division : op = .div
  · subst division; simpa only [rough, plainOp] using rough_le out
  cases unc <;> cases op <;> try (first | exact absurd rfl division | simp at word; done)
  all_goals
    by_cases wide : 256 ≤ n <;>
      simp [narrowWrapNode, typed, wide, Nat.not_lt_of_ge, Nat.lt_of_not_ge, pure, Except.pure] at run
  all_goals
    repeat' first
      | (obtain ⟨_, h, run⟩ := StmtDecreases.bind_ok run; first | (cases h; done) | skip)
      | split at run
    all_goals cases run
    all_goals first
      | exact Nat.le_refl _
      | exact cast_pair n rfl rfl (word_plain _) (Nat.le_refl _)
      | exact cast_pair n rfl rfl (Nat.zero_le _) (Nat.le_refl _)
      | exact cast_pair n rfl rfl (Nat.le_of_eq (uint_one _)) (Nat.le_refl _)
theorem narrowNode_plain (unc : Bool) (e out : RawExpr) (run : narrowWrapNode C unc Γ e = .ok out) :
    rough out ≤ rough e := by
  cases typed : intTyOf C Γ e with
  | none => simp [narrowWrapNode, typed, pure, Except.pure] at run; exact Nat.le_of_eq (run ▸ rfl)
  | some t =>
    obtain ⟨p, n⟩ := t
    cases p
    case int =>
      cases e
      case binop op a b => exact signed_binop unc op a b out n typed run
      case unop op a =>
        cases op <;> cases unc <;> by_cases wide : 256 ≤ n <;>
          simp [narrowWrapNode, typed, wide, pure, Except.pure, bind, Except.bind] at run
        all_goals try split at run
        all_goals
          cases run
          first
            | exact Nat.le_refl _
            | (try rw [int_one]
               simp only [show ∀ x y, rough (.binop .subW x y) = max (rough x) (rough y) from fun _ _ => by
                 simp only [rough, plainOp, if_true]]
               exact Nat.max_le.mpr ⟨Nat.zero_le _, Nat.le_of_eq (by first | rfl | exact uint_one _)⟩)
      all_goals
        cases unc <;> simp [narrowWrapNode, typed, pure, Except.pure, bind, Except.bind] at run <;>
          exact Nat.le_of_eq (run ▸ rfl)
    all_goals exact unsigned unc e out _ n (by decide) typed run
theorem narrowPure_plain (unc : Bool) (e out : RawExpr) (run : narrowPure C unc Γ e = .ok out) :
    rough out ≤ rough e := by
  have ih (a : RawExpr) (_ : a.nodes < e.nodes) (b : RawExpr) (hb : narrowPure C unc Γ a = .ok b) :=
    narrowPure_plain unc a b hb
  have top := rough_le out
  obtain ⟨num, name, bool, env, -, -, -⟩ := narrowPure_other C unc Γ
  cases e <;> simp only [RawExpr.nodes] at ih
  case ternary | incDec | newArr | modular | named | tuple | assign | opAssign => simpa only [rough] using top
  all_goals simp only [num, name, bool, env, narrowPure_binop, narrowPure_unop, narrowPure_field, narrowPure_index,
    narrowPure_call] at run
  case index a k =>
    replace run : (do pure (RawExpr.index (← narrowPure C unc Γ a) (← narrowPure C unc Γ k))) = Except.ok out := by
      repeat' split at run
      · exact (StmtDecreases.bind_ok run).choose_spec.2
      all_goals simpa only [pure_bind] using run
    obtain ⟨x, hx, run⟩ := StmtDecreases.bind_ok run
    obtain ⟨y, hy, run⟩ := StmtDecreases.bind_ok run
    have := ih a (by omega) x hx; have := ih k (by omega) y hy
    cases run; simp only [rough]; omega
  case field a m =>
    obtain ⟨x, hx, run⟩ := StmtDecreases.bind_ok run
    have := ih a (by omega) x hx
    cases run; simp only [rough]; split <;> omega
  case call f as =>
    obtain ⟨bs, hs, run⟩ := StmtDecreases.bind_ok run
    have := mapM_le (fun a ha => ih a (by have := RawExpr.nodes_lt_of_mem ha; omega)) hs
    cases run; simp only [rough]; split <;> omega
  case binop op a b =>
    obtain ⟨x, hx, run⟩ := StmtDecreases.bind_ok run
    obtain ⟨y, hy, run⟩ := StmtDecreases.bind_ok run
    have := ih a (by omega) x hx; have := ih b (by omega) y hy
    refine Nat.le_trans (narrowNode_plain unc _ _ run) ?_
    simp only [rough]; split <;> omega
  case unop op a =>
    obtain ⟨x, hx, run⟩ := StmtDecreases.bind_ok run
    refine Nat.le_trans (narrowNode_plain unc _ _ run) ?_
    simpa only [rough] using ih a (by omega) x hx
  all_goals cases run; exact Nat.le_refl _
termination_by e.nodes
decreasing_by assumption

/-! ## The graded component -/
omit [FreshNames] in
theorem bytes_kept [FreshNames] {s s' : RawStmt} (run : bytesStmt C Γ s = .ok s') : PassCodings.Kept rough s s' := by
  refine ⟨RawStmt.bytesStmt_blocks C Γ s s' run, ?_⟩
  unfold bytesStmt at run
  obtain ⟨mid, step, finish⟩ := StmtDecreases.bind_ok run
  refine Nat.le_trans ?_ (PassCodings.mapExprsM_kept bytesPure_plain step).2
  split at finish
  case h_5 => cases finish; exact Nat.le_refl _
  all_goals
    obtain ⟨c, conv, ⟨⟩⟩ := StmtDecreases.bind_ok finish
    have := toBytesAt_keep byteCasts _ _ _ _ conv
    simp only [RawStmt.exprs, Option.toList_some, most]
    omega
/-- **The four passes keep plain expressions plain.** -/
theorem prepared_plain {sc : ElabScope} {s s' : RawStmt} (run : Prepared C sc Γ s s') : PassCodings.Kept rough s s' := by
  obtain ⟨_, _, _, named, fns, bytes, narrow⟩ := run
  exact (((PassCodings.mapExprsM_kept (orderNamed_keep constructors orderTerms sc.funs) named).trans
    (PassCodings.mapExprsM_kept fnPure_plain fns)).trans (bytes_kept bytes)).trans
    (PassCodings.mapExprsM_kept (narrowPure_plain _) narrow)
/-- `0` at an assignment of a plain expression to a plain target. -/
def write : RawStmt → Nat
  | .assign l r => max (rough l) (rough r)
  | _ => 1
/-- `0` at such an assignment, and at an `if` of such on a plain condition. -/
def coarse : RawStmt → Nat
  | .ite c t e => max (rough c) (max (most1 t) (most1 e))
  | s => write s
where most1 (ss : List RawStmt) : Nat := ss.foldr (fun s n => max (write s) n) 0
omit [FreshNames] in
theorem write_le (s : RawStmt) : write s ≤ 1 := by
  cases s <;> simp only [write] <;> first | exact Nat.le_refl _ | exact Nat.max_le.mpr ⟨rough_le _, rough_le _⟩
omit [FreshNames] in
theorem coarse_le_write (s : RawStmt) : coarse s ≤ 1 ∧ (write s = 0 → coarse s = 0) := by
  have many (ss) : coarse.most1 ss ≤ 1 := by
    induction ss with
    | nil => exact Nat.zero_le _
    | cons a ss ih => exact Nat.max_le.mpr ⟨write_le a, ih⟩
  cases s
  case ite c t e => exact ⟨Nat.max_le.mpr ⟨rough_le c, Nat.max_le.mpr ⟨many t, many e⟩⟩, nofun⟩
  all_goals (simp only [coarse]; exact ⟨write_le _, id⟩)
omit [FreshNames] in
theorem coarse_le (s : RawStmt) : coarse s ≤ 1 := (coarse_le_write s).1
omit [FreshNames] in
theorem block_coarse {t : RawStmt} {b : List RawStmt} (h : t ∈ b) : coarse t ≤ coarse.most1 b := by
  have a := coarse_le_write t
  have w : write t ≤ coarse.most1 b := by
    induction h with
    | head => exact Nat.le_max_left ..
    | tail _ _ ih => exact Nat.le_trans ih (Nat.le_max_right ..)
  omega
/-- The grade of a request: that of what it elaborates. -/
def grade : Call → Nat
  | .hoist e => rough e
  | .callRet f as .. => rough (.call f as)
  | .stmt s => coarse s
/-- `pending C` with the grade between the revert data and the nesting. -/
def graded (C : Contract) (i : Call) (_ : ElabScope) : (Nat × Nat) × (Nat × Nat) :=
  ((data i, grade i), (turn i, load C (turn i) i))
omit [FreshNames] in
theorem graded_iff {i j : Call} {sc sc' : ElabScope} :
    WellFoundedRelation.rel (graded C i sc) (graded C j sc') ↔ data i < data j ∨ data i = data j ∧
      (grade i < grade j ∨ grade i = grade j ∧
        (turn i < turn j ∨ turn i = turn j ∧ load C (turn j) i < load C (turn j) j)) := by
  show Prod.Lex (Prod.Lex _ _) (Prod.Lex _ _) _ _ ↔ _
  simp only [Prod.lex_def, graded, Prod.mk.injEq]
  show (data i < data j ∨ data i = data j ∧ grade i < grade j) ∨ _ ∧
    (turn i < turn j ∨ turn i = turn j ∧ load C _ i < load C _ j) ↔ _
  by_cases k : turn i = turn j <;> (try rw [k]) <;> omega
omit [FreshNames] in
/-- Where the grade does not rise, a drop of `pending C` is one of `graded C`. -/
theorem of_pending {i j : Call} {sc sc' : ElabScope} (g : data i = data j → grade i ≤ grade j)
    (h : WellFoundedRelation.rel (pending C i sc) (pending C j sc')) :
    WellFoundedRelation.rel (graded C i sc) (graded C j sc') := by
  have := pending_iff.mp h; exact graded_iff.mpr (by omega)
omit [FreshNames] in
theorem stays_graded {i j : Call} {sc sc' : ElabScope} (g : data i = data j → grade i ≤ grade j)
    (h : StatementLexLift.Stays (pending C) i sc (pending C j sc')) :
    StatementLexLift.Stays (graded C) i sc (graded C j sc') := by
  rcases h with h | h
  · exact .inl (of_pending g h)
  · simp only [pending, Prod.mk.injEq] at h
    have := g h.1.1
    rcases Nat.lt_or_eq_of_le this with l | l
    · exact .inl (graded_iff.mpr (.inr ⟨h.1.1, .inl l⟩))
    · exact .inr (by simp only [graded, h.1, l, h.1.2 ▸ h.2])
omit [FreshNames] in
/-- A statement is no plainer than its own expressions. -/
theorem own_coarse (s : RawStmt) : most rough s.exprs ≤ coarse s := by
  have h : most rough s.exprs ≤ 1 := most_le.mpr fun e _ => rough_le e
  cases s <;> first
    | exact h
    | (simp only [coarse, write, RawStmt.exprs, most]; omega)
variable {R : RawExpr → RawExpr → Prop} {S : RawStmt → Prop}
omit [FreshNames] in
theorem operand_rough {e a : RawExpr} (h : a ∈ HoistCallTailDecreases.operands e) : rough a ≤ rough e := by
  have top := rough_le a
  cases e <;> simp only [HoistCallTailDecreases.operands, List.mem_cons, List.not_mem_nil, or_false] at h
  all_goals first
    | (rcases h with rfl | rfl | rfl <;> simp only [rough] <;> (try split) <;> omega)
    | (rcases h with rfl | rfl <;> simp only [rough] <;> (try split) <;> omega)
    | (subst h; simp only [rough]; (try split) <;> omega)
omit [FreshNames] in
/-- Whatever hoisting requests is no rougher than the hoisted expression. -/
theorem requests_grade {e : RawExpr} {i : Call} (q : HoistCallTailDecreases.Requests C R e i) : grade i ≤ rough e := by
  induction q with
  | call => exact Nat.le_refl _
  | named f ns args => exact (show _ ≤ 1 from rough_le (.call f _))
  | operand h _ ih => exact Nat.le_trans ih (operand_rough h)
  | @generated e s g =>
    have top := coarse_le s
    cases g <;> simp only [grade, rough, plainOp, Bool.false_eq_true, if_false] <;> (try exact top)
    case shortCircuit op _ _ _ _ short _ _ => cases op <;> first | cases short; done | exact top
theorem sites_graded (passes : Passes C) (keep : ∀ e v, R e v → Pass C 1 e v)
    (raw : ∀ m m' v Γ sc, S (.revertRaw m) → m.bytesLit?.isSome = true →
      Prepared C sc Γ (.revertRaw m) (.revertRaw m') → R m' v → nest v = 0) :
    StatementOwnNested.Sites C R S fun i sc s sc' =>
      WellFoundedRelation.rel (graded C i sc) (graded C (.stmt s) sc') := by
  have old := sites_fall (S := S) passes keep raw
  have at' {s s' e i Γ sc} (prep : Prepared C sc Γ s s') (he : e ∈ s'.exprs) (h : grade i ≤ rough e) :
      grade i ≤ grade (.stmt s) :=
    Nat.le_trans h (Nat.le_trans (most_le.mp (Nat.le_refl _) _ he) (Nat.le_trans (prepared_plain prep).2 (own_coarse s)))
  have one (i) : grade i ≤ 1 := by cases i <;> first | exact rough_le _ | exact coarse_le _
  exact {
    own := fun s s' Γ sc o p e he q r hr => of_pending (fun _ => at' p he
      (requests_grade (R := Eq) (ReceiverPushDecreases.requests_mem e r hr))) (old.own s s' Γ sc o p e he q r hr)
    hoistOwn := fun s s' Γ sc a o p e he i q =>
      of_pending (fun _ => at' p he (requests_grade q)) (old.hoistOwn s s' Γ sc a o p e he i q)
    message := fun c m sc => of_pending (fun _ => one _) (old.message c m sc)
    reason := fun c c' m m' Γ sc p l => of_pending (fun _ => one _) (old.reason c c' m m' Γ sc p l)
    data := fun w f m m' v x Γ sc a p r => of_pending
      (fun _ => by rcases f with rfl | rfl <;> exact one _) (old.data w f m m' v x Γ sc a p r)
    held := fun c c' m m' v x Γ sc a p r => of_pending (fun _ => one _) (old.held c c' m m' v x Γ sc a p r)
    read := fun c m x sc a => of_pending (fun _ => one _) (old.read c m x sc a) }
omit [FreshNames] in
theorem requests_graded (keep : ∀ e v, R e v → Pass C 1 e v) {e : RawExpr} {i : Call} {sc sc' : ElabScope}
    (q : HoistCallTailDecreases.Requests C R e i) :
    StatementLexLift.Stays (graded C) i sc (graded C (.hoist e) sc') :=
  stays_graded (fun _ => requests_grade q) (requests_stay keep q)
omit [FreshNames] in
theorem callRet_graded (f : String) (as : List RawExpr) (res w t c r s) {sc sc' : ElabScope} :
    StatementLexLift.Stays (graded C) (.callRet f as res w t c r s) sc (graded C (.hoist (.call f as)) sc') := .inr rfl
omit [FreshNames] in
theorem nested_graded {s t : RawStmt} {b : List RawStmt} {sc sc' : ElabScope} (hb : b ∈ s.blocks) (ht : t ∈ b) :
    StatementLexLift.Stays (graded C) (.stmt t) sc' (graded C (.stmt s) sc) := by
  refine stays_graded (fun _ => ?_) (nested_stays hb ht)
  have top := coarse_le t
  have mem := block_coarse ht
  simp only [grade]
  cases s <;> first
    | exact top
    | (simp only [RawStmt.blocks, List.not_mem_nil] at hb; done)
    | (simp only [RawStmt.blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
       rcases hb with rfl | rfl
       · exact Nat.le_trans mem (Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_right ..))
       · exact Nat.le_trans mem (Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_right ..)))
omit [FreshNames] in
/-- **A byte prefix is above every statement that its arm generates.** -/
theorem early_falls (keep : ∀ e v, R e v → Pass C 1 e v) {e : RawExpr} {s : RawStmt} {sc sc' : ElabScope}
    (g : HoistBuiltinDecreases.EarlyGenerated R e s) :
    WellFoundedRelation.rel (graded C (.stmt s) sc) (graded C (.hoist e) sc') := by
  have pre {f : String} (hf : f.startsWith "#bytesPrefix" = true) :
      hashName f = true ∧ castName f = false ∧ plainName f = false := by
    have a : castName f = false := by
      have d : f.data.take 12 = "#bytesPrefix".data := by
        have := startsWith_lit f.data "#bytesPrefix"
        rw [show String.mk f.data = f from rfl, hf] at this; exact of_decide_eq_true this.symm
      have no {p : String} (l : p.length ≤ 12) (ne : ("#bytesPrefix".data.take p.length) ≠ p.data) :
          f.startsWith p = false := by
        have := startsWith_lit f.data p
        rw [show String.mk f.data = f from rfl] at this; rw [this]
        refine decide_eq_false fun e => ne ?_
        rw [← d, List.take_take, Nat.min_eq_left l, e]
      have w : ((List.range 257).any fun n => f == tyName .uint n || f == tyName .int n) = false := by
        rw [List.any_eq_false]; intro k hk e
        have all : (List.range 257).all (fun n => (tyName .uint n).data.take 12 != "#bytesPrefix".data &&
            (tyName .int n).data.take 12 != "#bytesPrefix".data) = true := by decide +kernel
        have := List.all_eq_true.mp all k hk
        simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, bne_iff_ne, ne_eq] at e this
        rcases e with rfl | rfl
        · exact this.1 d
        · exact this.2 d
      have x {g : String} (h : g.data.take 12 ≠ "#bytesPrefix".data) : (f == g) = false :=
        beq_eq_false_iff_ne.mpr fun e => h (e ▸ d)
      rw [castName, castTy_none (no (by decide) (by decide)) (no (by decide) (by decide))
        (beq_eq_false_iff_ne.mp (x (by decide))), no (p := "#abiBytes") (by decide) (by decide), w, x (by decide),
        x (by decide), x (by decide)]
      simp
    refine ⟨prefix_hash_of hf, a, far_plain a ?_ ?_⟩
    · rintro rfl; exact Bool.false_ne_true (((startsWith_mk _ _).trans rfl).symm.trans hf)
    · rintro rfl; exact Bool.false_ne_true (((startsWith_mk _ _).trans rfl).symm.trans hf)
  refine graded_iff.mpr (.inr ?_)
  cases g with
  | @prefixBytes f a a' x hf out =>
    have ⟨h, c, p⟩ := pre hf
    have op : nest (HoistBytesPrefix.operand a) ≤ nest a ∧ ∀ N, layer C N (HoistBytesPrefix.operand a) ≤ layer C N a := by
      unfold HoistBytesPrefix.operand; split
      · rename_i v
        have b : castName "bytes" = true := rfl
        refine ⟨by simp only [nest, nests, b, Bool.true_or, if_true]; omega, fun N => ?_⟩
        have := layer_facts C N v
        simp only [layer, layers, nest, nests, gate, b, Bool.true_or, if_true]; split <;> omega
      · exact ⟨Nat.le_refl _, fun _ => Nat.le_refl _⟩
    have k := keep _ _ out
    have n := (k _ (Nat.le_refl _)).1
    refine ⟨rfl, .inr ⟨by simp only [grade, coarse, write, rough, p, Bool.false_eq_true, if_false], ?_⟩⟩
    simp only [turn, load, peak, peaks, most, RawStmt.exprs, Option.toList_some, Option.toList_none, List.nil_append,
      List.append_nil, nest, nests, h, c, Bool.or_true, if_true, Nat.zero_add, Nat.max_zero]
    refine or_tie (by omega) fun tie => ?_
    have := (k (nest a) (by omega)).2.2; have := op.2 (nest a)
    simp only [layer, layers, nests, gate, h, c, Bool.or_true, if_true, Nat.zero_add, Nat.max_zero, Nat.lt_irrefl,
      if_false, Bool.false_eq_true]; omega
  | @prefixStep f w b a n s hf hn hs =>
    have ⟨h, c, p⟩ := pre hf
    simp only [HoistBytesPrefix.stmts, List.mem_cons, List.mem_map] at hs
    rcases hs with rfl | ⟨i, _, rfl⟩
    · refine ⟨rfl, .inr ⟨by simp only [grade, coarse, write, rough, p, Bool.false_eq_true, if_false], ?_⟩⟩
      simp only [turn, load, peak, peaks, most, RawStmt.exprs, Option.toList_some, nest, nests, h, c, Bool.or_true,
        if_true, Nat.zero_add, Nat.max_zero]
      refine or_tie (Nat.zero_le _) fun tie => ?_
      simp only [layer, nests, nest, gate, ← tie, h, c, Bool.or_true, if_true, Nat.zero_add, Nat.max_zero,
        Nat.lt_irrefl, if_false, Bool.false_eq_true]; omega
    · refine ⟨by simp [data, HoistBytesPrefix.step, alarm, alarms], .inl ?_⟩
      have u : plainName "uint8" = true := by
        have := type_plain .uint (.inr rfl) 8; rwa [show tyName .uint 8 = "uint8" by decide] at this
      simp only [grade, HoistBytesPrefix.step, coarse, coarse.most1, write, List.foldr, rough, p, plainOp, if_true,
        u, roughs, Bool.false_eq_true, if_false]
      decide
/-- **The seven sites fall, with the bounds of the passes proved.** -/
theorem sites_graded_passes (keep : ∀ e v, R e v → Pass C 1 e v)
    (raw : ∀ m m' v Γ sc, S (.revertRaw m) → m.bytesLit?.isSome = true →
      Prepared C sc Γ (.revertRaw m) (.revertRaw m') → R m' v → nest v = 0) :
    StatementOwnNested.Sites C R S fun i sc s sc' =>
      WellFoundedRelation.rel (graded C i sc) (graded C (.stmt s) sc') := sites_graded passes keep raw
omit [FreshNames] in
/-- **`graded C` rises from `keccak256(b)`** to the declaration of its result, with revert data tied. -/
theorem keccak_rises (b x g T : String) {sc sc' : ElabScope} :
    ¬ StatementLexLift.Stays (graded C) (.stmt (.decl (.named T) x (some (.field (.name b) g)))) sc
      (graded C (.hoist (.call "keccak256" [.name b])) sc') := by
  have p : plainName "keccak256" = true := by simp [plainName]
  rintro (h | h)
  · have := graded_iff.mp h; simp [data, alarm, grade, coarse, write, rough, roughs, p] at this
  · have := congrArg (fun q => q.1.2) h; simp [graded, grade, coarse, write, rough, roughs, p] at this
#print axioms keccak_rises
#print axioms sites_graded_passes
#print axioms nested_graded
#print axioms requests_graded
#print axioms early_falls
end Solidity.ElabKnotLaws.RankClosed.PrefixClass
