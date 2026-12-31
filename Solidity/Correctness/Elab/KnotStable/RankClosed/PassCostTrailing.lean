import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Layered.Fn
import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Layered.Names
import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Layered.NarrowPass
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementOwnNested
import Solidity.Syntax.Elab.ModifiedCallbackClosureV2.Stratified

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
  `pending C` does not rise (`repaired_iff`). It does not from a hoist to its structural `Requests`
  (`requests_stay`; a statement of `Generated` is below, `generated_falls`), to a `.callRet` on the call's own
  arguments (`callRet_stays`; prepared ones are not decided) or to a statement of a block (`nested_stays`).
* **The obstruction**: it does rise from the hoist of `#bytesPrefix4(bytes(d))` to the first conditional that
  its arm generates, where `refined C` drops (`prefix_rises`). So `repaired` does not drop there if the
  earlier components tie, which is not proved: they must drop, or a component before `refined C` must not
  rise. The statements that the other call arms generate and lowered loops are not decided.

Named premises: `Passes C`, the bounds of `fnPure` and `bytesPure`; `keep`, that an admitted output does
not exceed its input in `Pass C 1`; `raw`, that hoisting a literal of `revertRaw` leaves nothing that
counts for a level. None is proved of production here, and the last two are finer than bounds on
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
  · exact .inl (by rw [pending_iff]; omega)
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
/-- **A structural statement (`Generated`) of a hoist is below that hoist**, if hoisting a part gives no more. -/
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
      simp [layer, outer, nest, gate, y, show nest a' = 0 by omega, show nest b' = 0 by omega]; omega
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
/-- The structural `Requests` of a hoist do not exceed that hoist. -/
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
/-- **To the `.callRet` of the hoisted call** on the same arguments nothing changes. -/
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
  refine rel_iff.trans ⟨?_, fun h => h.elim (fun h => .inl (Prod.lex_def.mpr (.inr ⟨tie, h⟩)))
    fun h => .inr ⟨Prod.ext tie h, low⟩⟩
  rintro (h | ⟨h, -⟩)
  · exact (Prod.lex_def.mp h).elim (fun h : WellFoundedRelation.rel (d i sc) (d j sc') =>
      absurd h (tie ▸ Solidity.Stratified.irrefl _)) fun h => .inl h.2
  · exact .inr (congrArg Prod.snd h)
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
  show load C (peak nest s) i < 71 * peak (layer C (peak nest s)) s + 1; rw [same] at l; omega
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
      · refine .inr ⟨by simp [data, alarm, lit], .inl ?_⟩; have z := raw m m' v Γ sc chosen lit prep out
        obtain ⟨as, rfl⟩ : ∃ as, m = .call bytesLitName as := by
          unfold RawExpr.bytesLit? at lit
          repeat' split at lit
          · exact ⟨_, congrArg (RawExpr.call · _) (eq_of_beq ‹_›)⟩
          all_goals cases lit
        show peak nest (holder "bytes" x v) < _
        simp [turn, peak, most, RawStmt.exprs, z, nest, builtin_plain (f := bytesLitName) (by decide),
          builtin_open (f := bytesLitName) (by decide)]; omega
      · exact .inl (by simp [data, alarm, lit]))
  held _ _ _ _ _ _ _ _ _ _ _ := pending_iff.mpr (.inl (Nat.zero_lt_two))
  read _ _ _ _ _ := pending_iff.mpr (.inl (Nat.lt_succ_self 1))
end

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
/-- **`pending C` rises below a `#bytesPrefix`** where `refined C` drops, so at a tie `repaired` fails. -/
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

/-- info: 'Solidity.ElabKnotLaws.RankClosed.PassCostTrailing.sites_fall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sites_fall
/-- info: 'Solidity.ElabKnotLaws.RankClosed.PassCostTrailing.requests_stay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms requests_stay
/-- info: 'Solidity.ElabKnotLaws.RankClosed.PassCostTrailing.callRet_stays' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms callRet_stays
/-- info: 'Solidity.ElabKnotLaws.RankClosed.PassCostTrailing.nested_stays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms nested_stays
/-- info: 'Solidity.ElabKnotLaws.RankClosed.PassCostTrailing.repaired_first' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms repaired_first
/-- info: 'Solidity.ElabKnotLaws.RankClosed.PassCostTrailing.repaired_iff' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms repaired_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.PassCostTrailing.tied' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tied
/-- info: 'Solidity.ElabKnotLaws.RankClosed.PassCostTrailing.refined_rises' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms refined_rises
/-- info: 'Solidity.ElabKnotLaws.RankClosed.PassCostTrailing.prefix_rises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms prefix_rises
end Solidity.ElabKnotLaws.RankClosed.PassCostTrailing
