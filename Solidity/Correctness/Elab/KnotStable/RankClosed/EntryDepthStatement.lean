import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryErrorLoops
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryRawPrelude
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryStatementValue
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedStatementCore
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementClosed
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementLoopLowerReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementLoopPrepareReserve

/-!
# The count of opened slices at the requests of a statement

`EntryRawPrelude.ahead D p` puts a count `D` of opened slices before a rank `p`. A drop of `p` carries over exactly where `D` does
not rise. This file compares `D` at a statement and at its requests, for some of the families of `StatementClosed.selected`. A family
is *level* if `D` does not rise, and *dropping* if it falls strictly.

**Conditions on the charge** `d` (`Charges`): names that the passes write are free, `#callValue` is charged, only the names of the
functions in scope are read, and hoisting returns nothing that counts more. Heads cost what calls do. That `d` charges the slice names,
so that the count is one of opened slices, is `EntryRawPrelude.Opens`; no theorem here needs it.

**Two statement values**: the first is `DispatchReserve.value`; the repaired one, `entry d`, is `EntryStatementValue.entryValue` with the
self calls of `try` and of sends of all the gas as further base calls (`paid`). A theorem that assumes `Between` applies to both
(`Charges.between`), and to any value that meets all of `Between`, under its other premises. Lying between the two is only part of
`Between`: the value must also not rise to a statement in a block or of a rewritten `unchecked` block, which the bounds alone do not give.
`require(c, f(as))` is covered at the repaired value.

| Family | The count |
|---|---|
| `branch`; `hoist` | level (`branch_ahead`, `hoist_ahead`) |
| blocks, the `unchecked` rewrite | level (`nested_ahead`, which takes the comparison for source loops as a premise) |
| `Nested.loop`, a lowered source loop | level at both values (`Charges.loop`, `Charges.loop_entry`) |
| `Own.revertErr`; `Own.requireErr` | dropping at the repaired value (`error_ahead`); at the first value the former is level (`revert_ahead`) and the latter is not settled |

The fields of `Own` other than the error statements, among them the early `#sliceDecode`, and those of `Open` are not treated here.

Where a family is level, the drop of `p` is a premise. For error statements it is also a premise that the outputs of hoisting at
the rank built from `ahead` are in the relation `R` of `Charges` (`OutputsWithin`). That the requests compared are all that
production makes is what the landed theorems on the families say, not this file. **`Solidity.Goals.elabKernelTotal` is not
proved here.**
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntryDepthStatement
open Semantics ElabV2 ElabV3 DispatchReserve
open ElabAgree hiding entryValue
open ElabAgree.StmtDecreases (Prepared LoopPrepared Lowers sourceLoop)
open ElabAgree.HoistCallTailDecreases (Requests)
open LoopCodings (most peak most_le)
open ElabLoopMeasure (stmtCount)
open TryPushCodings (Written)
open OutputCodings (count callWeights)
open EntryStatementValue (Base Meets Quiet base_roots entryValue request_le valueAt valueAt_le)
open EntryRawPrelude (ahead ahead_iff)
open StatementClosed (Nested)
open AnyHoistV2 (BranchBoundsV2 HoistBoundsV2)

/-- Read private lemmas of landed modules, instead of copying them. -/
local elab "from_module " m:ident n:ident ids:ident* : command =>
  Lean.Elab.Command.modifyScope fun s => { s with openDecls := ids.toList.map (fun id =>
    Lean.OpenDecl.explicit id.getId (Lean.mkPrivateNameCore
      (`Solidity.Correctness.Elab.KnotStable.RankClosed ++ m.getId)
      (`Solidity.ElabKnotLaws.RankClosed ++ n.getId ++ id.getId))) ++ s.openDecls }
from_module EntryStatementValue EntryStatementValue Meets.quiet operands_low prepared_low

variable [FreshNames]

/-! ## Both statement values, and what is asked of the charges -/

/-- The calls that a `try` and a send of all the gas may run in the contract itself. The target `x` of the send is
an argument here, as `RawStmt.exprs` leaves it out where the send declares it. -/
def self : RawStmt → List RawExpr
  | .tryCall _ g args .. => [.call g args]
  | .send _ x _ a true => [.call "receive" [x, a]]
  | _ => []

/-- The base calls of the repaired value: `roots` and the self calls. -/
def paid (s : RawStmt) : List RawExpr := roots s ++ self s

omit [FreshNames] in
/-- It is a list of base calls as `EntryStatementValue` asks. -/
theorem paid_base : Base paid := base_roots.1 self fun s h => by cases s <;> first | rfl | cases h

/-- **The scheme of the count**: a head costs what its call does. `EntryRawPrelude.depth d d` is its value. -/
abbrev heads (d : ElabScope → String → Nat) (sc : ElabScope) : Scheme := scheme (d sc) (d sc) .leading

/-- **The repaired count**: the value of `EntryStatementValue` over `paid`. -/
abbrev entry (d : ElabScope → String → Nat) : Call → ElabScope → Nat := entryValue paid (heads d)

/-- **What is asked of the charges**, `output` of the outputs of hoisting. -/
structure Charges (R : RawExpr → RawExpr → Prop) (d : ElabScope → String → Nat) : Prop where
  free : ∀ sc f, Written f → d sc f = 0
  callValue : ∀ sc, 0 < d sc callValueName
  names : ∀ sc sc' : ElabScope, sc'.funs.map (·.1) = sc.funs.map (·.1) → d sc' = d sc
  output : ∀ sc a b, R a b → count (d sc) b ≤ count (d sc) a

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {d : ElabScope → String → Nat} {n : Nat}
  {sc : ElabScope} {Γ : ECtx} {s s' t : RawStmt} {e : RawExpr} {i : Call}

/-- `DispatchReserve.value` at the scheme `heads d`. -/
local notation "val" => value (heads d)
local notation "cnt" => count (d sc)
local notation "rel" => WellFoundedRelation.rel

omit [FreshNames] in
/-- A statement counts at least each of its expressions. -/
theorem own_le (h : e ∈ s.exprs) : cnt e ≤ val (.stmt s) sc :=
  Nat.le_trans ((weight_le.mp (Nat.le_refl ((heads d sc).weight s))).1 _ h) (Nat.le_add_right _ _)

section Requests

omit [FreshNames] in
/-- The conditions of the landed theorems on error statements. -/
theorem Charges.meets (H : Charges R d) (sc : ElabScope) : Meets R paid (heads d) sc (d sc) (d sc) where
  free := H.free sc
  enter _ := Nat.le_refl _
  callValue := H.callValue sc
  base := paid_base
  shape := rfl
  top := by simp only [heads, H.names sc {sc with top := false} rfl]
  output := H.output sc

omit [FreshNames] in
/-- The conditions of the landed theorems on the passes. -/
theorem Charges.conditions (H : Charges R d) (sc : ElabScope) : TryPushCodings.Conditions (count (d sc)) :=
  TryPushCodings.count_conditions (H.free sc)

omit [FreshNames] in
/-- What hoisting an expression requests counts at most the expression. -/
theorem Charges.asks (H : Charges R d) (q : Requests C R e i) (low : cnt e ≤ n) : entry d i sc ≤ n :=
  Nat.le_trans (request_le (H.meets sc) q) low

omit [FreshNames] in
/-- The repaired value of a quiet statement is at most what its expressions count. -/
theorem Charges.quiet (H : Charges R d) (q : Quiet t) (low : peak cnt t ≤ n) : entry d (.stmt t) sc ≤ n :=
  Meets.quiet (H.meets sc) q low

/-- The passes do not raise what the expressions of a statement count. -/
private theorem Charges.passes (H : Charges R d) (prep : Prepared C sc Γ s s') (low : ∀ e ∈ s.exprs, cnt e ≤ n) :
    ∀ e ∈ s'.exprs, cnt e ≤ n :=
  most_le.mp (Nat.le_trans (TryPushCodings.prepared_le (H.conditions sc) prep) (most_le.mpr low))

/-- An expression that the passes leave counts at most the statement. -/
private theorem Charges.prep (H : Charges R d) (prep : Prepared C sc Γ s s') : ∀ e ∈ s'.exprs, cnt e ≤ val (.stmt s) sc :=
  H.passes prep fun _ => own_le

end Requests

/-! ## The two values -/

omit [FreshNames] in
private theorem deep_append {g : RawExpr → Nat} {x y : RawStmt → List RawExpr} (s : RawStmt) :
    most g (s.flatMapDeep fun s => x s ++ y s) ≤ n ↔ most g (s.flatMapDeep x) ≤ n ∧ most g (s.flatMapDeep y) ≤ n := by
  generalize hk : CalleeKernel.stmtWeight s = k
  induction k using Nat.strongRecOn generalizing s with
  | ind k ih =>
    have step b (hb : b ∈ s.blocks) t (ht : t ∈ b) :=
      ih _ (by have := (mem_le ht).2.2; have := (block_le hb).2.2; omega) t rfl
    simp only [most_le] at step ⊢
    rw [RawStmt.flatMapDeep_eq, RawStmt.flatMapDeep_eq x, RawStmt.flatMapDeep_eq y]
    simp only [List.mem_append, List.mem_flatMap]; grind

/-- **Source loops at `DispatchReserve.value`**: level, from the loop to each statement it is lowered to. -/
theorem Charges.loop (H : Charges R d) (source : sourceLoop s = true) (prep : LoopPrepared C sc Γ s s')
    {ss : List RawStmt} (low : Lowers sc s' ss) : ∀ t ∈ ss, val (.stmt t) sc ≤ val (.stmt s) sc := fun t ht =>
  Nat.le_trans (StatementLoopLowerReserve.lowers_leading d d low t ht)
    (StatementLoopPrepareReserve.value_prepared source
      (fun _ run => (PassCodings.loopPrepared_kept (H.conditions sc) run).peak) prep)

/-- At the repaired value, lowering a source loop also preserves the error and self-call reserves. -/
theorem Charges.loop_entry (H : Charges R d) (source : sourceLoop s = true)
    (prep : LoopPrepared C sc Γ s s') {ss : List RawStmt} (low : Lowers sc s' ss) :
    ∀ t ∈ ss, entry d (.stmt t) sc ≤ entry d (.stmt s) sc := by
  have reader := EntryErrorLoops.readers.2.2.2 paid
    (EntryErrorLoops.readers.2.2.1 paid paid_base (fun _ _ _ _ _ _ _ _ _ => rfl))
  have keep := PassCodings.passesKeep (C := C) (Γ := Γ) (H.conditions sc) sc s
  intro t ht
  have bound := (EntryErrorLoops.loop_low (S := heads d) reader keep source prep).2
    (StatementLoopLowerReserve.scheme_terms (d sc) (d sc) .leading) ss low t ht
  simpa only [heads, scheme, Nat.add_zero] using bound

variable (d) in
/-- **What the comparisons use of the value** `D` of the component: it lies between `DispatchReserve.value` and
the repaired value, and does not rise to a statement in a block or of a rewritten `unchecked` block. The bounds do not imply
the last two. -/
structure Between (D : Call → ElabScope → Nat) : Prop where
  low : ∀ i sc, val i sc ≤ D i sc
  high : ∀ i sc, D i sc ≤ entry d i sc
  nested : ∀ {s : RawStmt} {b : List RawStmt} {t : RawStmt} {sc sc' : ElabScope}, b ∈ s.blocks → t ∈ b →
    sc'.funs = sc.funs → D (.stmt t) sc' ≤ D (.stmt s) sc
  unchecked : ∀ ss body sc, uncheckStmts ss = .ok body → ∀ t ∈ body,
    D (.stmt t) {sc with unchecked := true, top := false} ≤ D (.stmt (.unchecked ss)) sc

omit [FreshNames] in
private theorem paid_iff (s : RawStmt) (sc : ElabScope) (n : Nat) : valueAt paid (heads d) (.stmt s) sc ≤ n ↔
    val (.stmt s) sc ≤ n ∧ most (heads d sc).root (s.flatMapDeep self) + (heads d sc).unit * stmtCount s ≤ n := by
  have := deep_append (g := (heads d sc).root) (x := roots) (y := self) (n := n) s
  simp only [valueAt, value, Scheme.weight, scheme, Nat.zero_mul, Nat.add_zero, Nat.max_le] at this ⊢
  rw [show (fun s => roots s ++ self s) = paid from rfl] at this; grind

omit [FreshNames] in
/-- The rewrite of `unchecked` does not raise the self calls. -/
private theorem self_kept (low : ∀ a b : RawExpr, a.uncheck = .ok b → cnt b ≤ cnt a) :
    RaisedStatementCore.Keeps (heads d sc).root self := by
  intro s s' run
  rw [uncheckStmts.eq_def] at run
  cases s <;> try cases ‹OFMode›
  all_goals
    simp only [RawStmt.mapExprsM, bind_assoc, pure_bind] at run
    first
      | (cases run; done)
      | (repeat' (obtain ⟨_, _, next⟩ := StmtDecreases.bind_ok run; clear run; have run := next; clear next)
         cases run)
  case tryCall as _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
    have := mapM_potentials (callWeights (d sc)) RawExpr.uncheck low as _ ‹as.mapM _ = _›
    simp only [self, most, Scheme.root, scheme]; omega
  case send _ x _ a all _ _ _ _ _ _ _ =>
    have := low x _ ‹x.uncheck = _›; have := low a _ ‹a.uncheck = _›
    cases all <;> simp only [self, most, Scheme.root, scheme, exprPotentials, count] at * <;> omega
  all_goals exact Nat.zero_le _

omit [FreshNames] in
/-- **Both statement values meet `Between`**, so a theorem below that assumes `Between` applies to both, under its other premises. -/
theorem Charges.between (H : Charges R d) : Between d val ∧ Between d (entry d) := by
  have same {sc sc' : ElabScope} (h : sc'.funs = sc.funs) : heads d sc' = heads d sc := by
    simp only [heads, H.names sc sc' (by rw [h])]
  have low i sc : val i sc ≤ entry d i sc := by
    refine Nat.le_trans ?_ (valueAt_le i sc)
    cases i with
    | stmt s => exact ((paid_iff s sc _).mp (Nat.le_refl _)).1
    | _ => exact Nat.le_refl _
  have kept : StatementStructuralReserve.Kept (heads d) := .of_funs fun _ _ h => same h
  refine ⟨⟨fun _ _ => Nat.le_refl _, low, fun hb ht h => nested_le hb ht (same h),
      (StatementStructuralReserve.structural kept).unchecked⟩,
    ⟨low, fun _ _ => Nat.le_refl _, fun hb ht h => (EntryStatementValue.nested hb ht (same h)).1, ?_⟩⟩
  intro ss body sc run t ht
  refine EntryStatementValue.transfer.1
    (EntryStatementValue.unchecked_paid (sc := sc) (sc' := {sc with unchecked := true, top := false}) run (heads d) rfl
      (same rfl) t ht) ?_
  exact (RaisedStatementCore.adds_structural (c := d) (k := d) (p := .leading) paid_iff kept fun sc =>
    self_kept (StatementStructuralReserve.uncheck_scheme (d sc) (d sc) .leading)).unchecked ss body sc run t ht

/-! ## The families -/
section Families
variable {α : Type} [WellFoundedRelation α] {p : Call → ElabScope → α} {D : Call → ElabScope → Nat}

omit [FreshNames] in
/-- A drop of `p` carries over to `ahead D p` where the repaired value of the child is at most `DispatchReserve.value` of the parent. -/
theorem Between.up (B : Between d D) {i : Call} {sc' : ElabScope} (low : rel (p i sc') (p (.stmt s) sc))
    (le : entry d i sc' ≤ val (.stmt s) sc) :
    rel (ahead D p i sc') (ahead D p (.stmt s) sc) :=
  (ahead_iff low).mpr (Nat.le_trans (B.high _ _) (Nat.le_trans le (B.low _ _)))

omit [FreshNames] in
/-- A statement in a block, in a scope with the same functions. -/
theorem Between.inner (B : Between d D) {b : List RawStmt} {sc' : ElabScope} (low : rel (p (.stmt t) sc') (p (.stmt s) sc))
    (hb : b ∈ s.blocks) (ht : t ∈ b) (h : sc'.funs = sc.funs) :
    rel (ahead D p (.stmt t) sc') (ahead D p (.stmt s) sc) :=
  (ahead_iff low).mpr (B.nested hb ht h)

local macro "still" : tactic => `(tactic| (intro q none; simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, none]))

omit [FreshNames] in
/-- Leaving the top level does not raise the repaired count. -/
theorem Charges.top (H : Charges R d) {sc : ElabScope} (low : entry d i sc ≤ n) : entry d i {sc with top := false} ≤ n := by
  have same : heads d {sc with top := false} = heads d sc := by simp only [heads, H.names sc {sc with top := false} rfl]
  cases i <;> simpa only [entry, entryValue, valueAt, value, same] using low

/-- **Branches**: level. -/
theorem branch_ahead (H : Charges R d) (B : Between d D) (h : BranchBoundsV2 C p) : BranchBoundsV2 C (ahead D p) where
  branch c t e sc s hs := hs.elim (fun m => B.inner (h.branch c t e sc s hs) (.head _) m rfl)
    fun m => B.inner (h.branch c t e sc s hs) (.tail _ (.head _)) m rfl
  body a c ss sc t ht := B.inner (h.body a c ss sc t ht) (.head _) ht rfl
  message c m sc := B.up (h.message c m sc) (H.quiet (by still) (Nat.zero_le _))
  reason c c' m m' Γ sc prep lit := B.up (h.reason c c' m m' Γ sc prep lit) <| H.top (H.quiet (by still)
    (most_le.mpr (List.forall_mem_singleton.mpr (H.prep prep _ (by simp [RawStmt.exprs])))))

/-- **Hoists of own expressions**: level. -/
theorem hoist_ahead (H : Charges R d) (B : Between d D) {S : RawStmt → Prop} (h : HoistBoundsV2 C R p S)
    : HoistBoundsV2 C R (ahead D p) S where
  own s s' Γ sc chosen one prep e he i q := B.up (h.own s s' Γ sc chosen one prep e he i q)
    (H.asks q (H.prep prep e he))
  data w form m m' v x Γ sc chosen prep out := by
    refine B.up (h.data w form m m' v x Γ sc chosen prep out) (H.quiet (by unfold StmtDecreases.holder; still) ?_)
    refine most_le.mpr (List.forall_mem_singleton.mpr (Nat.le_trans (H.output sc _ _ out) (H.prep prep _ ?_)))
    rcases form with rfl | rfl <;> simp [RawStmt.exprs]
  held c c' m m' v x Γ sc chosen prep out := B.up (h.held c c' m m' v x Γ sc chosen prep out)
    (H.quiet (by unfold StmtDecreases.holder; still) (most_le.mpr (List.forall_mem_singleton.mpr
      (Nat.le_trans (H.output sc _ _ out) (H.prep prep _ (by simp [RawStmt.exprs]))))))
  read c m x sc chosen := B.up (h.read c m x sc chosen) (H.quiet (by still) (Nat.zero_le _))

/-- **Nested blocks**: level. So are source loops, given the premise `loop` that the value does not rise to a lowered statement. -/
theorem nested_ahead (B : Between d D) (h : Nested C p)
    (loop : ∀ s s' Γ sc ss, sourceLoop s = true → LoopPrepared C sc Γ s s' → Lowers sc s' ss →
      ∀ t ∈ ss, D (.stmt t) sc ≤ D (.stmt s) sc) : Nested C (ahead D p) where
  block ss sc t ht := B.inner (h.block ss sc t ht) (.head _) ht rfl
  unchecked ss body sc run t ht := (ahead_iff (h.unchecked ss body sc run t ht)).mpr (B.unchecked ss body sc run t ht)
  checked o ss sc mode t ht := B.inner (h.checked o ss sc mode t ht) (.head _) ht rfl
  loop s s' Γ sc ss source prep low t ht :=
    (ahead_iff (h.loop s s' Γ sc ss source prep low t ht)).mpr (loop s s' Γ sc ss source prep low t ht)

/-! ### Error statements -/
section Errors
variable [DecidableRel (WellFoundedRelation.rel (α := α))]

/-- **`require(c, f(as));` and `revert f(as);` drop at the repaired value**, with no drop of `p` as a premise. The rank
in the premise `out` has `p` in it. -/
theorem error_ahead (H : Charges R d) (out : HoistBuiltinDecreases.OutputsWithin R (knotWith (ElabV3.weightedRank C (ahead (entry d) p)) C)) :
    StatementRevertErrorGeneralOrder.RevertErrorBounds C R (ahead (entry d) p) ∧
      ∀ c f as sc st, StatementRequireErrorGeneralOrder.Bounds C R (ahead (entry d) p) c f as sc st :=
  ⟨EntryStatementValue.revertErr_bounds out (fun sc => ⟨_, _, H.meets sc⟩) fun _ _ _ _ => .left _ _,
    fun _ _ _ sc _ => EntryStatementValue.requireErr_bounds (H.meets sc) fun _ _ => .left _ _⟩

/-- **`revert f(as);` is level at each value that meets `Between`**, given `out` as in `error_ahead`. The drop of `p` is asked at what the
prepared arguments request (`argument`) and at each statement that encodes the hoisted arguments `values`, reached or not (`encoded`). -/
theorem revert_ahead (H : Charges R d) (B : Between d D)
    (out : HoistBuiltinDecreases.OutputsWithin R (knotWith (ElabV3.weightedRank C (ahead D p)) C))
    (argument : ∀ f as bs sc Γ, StmtDecreases.ErrorArgs C sc Γ f as bs → ∀ a ∈ bs, ∀ i, Requests C R a i →
      rel (p i sc) (p (.stmt (.revertErr f as)) sc))
    (encoded : ∀ f as bs sc Γ, StmtDecreases.ErrorArgs C sc Γ f as bs → ∀ sig values marks st memo,
      StatementRevertErrorGeneralOrder.EncodingReady C (knotWith (ElabV3.weightedRank C (ahead D p)) C) f bs sc sig values marks st memo →
        ∀ t, HoistBuiltinDecreases.Encoded (fun e => e ∈ values ∨ (∃ n, e = .num n) ∨ ∃ x, e = .name x) t →
          rel (p (.stmt t) sc) (p (.stmt (.revertErr f as)) sc)) :
    StatementRevertErrorGeneralOrder.RevertErrorBounds C R (ahead D p) := by
  have low {f as bs sc Γ} (run : StmtDecreases.ErrorArgs C sc Γ f as bs) :
      ∀ b ∈ bs, count (d sc) b ≤ val (.stmt (.revertErr f as)) sc := prepared_low (H.free sc) run fun a ha => own_le ha
  have code {f as bs sc Γ sig values marks st memo t} (run : StmtDecreases.ErrorArgs C sc Γ f as bs)
      (ready : StatementRevertErrorGeneralOrder.EncodingReady C (knotWith (ElabV3.weightedRank C (ahead D p)) C) f bs sc sig values marks st memo)
      (enc : HoistBuiltinDecreases.Encoded (fun e => e ∈ values ∨ (∃ n, e = .num n) ∨ ∃ x, e = .name x) t) :
      rel (ahead D p (.stmt t) sc) (ahead D p (.stmt (.revertErr f as)) sc) := by
    refine B.up (encoded f as bs sc Γ run sig values marks st memo ready t enc) (H.quiet (EntryStatementValue.encoded_quiet enc)
      (EntryStatementValue.encoded_low (H.free sc) ?_ enc))
    rintro e (he | ⟨x, rfl⟩ | ⟨x, rfl⟩)
    · exact operands_low (H.meets sc) out (low run) ready e he
    · exact Nat.zero_le _
    · exact Nat.zero_le _
  constructor
  case argument =>
    intro f as bs sc Γ run a ha i q; exact B.up (argument f as bs sc Γ run a ha i q) (H.asks q (low run a ha))
  case encode =>
    intro f as bs sc Γ run sig values marks st memo ready site s sc' st' memo' reached
    obtain ⟨rfl, enc⟩ := (HoistBuiltinDecreases.EncoderStatements.standard_covered
      (V := fun e => e ∈ values ∨ (∃ n, e = .num n) ∨ ∃ x, e = .name x) false _ _ _ (fun _ h => .inl h)
      (fun _ eq => by cases eq; exact .inr (.inl ⟨_, rfl⟩)) _ sc _ _).1 _ _ _ _ _ reached
    exact .right _ (code run ready enc)
  case memory =>
    intro f as bs sc Γ run sig values marks st memo ready Q b st' memo' coded _ tag s sc' _ _ reached
    obtain ⟨x, rfl⟩ := ElabControlProof.encode_result_name C _ true false _ _ _ sc _ _ _ _ _ coded
    obtain ⟨rfl, enc⟩ := (HoistBuiltinDecreases.EncoderStatements.bytes_shape
      (V := fun e => e ∈ values ∨ (∃ n, e = .num n) ∨ ∃ x, e = .name x) (.inr (.inr ⟨x, rfl⟩)) _ sc _ _).1 _ _ _ _ _ reached
    exact .right _ (code run ready enc)
end Errors
end Families

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDepthStatement.Charges.loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Charges.loop
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDepthStatement.Charges.loop_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Charges.loop_entry
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDepthStatement.Charges.between' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Charges.between
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDepthStatement.branch_ahead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms branch_ahead
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDepthStatement.hoist_ahead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms hoist_ahead
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDepthStatement.nested_ahead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms nested_ahead
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDepthStatement.error_ahead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms error_ahead
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDepthStatement.revert_ahead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms revert_ahead
end Solidity.ElabKnotLaws.RankClosed.EntryDepthStatement
