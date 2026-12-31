import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryRawPrelude
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntrySchemeLaws
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryStatementPush
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryStatementValue
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedStatementCore
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedStatementTuples
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementAbiDecodeTuples
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementClosed
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementEmptyPushPopGeneralOrder
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementLoopLowerReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementLoopNested
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementLoopPrepareReserve

/-!
# The count of opened slices at the requests of a statement

`EntryRawPrelude.ahead D p` puts a count `D` of opened slices before a rank `p`. A drop of `p` carries over exactly where `D` does
not rise. This file compares `D` at a statement and at its requests, family by family of `StatementClosed.selected`.

**Conditions on the charge** `d` (`Charges`): names that the passes write are free, `#callValue` is charged, only the names of the
functions in scope are read, the slice charges hold, the inner name of `abi.decode` costs no more than `abi.decode`, and hoisting
returns nothing that counts more. Heads cost what calls do.

**Two statement values**: the first is `DispatchReserve.value`; the repaired one, `entry d`, is `EntryStatementValue.entryValue` with the
self calls of `try` and of sends as further base calls (`paid`). Theorems with `Between` hold at both and at values between them,
but for `own_ahead`, which also needs `SelfPaid`; the others say at which value they hold. **Neither value is shown to work for every family**: self calls and `require` need the
repaired one, and source loops are settled at the first one only.

| Family | The count |
|---|---|
| `branch`; `hoist` | level (`branch_ahead`, `hoist_ahead`) |
| blocks, the `unchecked` rewrite | level (`nested_ahead`, which takes the loop comparison as a premise) |
| `Nested.loop`, a lowered source loop | level at the first value (`Charges.loop`); **open** at the repaired one |
| `Own`: transfer, hoists of a lowered loop, declarations, assignments, storage and memory initializers, compound and pushed assignments, pushes with a value, call statements | level (`own_ahead`), but for the next rows |
| `Own.tryCall`; sends | level at the repaired value, which pays for self calls (`selfPaid`, `own_ahead`); at the first value the attempted call and the write of a send can rise (`attempt_fails`, `send_fails`) |
| `Own.revertErr`; `Own.requireErr` | dropping at the repaired value (`error_ahead`); at the first value the former is level (`revert_ahead`) and the latter can rise (`require_fails`) |
| dispatches of `Own.assignCalled`, `Own.memoryCalled`, and `Own.sliceBase` | level where the callee covers the declared functions (`assign_called`, `memory_called`, `slice_ahead`) |
| `Open.pushEmpty`; `Open.pop` | level (`empty_ahead`) |
| `Open.tupleDecl`; `Open.tupleAssign` | level for charges at most one, where each dispatched callee costs what each name that a dispatch may call does (`Charges.tuple`); `abi.decode` is level (`decode_ahead`) |
| the early `#sliceDecode` | the prelude drops, from `RawOpenAgrees` (`slice_prelude`); the resumed statement is level (`slice_resumed`), and the field follows from its certificate at `ahead D p` and a transitive order (`slice_resume`) |

`own_ahead` gives the fields of `Own` in `OwnLevel`, from the same fields at `p`. Its other premises: hoisting at the new rank
returns nothing outside `R`, the value pays for self calls (`SelfPaid`), and `p` drops at a computed callee (`ComputedDrops`, at
every request) and at a value pushed to a getter (reached at the new rank), as these fields of `Own` mention the knot at the rank.

**Functions named `#slice` or `#sliceRaw`.** `nesting` charges calls of these, so a dispatch that may run one counts more. The repaired
charge `repaired` adds one at `#callValue` and, in a scope that declares such a name or `#callValue` (`Loud`), at each `Callable` name.
It keeps `Opens` (`repaired_opens`), meets `Charges` for a relation that the hoister satisfies (`repaired_outputs`), and covers every
callee in a scope that is not loud and every `Callable` callee elsewhere (`repaired_covers`). For tuples it is also asked that no fresh
name is `#slice`, `#sliceRaw` or `#callValue` (`repaired_tuple`).

**`Charges.tuple` cannot be extended to every callee by a charge of this form.** The passes write names such as `keccak256`, which must be free. In a scope
that declares `#sliceRaw` but not `keccak256`, where `keccak256` is a local of a function type, `(a, b) = keccak256();` has a candidate
request that counts more, at every charge with `Opens` that leaves written names free (`dispatch_rises`, `opens_rises`); the
candidates, `RaisedStatementTuples.Reached`, leave out some guards of production. Separately, `StatementClosed.Own` asks for such a
dispatch whatever the types are, so at every charge with `Charges` and `Opens` it fails at `ahead D p` if the contract has a function
(`memory_fails`). Other weights than those of calls were not tried.

The drop of `p` is a premise throughout. That the requests compared are all that production makes is what the landed theorems
on the families say, not this file. **`Solidity.Goals.elabKernelTotal` is not proved here.**
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntryDepthStatement
open Semantics ElabV2 ElabV3 DispatchReserve
open ElabAgree hiding entryValue
open ElabAgree.CallDispatchConditional CallArm
open ElabAgree.StmtDecreases (Prepared Passed Pushes Left Reaches CallBelow LoopPrepared Lowers loopHoists
  receiveReader sourceLoop)
open ElabAgree.HoistCallTailDecreases (Requests Output Callee)
open ElabAgree.ReceiverPushDecreases (Received getterCall)
open LoopCodings (most peak most_le peak_le)
open ElabLoopMeasure (stmtCount)
open TryPushCodings (Written)
open OutputCodings (count callWeights)
open EntryStatementValue (Base Meets Paid Quiet base_roots entryValue entryValue_le_iff errorRoots paid_of_none
  request_le valueAt valueAt_le withErrors)
open EntryRawPrelude (ahead ahead_iff Opens nesting)
open EntryStatementPush (Asked own Calls)
open StatementClosed (Own Nested Chosen)
open AnyHoistV2 (BranchBoundsV2 HoistBoundsV2 WithinV2)

/-- Read private lemmas of landed modules, instead of copying them. -/
local elab "from_module " m:ident n:ident ids:ident* : command =>
  Lean.Elab.Command.modifyScope fun s => { s with openDecls := ids.toList.map (fun id =>
    Lean.OpenDecl.explicit id.getId (Lean.mkPrivateNameCore
      (`Solidity.Correctness.Elab.KnotStable.RankClosed ++ m.getId)
      (`Solidity.ElabKnotLaws.RankClosed ++ n.getId ++ id.getId))) ++ s.openDecls }
from_module EntryStatementValue EntryStatementValue Meets.quiet operands_low prepared_low
from_module StatementLoopNested StatementLoopNested loopHoists_count
from_module TryPushCodings TryPushCodings narrowNode_le
from_module StatementStructuralReserve StatementStructuralReserve callee nameOf mapMFuel_callee
from_module StatementNamedCallGeneralOrder StatementNamedCallGeneralOrder fn_stage
from_module RaisedStatementTuples RaisedStatementTuples heads_unread keccak_free keccak_prepared
from_module StatementAbiDecodeTuples StatementAbiDecodeTuples captureData
from_module EntryRawPrelude EntryRawPrelude reached_raw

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
  slices : ∀ sc, SliceCodings.Charges (d sc)
  decode : ∀ sc, d sc abiDecodeName ≤ d sc "abi.decode"

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {d : ElabScope → String → Nat} {n : Nat}
  {sc : ElabScope} {Γ : ECtx} {s s' t : RawStmt} {e a : RawExpr} {f : String} {as bs : List RawExpr} {i : Call}

/-- The value `v` of a statement in scope `sc`, from below. -/
local notation "val" => value (heads d)
local notation "cnt" => count (d sc)
local notation "rel" => WellFoundedRelation.rel
local notation "cnts" => exprPotentials (callWeights (d sc))

omit [FreshNames] in
/-- Arguments count at most `n` together if each does. -/
private theorem args_iff {as : List RawExpr} : cnts as ≤ n ↔ ∀ a ∈ as, cnt a ≤ n :=
  ⟨fun h _ ha => Nat.le_trans (argument_le _ ha) h, potentials_le _ _ _⟩

omit [FreshNames] in
/-- An argument counts at most the call. -/
theorem parts_le (h : cnt (.call f as) ≤ n) : ∀ a ∈ as, cnt a ≤ n :=
  args_iff.mp (Nat.le_trans (Nat.le_add_left _ _) h)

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
/-- A quiet statement counts, also at the repaired value, at most its expressions. -/
theorem Charges.quiet (H : Charges R d) (q : Quiet t) (low : peak cnt t ≤ n) : entry d (.stmt t) sc ≤ n :=
  Meets.quiet (H.meets sc) q low

/-- The passes do not raise what the expressions of a statement count. -/
theorem Charges.passes (H : Charges R d) (prep : Prepared C sc Γ s s') (low : ∀ e ∈ s.exprs, cnt e ≤ n) :
    ∀ e ∈ s'.exprs, cnt e ≤ n :=
  most_le.mp (Nat.le_trans (TryPushCodings.prepared_le (H.conditions sc) prep) (most_le.mpr low))

/-- An expression that the passes leave counts at most the statement. -/
theorem Charges.prep (H : Charges R d) (prep : Prepared C sc Γ s s') : ∀ e ∈ s'.exprs, cnt e ≤ val (.stmt s) sc :=
  H.passes prep fun _ => own_le

omit [FreshNames] in
/-- Prepared arguments count at most the arguments. -/
theorem Charges.args (H : Charges R d) (prep : HoistCallTailDecreases.Prepared R as bs) (low : cnts as ≤ n) : cnts bs ≤ n :=
  args_iff.mpr fun b hb => by
    rcases prep b hb with hb | ⟨a, ha, ⟨x, rfl⟩ | h⟩
    · exact args_iff.mp low b hb
    · exact Nat.zero_le _
    · exact Nat.le_trans (H.output sc _ _ h) (args_iff.mp low a ha)

omit [FreshNames] in
/-- The call that hoisting leaves on the right counts at most the source. -/
theorem Charges.left (H : Charges R d) (left : Left R a (.call f as)) (low : cnt a ≤ n) : cnt (.call f as) ≤ n := by
  rcases left with ⟨_, h⟩ | h | ⟨_, args, _, rfl, ⟨⟩, prep, _⟩
  · exact Nat.le_trans (H.output sc _ _ h) low
  · cases h
  · exact Nat.le_trans (Nat.add_le_add_left (H.args prep (Nat.le_refl _)) _) low

omit [FreshNames] in
/-- The late copy of an argument counts nothing. -/
theorem Charges.late (H : Charges R d) (T : RawTy) (y x : String) : entry d (.stmt (.declMemory T y (some (.name x)))) sc ≤ n :=
  H.quiet (by intro q none; simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, none]) (Nat.zero_le _)

omit [FreshNames] in
/-- What hoisting an initializer, or the arguments of its call, requests. -/
theorem Charges.reaches (H : Charges R d) (q : Reaches C R a i) (low : cnt a ≤ n) : entry d i sc ≤ n := by
  rcases q with q | ⟨f, args, rfl, ⟨b, hb, q⟩ | ⟨T, y, x, rfl⟩⟩
  · exact H.asks q low
  · exact H.asks q (parts_le low b hb)
  · exact H.late T y x

omit [FreshNames] in
/-- A chain of tests is quiet if what it guards is. -/
theorem chain_quiet {tag : RawExpr} {fail : RawStmt} {body : String → RawStmt} (own : ∀ g, Quiet (body g))
    (last : fail = .revert ∨ fail = panicRevert) (cands : List (String × Nat)) : Quiet (cands.foldr
      (fun (g, t) rest => .ite (.binop .eqB tag (.num t)) [body g] [rest]) fail) := by
  intro q none
  induction cands with
  | nil => rcases last with rfl | rfl <;> simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, none, panicRevert]
  | cons _ _ ih => rw [List.foldr_cons, RawStmt.flatMapDeep_eq]; simp [RawStmt.blocks, none, own _ q none, ih]

omit [FreshNames] in
/-- A quiet statement has the same value in both. -/
theorem Charges.same (H : Charges R d) (q : Quiet t) (low : val (.stmt t) sc ≤ n) : entry d (.stmt t) sc ≤ n :=
  H.quiet q (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_add_right _ _) low))

omit [FreshNames] in
/-- The callee and the arguments of a dispatch, and names, count at most the call. -/
private theorem dispatched_le {h : RawExpr} {rest : List RawExpr} (low : cnt (.call f as) ≤ n)
    (callee : HoistCallTailDecreases.Callee sc f as h rest) {e : RawExpr} (he : e = h ∨ e ∈ rest ∨ ∃ z, e = .name z) : cnt e ≤ n := by
  rcases callee with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> rcases he with rfl | he | ⟨_, rfl⟩ <;>
    (first | exact Nat.zero_le _ | exact parts_le low _ (.head _) | exact parts_le low _ he | exact parts_le low _ (.tail _ he))

omit [FreshNames] in
/-- **The calls of a dispatch**: every candidate counts at most `n`. -/
theorem Charges.called (H : Charges R d) (low : cnt (.call f as) ≤ n)
    (cover : ∀ g, sc.funs.any (·.1 == g) = true → d sc g ≤ n) : CallBelow C sc f as fun i => entry d i sc ≤ n where
  result _ _ := low
  capture h rest callee T y e s he hs := by
    have := dispatched_le low callee he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;>
      exact H.quiet (by intro q none; simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, none])
        (most_le.mpr (by simp [RawStmt.exprs, this]))
  tree h rest callee tag dst fail ys cands ht _ _ declared last := by
    have last : fail = .revert ∨ fail = panicRevert := by simpa [panicRevert] using last
    have tag := dispatched_le low callee ht
    refine H.same (chain_quiet (body := fun g => .assign (.name dst) (.call g (ys.map .name)))
      (fun _ q none => by simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, none]) last cands) ?_
    refine chain_le (scheme_light ..) (body := fun g => .assign (.name dst) (.call g (ys.map .name))) tag cands
      (fun c hc => ⟨rfl, weight_le.mpr ⟨List.forall_mem_cons.mpr ⟨Nat.zero_le _, List.forall_mem_singleton.mpr ?_⟩,
        Nat.zero_le _, nofun⟩⟩)
      (fail_le (scheme_light ..) (Nat.le_trans (Nat.le_of_eq (H.free sc _ (.fixed (by decide)))) (Nat.zero_le _)) last)
    have none : cnts (ys.map .name) ≤ 0 := args_iff.mpr (by simp [exprPotential, callWeights])
    exact Nat.le_trans (Nat.add_le_add_left none _) (cover _ (declared c hc))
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

variable (d) in
/-- **What the comparisons use of the value** `D` of the component: it lies between `DispatchReserve.value` and
the repaired value, and does not rise to a statement in a block or of a rewritten `unchecked` block. -/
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
/-- **Both statement values lie there**, so each theorem below treats both. -/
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
  {β : Type} [WellFoundedRelation β] {q : Call → ElabScope → β}

omit [FreshNames] in
/-- A drop of `p` carries over to the pair where the repaired value of the child is below `DispatchReserve.value`. -/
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
/-- Leaving the top level does not change the count. -/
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

/-- **Nested blocks**, and source loops where the value does not rise to a lowered one: level. -/
theorem nested_ahead (B : Between d D) (h : Nested C p)
    (loop : ∀ s s' Γ sc ss, sourceLoop s = true → LoopPrepared C sc Γ s s' → Lowers sc s' ss →
      ∀ t ∈ ss, D (.stmt t) sc ≤ D (.stmt s) sc) : Nested C (ahead D p) where
  block ss sc t ht := B.inner (h.block ss sc t ht) (.head _) ht rfl
  unchecked ss body sc run t ht := (ahead_iff (h.unchecked ss body sc run t ht)).mpr (B.unchecked ss body sc run t ht)
  checked o ss sc mode t ht := B.inner (h.checked o ss sc mode t ht) (.head _) ht rfl
  loop s s' Γ sc ss source prep low t ht :=
    (ahead_iff (h.loop s s' Γ sc ss source prep low t ht)).mpr (loop s s' Γ sc ss source prep low t ht)

/-! ### Call statements -/
omit [FreshNames] in
/-- The statement `f(as);` counts at least the call. -/
theorem stmt_call : cnt (.call f as) ≤ val (.stmt (.call (.name f) as)) sc := by
  rw [call_statement]; exact Nat.le_max_right _ _

omit [FreshNames] in
private theorem order_callee {fs : List (Name × FunDecl)} (run : e.orderNamed fs = .ok a) : callee a = callee e := by
  refine mapMFuel_callee (fun a b hab => ?_) _ e a run
  cases a <;> simp only [] at hab <;> repeat' split at hab
  all_goals first
    | (cases hab; first | exact .inl rfl | exact .inr ⟨rfl, rfl⟩)
    | (repeat' (obtain ⟨_, _, next⟩ := StmtDecreases.bind_ok hab; clear hab; have hab := next; clear next
                try split at hab)
       all_goals cases hab <;> exact .inr ⟨rfl, rfl⟩)

omit [FreshNames] in
/-- The four passes on the arguments of a call. -/
private theorem list_le {F : RawExpr → Except String RawExpr} (keep : ∀ a b, F a = .ok b → cnt b ≤ cnt a)
    (run : as.mapM F = .ok bs) : cnts bs ≤ cnts as := mapM_potentials _ F keep as bs run

private theorem callValue_args (H : Charges R d) (run : fnPure C Γ (.call callValueName as) = .ok a) :
    ∃ bs, a = .call callValueName bs ∧ cnts bs ≤ cnts as := by
  have low := TryPushCodings.fnPure_le (H.conditions sc) _ _ run
  have shape : ∃ bs, a = .call callValueName bs := by
    cases as with
    | nil => rw [fnPure_call_nil] at run; cases run; exact ⟨_, rfl⟩
    | cons h as =>
      rw [fnPure_callValue C Γ _ h as (by decide) (by simp [encodeBuiltin, callValueName]) (by decide)] at run
      dsimp only at run
      split at run
      all_goals
        repeat' (obtain ⟨_, _, next⟩ := StmtDecreases.bind_ok run; clear run; have run := next; clear next)
        cases run; exact ⟨_, rfl⟩
  obtain ⟨bs, rfl⟩ := shape
  exact ⟨bs, rfl, Nat.le_of_add_le_add_left low⟩

/-- The passes on the arguments of a call statement `f(as);`, where `#callValue` is prepared as a call. -/
theorem Charges.named (H : Charges R d) (prep : StatementNamedCallGeneralOrder.NamedPrepared C sc Γ f as bs)
    : cnts bs ≤ cnts as := by
  obtain ⟨a₁, a₂, a₃, _, order, fn, bytes, narrow⟩ := prep
  have h := H.conditions sc
  refine Nat.le_trans (list_le (TryPushCodings.narrowPure_le h) narrow) (Nat.le_trans
    (list_le (TryPushCodings.bytesPure_le h) bytes) (Nat.le_trans ?_ (list_le (TryPushCodings.orderNamed_le h _) order)))
  unfold StatementNamedCallGeneralOrder.fnArgs at fn
  split at fn
  · rename_i eq; cases eq_of_beq eq
    obtain ⟨_, run, fn⟩ := StmtDecreases.bind_ok fn
    obtain ⟨_, rfl, low⟩ := callValue_args H (sc := sc) run
    cases fn; exact low
  · exact list_le (TryPushCodings.fnPure_le h) fn

omit [FreshNames] in
/-- What `entryPrefix` makes of a computed callee, and the call that the statement pays for. -/
private theorem route {e₁ : RawExpr} (same : callee e₁ = callee e) (name : ∀ g, e₁ ≠ .name g)
    (kept : ∀ b m, e = .field b m → ["push", "pop", "transfer"].contains m = false) :
    (∃ b m, ElabAgree.entryValue (entryBuiltin C (.call e₁ bs)) = .eval [.call (b ++ "." ++ m) bs] ∧
        roots (.call e as) = [.call (b ++ "." ++ m) as]) ∨
      ElabAgree.entryValue (entryBuiltin C (.call e₁ bs)) = .call (.name callValueName) (e₁ :: bs) ∧
        roots (.call e as) = [.call callValueName (e :: as)] := by
  cases e₁ with
  | name g => exact absurd rfl (name g)
  | field a m =>
    cases e with
    | field a' m' =>
      simp only [callee, Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at same
      obtain ⟨base, rfl⟩ := same
      have other := ne_true_of_eq_false (kept _ _ rfl)
      clear kept
      cases a with
      | name b =>
        cases a' <;> simp only [nameOf, Option.some.injEq, reduceCtorEq] at base
        subst base
        by_cases built : builtinMember b m = true
        · exact .inl ⟨b, m, by simp only [entryBuiltin, if_pos built, ElabAgree.entryValue], if_pos built⟩
        · exact .inr ⟨by simp only [entryBuiltin, if_neg built]; exact if_neg other,
            by simp only [roots, if_neg built, if_neg other]⟩
      | _ => cases a' <;> first | (cases base; done) | exact .inr ⟨if_neg other, if_neg other⟩
    | _ => cases same
  | _ => cases e <;> first | (cases same; done) | exact .inr ⟨rfl, rfl⟩

/-- **A call statement with a computed callee**: a call of a built-in member, or its call of `#callValue`, counts
at most the statement after the passes. -/
theorem Charges.computed (H : Charges R d) (name : ∀ g, e ≠ .name g)
    (kept : ∀ b m, e = .field b m → ["push", "pop", "transfer"].contains m = false) {q r : RawStmt}
    (prep : StatementComputedCallGeneralOrder.PreparedCall C sc Γ (.call e as) q r) :
    (∀ es, q = .eval es → ∀ x ∈ r.exprs, cnt x ≤ val (.stmt (.call e as)) sc) ∧
    ∀ xs bs, q = .call (.name callValueName) xs → r = .call (.name callValueName) bs →
      cnt (.call callValueName bs) ≤ val (.stmt (.call e as)) sc := by
  obtain ⟨o, b₁, b₂, k, memo, nextMemo, order, routed, fn, bytes, narrow⟩ := prep
  have h := H.conditions sc
  obtain ⟨e₁, he, order⟩ := StmtDecreases.bind_ok order
  obtain ⟨as₁, ha, ⟨⟩⟩ := StmtDecreases.bind_ok order
  have same := order_callee he
  have own := TryPushCodings.orderNamed_le h _ _ _ he
  have args := list_le (TryPushCodings.orderNamed_le h _) ha
  have rest : most cnt r.exprs ≤ most cnt b₁.exprs := Nat.le_trans
    (PassCodings.mapExprsM_kept (TryPushCodings.narrowPure_le h) narrow).2 (PassCodings.bytesStmt_kept h bytes).2
  have low : ∀ a ∈ as₁, cnt a ≤ val (.stmt (.call e as)) sc :=
    args_iff.mp (Nat.le_trans args (args_iff.mpr fun a ha => own_le (.tail _ ha)))
  -- what the callee is after the order of named arguments
  have name₁ : ∀ g, e₁ ≠ .name g := by
    rintro g rfl; cases e <;> cases same; exact name _ rfl
  have form := route (C := C) (as := as) (bs := as₁) same name₁ kept
  rw [routed] at form
  have pays {x} (root : roots (.call e as) = [x]) : (heads d sc).root x ≤ val (.stmt (.call e as)) sc := by
    refine Nat.le_trans ?_ (Nat.le_add_right _ _)
    refine Nat.le_trans (most_le.mp (Nat.le_refl _) x ?_) (Nat.le_max_right _ _)
    rw [RawStmt.flatMapDeep_eq, root]; exact .head _
  constructor
  · rintro es rfl x hx
    obtain ⟨b, m, eq, root⟩ | ⟨⟨⟩, _⟩ := form
    cases eq
    have run : (RawStmt.eval [.call (b ++ "." ++ m) as₁]).mapExprsM (fnPure C Γ) = .ok b₁ := by
      exact ElabControlProof.obs_lift (fun _ h => h) sc _ memo b₁ _ nextMemo fn
    refine Nat.le_trans (most_le.mp (Nat.le_trans rest (PassCodings.mapExprsM_kept (TryPushCodings.fnPure_le h) run).2)
      x hx) (most_le.mpr (List.forall_mem_singleton.mpr ?_))
    exact Nat.le_trans (Nat.add_le_add_left args _) (pays root)
  · rintro xs bs rfl rfl
    obtain ⟨_, _, ⟨⟩, _⟩ | ⟨eq, root⟩ := form
    cases eq
    have ⟨args₂, run, eq⟩ : ∃ args₂, fnPure C Γ (.call callValueName (e₁ :: as₁)) = .ok (.call callValueName args₂) ∧
        b₁ = .call (.name callValueName) args₂ := by
      rw [fn_stage] at fn
      obtain ⟨⟨⟨args₂, _⟩, _⟩, run, eq⟩ := StmtDecreases.bind_ok (x := (ElabM.lift
        (StatementNamedCallGeneralOrder.fnArgs C Γ callValueName (e₁ :: as₁))) sc (Γ, k) memo) fn
      cases eq
      have run := ElabControlProof.obs_lift (fun _ h => h) sc _ memo args₂ _ _ run
      rw [StatementNamedCallGeneralOrder.fnArgs, if_pos (by decide)] at run
      obtain ⟨a, run, eq⟩ := StmtDecreases.bind_ok run
      obtain ⟨_, rfl, _⟩ := callValue_args H (sc := sc) run
      cases eq; exact ⟨_, run, rfl⟩
    subst eq
    obtain ⟨_, ⟨⟩, fnLow⟩ := callValue_args H (sc := sc) run
    have all : cnts bs ≤ cnts (e₁ :: as₁) := Nat.le_trans (args_iff.mpr fun b hb =>
      Nat.le_trans (most_le.mp rest b (.tail _ hb)) (most_le.mpr fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Nat.zero_le _
        · exact args_iff.mp (Nat.le_refl _) x hx)) fnLow
    have := pays root
    simp only [Scheme.root, scheme, count, exprPotential, exprPotentials, callWeights] at *; omega

/-! ### Every family of `StatementClosed.Own` -/
variable [DecidableRel (WellFoundedRelation.rel (α := α))]

omit [FreshNames] in
/-- Two bounds on the calls of a dispatch combine. -/
private theorem _root_.Solidity.ElabAgree.StmtDecreases.CallBelow.map₂ {P Q T : Call → Prop} (h : CallBelow C sc f as P)
    (k : CallBelow C sc f as Q)
    (step : ∀ i, P i → Q i → T i) : CallBelow C sc f as T where
  result res w := step _ (h.result res w) (k.result res w)
  capture c rest callee T y e s he hs :=
    step _ (h.capture c rest callee T y e s he hs) (k.capture c rest callee T y e s he hs)
  tree c rest callee tag dst fail ys cands ht len few all last :=
    step _ (h.tree c rest callee tag dst fail ys cands ht len few all last)
      (k.tree c rest callee tag dst fail ys cands ht len few all last)

/-- What the value pays at a statement for the calls that the contract may make to itself. -/
structure SelfPaid (d : ElabScope → String → Nat) (D : Call → ElabScope → Nat) : Prop where
  attempt : ∀ e g args rets ok err code pnc other sc,
    d sc g ≤ D (.stmt (.tryCall e g args rets ok err code pnc other)) sc
  receive : ∀ T x r a sc, d sc "receive" + max (count (d sc) x) (count (d sc) a) ≤ D (.stmt (.send T x r a true)) sc

omit [FreshNames] in
/-- **The repaired value pays them.** -/
theorem selfPaid (d) : SelfPaid d (entry d) := by
  have root {s sc e} (h : e ∈ self s) : (heads d sc).root e ≤ entry d (.stmt s) sc := by
    refine Nat.le_trans (Nat.le_trans ?_ ((paid_iff s sc _).mp (Nat.le_refl _)).2) (valueAt_le _ _)
    exact Nat.le_trans (most_le.mp (Nat.le_refl _) e (by rw [RawStmt.flatMapDeep_eq]; exact List.mem_append_left _ h))
      (Nat.le_add_right _ _)
  exact ⟨fun e g args rets ok err code pnc other sc =>
      Nat.le_trans (Nat.le_add_right _ _) (root (e := .call g args) (.head _)),
    fun T x r a sc => by simpa [Scheme.root, exprPotentials] using root (s := .send T x r a true) (sc := sc) (.head _)⟩

private theorem passed_le (h : TryPushCodings.Conditions cnt) (run : Passed C sc Γ s s')
    : ∀ e ∈ s'.exprs, cnt e ≤ val (.stmt s) sc :=
  most_le.mp (Nat.le_trans (PassCodings.loopPrepared_kept h run).2 (most_le.mpr fun _ => own_le))

omit [FreshNames] in
/-- A push that `unchecked` writes for `0 op r`. -/
theorem Charges.pushes (H : Charges R d) {op : BinOp} {b r : RawExpr} (push : Pushes op b r t) (hb : cnt b ≤ n) (hr : cnt r ≤ n) :
    entry d (.stmt t) sc ≤ n := by
  have cast q k : d sc (tyName q k) = 0 := H.free sc _ (.type q k)
  cases push with
  | capture q k y => exact H.quiet (by still) (most_le.mpr (List.forall_mem_singleton.mpr hr))
  | @push v h =>
    have operand {v} (h : StmtDecreases.Operand r v) : cnt v ≤ n := by
      rcases h with ⟨q, k, rfl⟩ | ⟨y, rfl⟩
      · simpa [exprPotential, exprPotentials, callWeights, cast] using hr
      · exact Nat.zero_le _
    have low : cnt v ≤ n := by
      cases h <;> try have := operand ‹_›
      all_goals simp only [count, exprPotential, callWeights] at *; try omega
    have none : ∀ q : RawStmt → List RawExpr, q = withErrors paid →
        (RawStmt.call (.field b "push") [v]).flatMapDeep q = [] := by
      rintro _ rfl
      rw [RawStmt.flatMapDeep_eq]
      cases b <;> simp [withErrors, paid, roots, self, errorRoots, RawStmt.blocks, builtinMember]
    simp only [entry, entryValue, valueAt, none _ rfl, most, scheme, Nat.zero_mul, Nat.add_zero, Nat.max_zero]
    exact peak_le.mpr ⟨by simpa [RawStmt.exprs, exprPotential, callWeights] using ⟨hb, low⟩, nofun⟩

omit [FreshNames] in
/-- A statement that hoisting writes is quiet. -/
private theorem request_quiet (q : Requests C R e (.stmt t)) : Quiet t := by
  generalize same : Call.stmt t = i at q
  induction q with
  | call | named => cases same
  | operand _ _ ih => exact ih same
  | generated g =>
    cases same; intro q none; cases g with
    | power _ _ _ _ _ h | shortCircuit _ _ _ h | ternary _ _ _ h =>
      simp only [HoistCallTailDecreases.powerBlock, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl <;> simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, none]
    | assign | opAssign => simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, none]

/-- **Every request of a push or pop is level**, by `EntryStatementPush.Suits.le` at the scheme of the count. -/
theorem Charges.asked (H : Charges R d) {m : String} {b : RawExpr} (own' : m = "push" ∨ m = "pop")
    (ask : Asked C R m b as sc i) : entry d i sc ≤ val (.stmt (own m b as)) sc := by
  have low := EntryStatementPush.Suits.le (.refl (heads d)) (p := .leading)
    ⟨⟨_, _, rfl⟩, fun _ => Nat.le_refl _, H.free sc, H.output sc⟩ own' ask
  cases i with
  | stmt t =>
    refine H.same ?_ low
    cases ask with
    | copy | late => still
    | getterArgument _ _ q | ordinary _ _ _ q | argument _ _ q | hoistedArgument _ _ _ _ _ q => exact request_quiet q
  | _ => exact low

/-- The target and the amount of a send, each through the four passes. -/
theorem Charges.sent (H : Charges R d) {T : Option RawTy} {x r a x' r' a' : RawExpr}
    (prep : Prepared C sc Γ (.send T x r a true) (.send T x' r' a' true)) : cnt x' ≤ cnt x ∧ cnt a' ≤ cnt a := by
  have h := H.conditions sc
  obtain ⟨s₁, s₂, s₃, order, fn, bytes, narrow⟩ := prep
  obtain ⟨x₁, hx₁, order⟩ := StmtDecreases.bind_ok order
  obtain ⟨r₁, _, order⟩ := StmtDecreases.bind_ok order
  obtain ⟨a₁, ha₁, ⟨⟩⟩ := StmtDecreases.bind_ok order
  obtain ⟨x₂, hx₂, fn⟩ := StmtDecreases.bind_ok fn
  obtain ⟨r₂, _, fn⟩ := StmtDecreases.bind_ok fn
  obtain ⟨a₂, ha₂, ⟨⟩⟩ := StmtDecreases.bind_ok fn
  obtain ⟨_, bytes, eq⟩ := StmtDecreases.bind_ok bytes
  obtain ⟨x₃, hx₃, bytes⟩ := StmtDecreases.bind_ok bytes
  obtain ⟨r₃, _, bytes⟩ := StmtDecreases.bind_ok bytes
  obtain ⟨a₃, ha₃, ⟨⟩⟩ := StmtDecreases.bind_ok bytes
  cases eq
  obtain ⟨x₄, hx₄, narrow⟩ := StmtDecreases.bind_ok narrow
  obtain ⟨r₄, _, narrow⟩ := StmtDecreases.bind_ok narrow
  obtain ⟨a₄, ha₄, ⟨⟩⟩ := StmtDecreases.bind_ok narrow
  have all {e₀ e₁ e₂ e₃ e₄} (h₁ : e₀.orderNamed sc.funs = .ok e₁) (h₂ : fnPure C Γ e₁ = .ok e₂)
      (h₃ : bytesPure C Γ e₂ = .ok e₃) (h₄ : narrowPure C sc.unchecked Γ e₃ = .ok e₄) : cnt e₄ ≤ cnt e₀ :=
    Nat.le_trans (TryPushCodings.narrowPure_le h _ _ h₄) (Nat.le_trans (TryPushCodings.bytesPure_le h _ _ h₃)
      (Nat.le_trans (TryPushCodings.fnPure_le h _ _ h₂) (TryPushCodings.orderNamed_le h _ _ _ h₁)))
  exact ⟨all hx₁ hx₂ hx₃ hx₄, all ha₁ ha₂ ha₃ ha₄⟩

omit [FreshNames] in
private theorem reader_names (fd : FunDecl) (sc : ElabScope) :
    (receiveReader fd sc).funs.map (·.1) = sc.funs.map (·.1) := by
  simp only [receiveReader, List.map_map]
  exact List.map_congr_left fun x _ => by dsimp only [Function.comp]; split <;> rfl

/-- **The drops of `p` at a computed callee**: `StatementComputedCallGeneralOrder.Comparisons` at every
request, reached or not, as the knot that decides what is reached is that of the new rank. -/
structure ComputedDrops (C : Contract) (R : RawExpr → RawExpr → Prop) (p : Call → ElabScope → α)
    (s : RawStmt) (sc : ElabScope) (Γ : ECtx) : Prop where
  builtin : ∀ es es', StatementComputedCallGeneralOrder.PreparedCall C sc Γ s (.eval es) (.eval es') →
    ∀ e ∈ es', ∀ i, Requests C R e i → rel (p i sc) (p (.stmt s) sc)
  argument : ∀ as as', StatementComputedCallGeneralOrder.PreparedCall C sc Γ s
      (.call (.name callValueName) as) (.call (.name callValueName) as') →
    ∀ e ∈ as', ∀ i, Requests C R e i → rel (p i sc) (p (.stmt s) sc)
  lateCopy : ∀ T y x, rel (p (.stmt (.declMemory T y (some (.name x)))) sc) (p (.stmt s) sc)
  dispatch : ∀ as as' actual, StatementComputedCallGeneralOrder.PreparedCall C sc Γ s
      (.call (.name callValueName) as) (.call (.name callValueName) as') →
    HoistCallTailDecreases.Prepared R as' actual →
    rel (p (.callRet callValueName actual none 256 false false false false) sc) (p (.stmt s) sc)

/-- **Call statements with a computed callee**: level. -/
theorem computed_ahead (H : Charges R d) (B : Between d D)
    (out : WithinV2 C R (ahead D p)) (name : ∀ g, e ≠ .name g)
    (kept : ∀ b m, e = .field b m → ["push", "pop", "transfer"].contains m = false)
    (k : ComputedDrops C R p (.call e as) sc Γ) :
    StatementComputedCallGeneralOrder.Comparisons C R (ahead D p) (.call e as) sc Γ where
  builtin es es' prep x hx i q _ _ _ _ _ := B.up (k.builtin es es' prep x hx i q)
    (H.asks q ((H.computed name kept prep).1 es rfl x hx))
  argument xs bs prep x hx i q _ _ _ _ _ := B.up (k.argument xs bs prep x hx i q)
    (H.asks q (parts_le ((H.computed name kept prep).2 xs bs rfl rfl) x hx))
  lateCopy _ _ _ T y x _ _ _ _ _ := B.up (k.lateCopy T y x) (H.late T y x)
  dispatch xs bs prep st memo P actual next nextMemo run := by
    have outs : HoistCallTailDecreases.Prepared R bs actual := HoistCallTailDecreases.prepared_of_outputs
      (fun e sc st memo o st' memo' run => out e sc o ⟨st, memo, st', memo', run⟩)
      _ callValueName bs sc st memo (P, actual) next nextMemo run
    exact B.up (k.dispatch xs bs actual prep outs) (Nat.le_trans (Nat.add_le_add_left (H.args outs (Nat.le_refl _)) _)
      ((H.computed name kept prep).2 xs bs rfl rfl))

/-- The type of the field `f` of the structure `T`. -/
local elab "field% " T:term:max f:ident : term => do
  let T ← Lean.Elab.Term.elabType T
  Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
  let some name := (← Lean.instantiateMVars T).getAppFn.constName? | throwError "a structure is expected"
  Lean.Meta.withLocalDeclD `self T fun self => do Lean.Meta.inferType (← Lean.Meta.mkAppM (name ++ f.getId) #[self])

/-- **The fields of `StatementClosed.Own` that compare counts alone**: each is the field of `Own` of that name. Left out are
`assignCalled` and `memoryCalled`, which `Own` asks for whatever the types are (`memory_fails`), `sliceBase`, the error statements
`revertErr` and `requireErr`, and the four fields of the early decode: each of them has a theorem of its own. -/
structure OwnLevel (C : Contract) (R : RawExpr → RawExpr → Prop) (q : Call → ElabScope → β) [DecidableRel (WellFoundedRelation.rel (α := β))] :
    Prop where
  transfer : field% (Own C R q) transfer
  loweredLoop : field% (Own C R q) loweredLoop
  declInitLow : field% (Own C R q) declInitLow
  declInitCalled : field% (Own C R q) declInitCalled
  assignLow : field% (Own C R q) assignLow
  storageWhole : field% (Own C R q) storageWhole
  storageArgument : field% (Own C R q) storageArgument
  storageLateCopy : field% (Own C R q) storageLateCopy
  storageResult : field% (Own C R q) storageResult
  memoryLow : field% (Own C R q) memoryLow
  opAssignOther : field% (Own C R q) opAssignOther
  pushOpAssign : field% (Own C R q) pushOpAssign
  pushIncDec : field% (Own C R q) pushIncDec
  sendOperands : field% (Own C R q) sendOperands
  sendBody : field% (Own C R q) sendBody
  sendWrite : field% (Own C R q) sendWrite
  sendNested : field% (Own C R q) sendNested
  pushValue : field% (Own C R q) pushValue
  pushManyGetter : field% (Own C R q) pushManyGetter
  pushManyLateCopy : field% (Own C R q) pushManyLateCopy
  pushManyOrdinary : field% (Own C R q) pushManyOrdinary
  callName : field% (Own C R q) callName
  callMember : field% (Own C R q) callMember
  callValue : field% (Own C R q) callValue
  tryCall : field% (Own C R q) tryCall
  receiverPush : field% (Own C R q) receiverPush

/-- **The families of `StatementClosed.Own`**, at a value that pays for self calls. -/
theorem own_ahead (H : Charges R d) (B : Between d D) (out : WithinV2 C R (ahead D p)) (h : OwnLevel C R p) (paid : SelfPaid d D)
    (member : ∀ b m args, m ≠ "push" → m ≠ "pop" → m ≠ "transfer" → ∀ sc Γ, ComputedDrops C R p (.call (.field b m) args) sc Γ)
    (computed : ∀ f args, (∀ g, f ≠ .name g) → (∀ b m, f ≠ .field b m) → ∀ sc Γ, ComputedDrops C R p (.call f args) sc Γ)
    (pushed : ∀ b a, (∀ f args, b ≠ .call f args) → ∀ sc Γ r x g as x',
      Prepared C sc Γ (.call (.field b "push") [a]) (.call (.field r "push") [x]) → Received R x r g as x' →
      ∀ st memo result next nextMemo,
        knotWith (ElabV3.weightedRank C (ahead D p)) C (getterCall g as) sc st memo = .ok ((result, next), nextMemo) →
        ReceiverPushDecreases.StorageArray result.1 → ∀ i, Requests C R x' i →
          rel (p i sc) (p (.stmt (.call (.field b "push") [a])) sc)) :
    OwnLevel C R (ahead D p) := by
  have target {T x r a sc Γ x' r' a'} (prep : Prepared C sc Γ (.send T x r a true) (.send T x' r' a' true)) (b : Bool) :
      entry d (.stmt (.assign x' (.bool b))) sc ≤ D (.stmt (.send T x r a true)) sc :=
    H.quiet (by still) (most_le.mpr (List.forall_mem_cons.mpr ⟨Nat.le_trans (H.sent prep).1 (Nat.le_trans (Nat.le_trans
      (Nat.le_max_left _ _) (Nat.le_add_left _ _)) (paid.receive T x r a sc)),
      List.forall_mem_singleton.mpr (Nat.zero_le _)⟩))
  exact {
    transfer := fun e as Γ e' as' sc prep i q => by
      have ⟨he, ha⟩ := List.forall_mem_cons.mp (H.prep prep)
      exact B.up (h.transfer e as Γ e' as' sc prep i q) (q.elim (H.asks · (by simpa [exprPotential, callWeights] using he))
        fun ⟨a, m, q⟩ => H.asks q (ha a m))
    loweredLoop := fun a c ss Γ a' c' sc prep e he i q => B.up (h.loweredLoop a c ss Γ a' c' sc prep e he i q) <|
      H.asks q (Nat.le_trans (loopHoists_count (H.conditions sc) a' c' e he) (most_le.mpr (H.prep prep)))
    declInitLow := fun T x r sc Γ r' prep i q => B.up (h.declInitLow T x r sc Γ r' prep i q)
      (H.reaches q (H.prep prep r' (.head _)))
    declInitCalled := fun T x r sc Γ r' prep f as left res w => B.up (h.declInitCalled T x r sc Γ r' prep f as left res w)
      (H.left left (H.prep prep r' (.head _)))
    assignLow := fun l r sc Γ l' r' prep i q => B.up (h.assignLow l r sc Γ l' r' prep i q)
      (q.elim (H.asks · (H.prep prep l' (.head _))) (H.reaches · (H.prep prep r' (.tail _ (.head _)))))
    storageWhole := fun T x e sc Γ e' prep whole i q => B.up (h.storageWhole T x e sc Γ e' prep whole i q)
      (H.asks q (H.prep prep e' (.head _)))
    storageArgument := fun T x e sc Γ f args prep known a ha i q => B.up
      (h.storageArgument T x e sc Γ f args prep known a ha i q) (H.asks q (parts_le (H.prep prep _ (.head _)) a ha))
    storageLateCopy := fun T x e sc Γ f args prep known order U y z => B.up
      (h.storageLateCopy T x e sc Γ f args prep known order U y z) (H.late U y z)
    storageResult := fun T x e sc Γ e' prep f args call Γ' ref widths ty shape => by
      refine B.up (h.storageResult T x e sc Γ e' prep f args call Γ' ref widths ty shape) ?_
      have low := H.prep prep e' (.head _)
      cases call with
      | ordinary _ out => exact Nat.le_trans (H.output sc _ _ out) low
      | retained _ _ prep => exact Nat.le_trans (Nat.add_le_add_left (H.args prep (Nat.le_refl _)) _) low
    memoryLow := fun T x e other sc Γ r prep => by
      have k := h.memoryLow T x e other sc Γ r prep
      have low := H.prep prep r (.head _)
      exact ⟨fun U n eq i q => B.up (k.size U n eq i q) (H.asks q (by
          subst eq; simpa [exprPotential, callWeights] using low)),
        fun whole i q => B.up (k.whole whole i q) (H.asks q low),
        fun f args eq keep a ha i q => B.up (k.argument f args eq keep a ha i q) (H.asks q (parts_le (eq ▸ low) a ha)),
        fun f args eq keep order known T y z => B.up (k.lateCopy f args eq keep order known T y z) (H.late T y z)⟩
    opAssignOther := {
      left := fun op l r sc Γ l' r' other prep i q => B.up (h.opAssignOther.left op l r sc Γ l' r' other prep i q)
        (H.asks q (H.prep prep l' (.head _)))
      right := fun op l r sc Γ l' r' other prep i q => B.up (h.opAssignOther.right op l r sc Γ l' r' other prep i q)
        (H.asks q (H.prep prep r' (.tail _ (.head _))))
      rewritten := fun op l r sc Γ l' r' other re prep l₂ r₂ Γ' e hl hr narrow called => by
        refine B.up (h.opAssignOther.rewritten op l r sc Γ l' r' other re prep l₂ r₂ Γ' e hl hr narrow called) ?_
        have left := Nat.le_trans (H.output sc _ _ hl) (H.prep prep l' (.head _))
        have right : count (d sc) r₂ ≤ val (.stmt (.opAssign op l r)) sc := by
          rcases hr with ⟨x, rfl⟩ | hr
          · exact Nat.zero_le _
          · exact Nat.le_trans (H.output sc _ _ hr) (H.prep prep r' (.tail _ (.head _)))
        have node := narrowNode_le (H.conditions sc) _ _ narrow
        refine H.quiet (by still) (most_le.mpr ?_)
        simp only [RawStmt.exprs, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨left, Nat.le_trans node (by simp only [count, exprPotential, callWeights] at *; omega)⟩ }
    pushOpAssign := fun op b r sc un Γ b' r' prep t push => by
      have low := passed_le (H.conditions sc) prep
      exact B.up (h.pushOpAssign op b r sc un Γ b' r' prep t push)
        (H.pushes push (low b' (.head _)) (low r' (.tail _ (.head _))))
    pushIncDec := fun op b sc un Γ b' prep t push => B.up (h.pushIncDec op b sc un Γ b' prep t push)
      (H.pushes push (passed_le (H.conditions sc) prep b' (.head _)) (Nat.zero_le _))
    sendOperands := fun T x r a sc Γ x' r' a' prep e he i q => B.up (h.sendOperands T x r a sc Γ x' r' a' prep e he i q)
      (H.asks q (H.prep prep e (by cases T <;> rcases he with rfl | rfl <;> simp [RawStmt.exprs])))
    sendBody := fun T x r a sc Γ x' r' a' prep v out fd found plain => by
      have own := H.output sc _ _ out
      have arg : count (d sc) a' ≤ count (d sc) a := (H.sent prep).2
      refine (fun low => (ahead_iff low).mpr : rel _ _ → _ ≤ _ → _) (h.sendBody T x r a sc Γ x' r' a' prep v out fd found plain)
        (Nat.le_trans (B.high _ _) (Nat.le_trans ?_ (paid.receive T x r a sc)))
      have same : heads d (receiveReader fd sc) = heads d sc := by simp only [heads, H.names _ _ (reader_names fd sc)]
      simp only [entry, entryValue, valueAt, value, same, scheme, exprPotentials, Nat.max_zero] at *
      exact Nat.add_le_add_left (Nat.le_trans (Nat.le_trans own arg) (Nat.le_max_right _ _)) _
    sendWrite := fun T x r a sc Γ x' r' a' prep b => (fun low => (ahead_iff low).mpr : rel _ _ → _ ≤ _ → _) (h.sendWrite T x r a sc Γ x' r' a' prep b)
      (Nat.le_trans (B.high _ _) (target prep b))
    sendNested := fun T x r a sc Γ x' r' a' prep => (fun low => (ahead_iff low).mpr : rel _ _ → _ ≤ _ → _) (h.sendNested T x r a sc Γ x' r' a' prep)
      (Nat.le_trans (B.high _ _) (H.top (target prep false)))
    pushValue := fun b a plain => by
      have k := h.pushValue b a plain
      have got {sc Γ r x x' g as'} (prep : Prepared C sc Γ _ (own "push" r [x])) (h : Received R x r g as' x') :=
        Asked.received (b := b) (args := [a]) prep (.inr ⟨rfl, ⟨a, rfl⟩, x, rfl⟩) nofun h
      exact ⟨fun sc Γ r x prep e he i q => B.up (k.first sc Γ r x prep e he i q) (H.asked (.inl rfl) (.first prep he q)),
        fun sc Γ g as x prep order known T y z => B.up (k.lateCopy sc Γ g as x prep order known T y z) (H.late T y z),
        fun sc Γ r x g as x' prep path => B.up (k.getter sc Γ r x g as x' prep path) (H.asked (.inl rfl) (got prep path).1),
        fun sc Γ r x g as x' prep path st memo result next nextMemo run array i q => B.up
          (pushed b a plain sc Γ r x g as x' prep path st memo result next nextMemo run array i q)
          (H.asked (.inl rfl) ((got prep path).2 i q))⟩
    pushManyGetter := fun r a a' args sc Γ f as b b' bs prep e he i q => B.up
      (h.pushManyGetter r a a' args sc Γ f as b b' bs prep e he i q) (H.asked (.inl rfl) (.getterArgument prep he q))
    pushManyLateCopy := fun r a a' args sc Γ f as b b' bs prep order known T y x => B.up
      (h.pushManyLateCopy r a a' args sc Γ f as b b' bs prep order known T y x) (H.late T y x)
    pushManyOrdinary := fun r a a' args sc Γ e b b' bs plain prep x hx i q => B.up
      (h.pushManyOrdinary r a a' args sc Γ e b b' bs plain prep x hx i q) (H.asked (.inl rfl) (.ordinary prep plain hx q))
    callName := fun f args sc Γ => by
      have k := h.callName f args sc Γ
      have call {bs} (low : exprPotentials (callWeights (d sc)) bs ≤ exprPotentials (callWeights (d sc)) args) : count (d sc) (.call f bs) ≤ val (.stmt (.call (.name f) args)) sc :=
        Nat.le_trans (Nat.add_le_add_left low _) stmt_call
      exact {
        discard := fun e prep i q => B.up (k.discard e prep i q) (H.asks q (by
          obtain ⟨o, t, w, _, order, fn, bytes, narrow⟩ := prep
          have c := H.conditions sc
          exact Nat.le_trans (TryPushCodings.narrowPure_le c _ _ narrow) (Nat.le_trans
            (TryPushCodings.bytesPure_le c _ _ bytes) (Nat.le_trans (TryPushCodings.fnPure_le c _ _ fn)
              (call (list_le (TryPushCodings.orderNamed_le c _) order))))))
        builtin := fun bs prep un whole i q => B.up (k.builtin bs prep un whole i q) (H.asks q (call (H.named prep)))
        modular := fun op a b c prep un whole mod i q => B.up (k.modular op a b c prep un whole mod i q) (H.asks q
          ((H.conditions sc).node_le rfl (parts_le (call (H.named prep)))))
        argument := fun bs prep pre a ha i q => B.up (k.argument bs prep pre a ha i q)
          (H.asks q (parts_le (call (H.named prep)) a ha))
        lateCopy := fun bs prep pre order known T y x => B.up (k.lateCopy bs prep pre order known T y x) (H.late T y x)
        ordinary := fun bs prep pre ne cs out len => B.up (k.ordinary bs prep pre ne cs out len)
          (call (H.args out (H.named prep)))
        constructor := fun bs prep pre eq top cs out len => B.up (k.constructor bs prep pre eq top cs out len)
          (by subst eq; exact call (H.args out (H.named prep))) }
    callMember := fun b m args push pop transfer sc Γ => computed_ahead H B out nofun
      (fun _ _ eq => by cases eq; simp [push, pop, transfer]) (member b m args push pop transfer sc Γ)
    callValue := fun f args name field sc Γ => computed_ahead H B out name (fun b m eq => absurd eq (field b m))
      (computed f args name field sc Γ)
    tryCall := fun e g args rets ok err code pnc other sc => by
      have k := h.tryCall e g args rets ok err code pnc other sc
      refine ⟨fun s' Γ prep a ha i q => B.up (k.operand s' Γ prep a ha i q) (H.asks q (H.prep prep a ha)),
        fun known outside raw targets len simple => (fun low => (ahead_iff low).mpr : rel _ _ → _ ≤ _ → _) (k.attempt known outside raw targets len simple) ?_,
        fun t check => B.up (k.check t check) ?_, fun t ht => ?_, fun t ht => ?_,
        fun T x n mem => B.up (k.binder T x n mem) (H.quiet (by still) (Nat.zero_le _))⟩
      · refine Nat.le_trans (B.high _ _) (Nat.le_trans ?_ (paid.attempt e g args rets ok err code pnc other sc))
        have none : exprPotentials (callWeights (d sc)) raw ≤ 0 := args_iff.mpr fun a ha => by
          have := simple a ha
          cases a <;> first | exact Nat.zero_le _ | (cases this; done) | skip
          rename_i op b; cases op <;> cases b <;> first | exact Nat.zero_le _ | (cases this; done)
        simp only [entry, entryValue, valueAt, value, scheme, Nat.le_zero.mp none]; omega
      · cases check <;> refine H.quiet (by still) (most_le.mpr (List.forall_mem_singleton.mpr ?_))
        · rename_i q m _; unfold inTyCond; split <;> simp [exprPotential, callWeights]
        · exact Nat.zero_le _
      · refine (fun low => (ahead_iff low).mpr : rel _ _ → _ ≤ _ → _) (k.own t ht) (ht.elim (fun m => B.nested (.head _) m rfl) fun m => ?_)
        exact B.nested (.tail _ (.tail _ (.head _))) m.2 rfl
      · refine (fun low => (ahead_iff low).mpr : rel _ _ → _ ≤ _ → _) (k.clause t ht) ?_
        rcases ht with m | m | m
        · exact B.nested (.tail _ (.head _)) m rfl
        · exact B.nested (.tail _ (.tail _ (.head _))) m rfl
        · exact B.nested (.tail _ (.tail _ (.tail _ (.head _)))) m rfl
    receiverPush := by
      have k := h.receiverPush
      have got {f args a sc Γ r x x' g as'} (prep : Prepared C sc Γ _ (own "push" r [x])) (h : Received R x r g as' x') :=
        Asked.received (b := .call f args) (args := [a]) prep (.inr ⟨rfl, ⟨a, rfl⟩, x, rfl⟩) nofun h
      exact ⟨fun f args a sc Γ r b prep e he i q => B.up (k.first f args a sc Γ r b prep e he i q)
          (H.asked (.inl rfl) (.first prep he q)),
        fun f args a sc T y x => B.up (k.late f args a sc T y x) (H.late T y x),
        fun f args a sc Γ r b g as b' prep path => B.up (k.getter f args a sc Γ r b g as b' prep path)
          (H.asked (.inl rfl) (got prep path).1),
        fun f args a sc Γ r b g as b' prep path i q => B.up (k.pushed f args a sc Γ r b g as b' prep path i q)
          (H.asked (.inl rfl) ((got prep path).2 i q))⟩
    }

/-! ### Error statements -/

/-- **`require(c, f(as));` and `revert f(as);` drop at the repaired value**, whatever `p` is. -/
theorem error_ahead (H : Charges R d) (out : HoistBuiltinDecreases.OutputsWithin R (knotWith (ElabV3.weightedRank C (ahead (entry d) p)) C)) :
    StatementRevertErrorGeneralOrder.RevertErrorBounds C R (ahead (entry d) p) ∧
      ∀ c f as sc st, StatementRequireErrorGeneralOrder.Bounds C R (ahead (entry d) p) c f as sc st :=
  ⟨EntryStatementValue.revertErr_bounds out (fun sc => ⟨_, _, H.meets sc⟩) fun _ _ _ _ => .left _ _,
    fun _ _ _ sc _ => EntryStatementValue.requireErr_bounds (H.meets sc) fun _ _ => .left _ _⟩

/-- **`revert f(as);` is level at both values.** The drop of `p` is asked at each statement that encodes the
hoisted arguments `values`, reached or not. -/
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

/-! ### Dispatches -/

/-- **What a dispatch asks of the charges**: a name `f` that is no function in scope, or `#callValue`, costs at
least what each function in scope does. -/
def Covers (d : ElabScope → String → Nat) (sc : ElabScope) (f : String) : Prop :=
  ∀ g, sc.funs.any (·.1 == g) = true → d sc g ≤ d sc f

omit [FreshNames] in
/-- The calls of a dispatch to a name that covers. -/
theorem Charges.dispatch (H : Charges R d) (cover : Covers d sc f) (low : cnt (.call f as) ≤ n) :
    CallBelow C sc f as fun i => entry d i sc ≤ n :=
  H.called low fun g hg => Nat.le_trans (cover g hg) (Nat.le_trans (Nat.le_add_right _ _) low)

/-- `l = f(as);` -/
theorem assign_called (H : Charges R d) (B : Between d D) (h : Own C R p) {l r l' r' : RawExpr}
    (prep : Prepared C sc Γ (.assign l r) (.assign l' r'))
    (left : Left R r' (.call f as)) (cover : Covers d sc f) : CallBelow C sc f as fun i =>
      rel (ahead D p i sc) (ahead D p (.stmt (.assign l r)) sc) :=
  (h.assignCalled l r sc Γ l' r' prep f as left).map₂
    (H.dispatch cover (H.left left (H.prep prep r' (.tail _ (.head _))))) fun _ => B.up

/-- `T memory x = f(as);` -/
theorem memory_called (H : Charges R d) (B : Between d D) (h : Own C R p) {T : RawTy} {x : String} {r : RawExpr}
    (other : T ≠ .named "#sliceBase")
    (prep : Prepared C sc Γ (.declMemory T x (some e)) (.declMemory T x (some r)))
    (left : Left R r (.call f as)) (cover : Covers d sc f) :
    StatementMemoryInitGeneralOrder.MemoryCallBounds C sc f as fun i =>
      rel (ahead D p i sc) (ahead D p (.stmt (.declMemory T x (some e))) sc) :=
  (h.memoryCalled T x e other sc Γ r prep f as left).map₂
    (H.dispatch cover (H.left left (H.prep prep r (.head _)))) fun i => by
      cases i <;> first | exact fun low le hr hw => B.up (low hr hw) le | exact B.up

omit [DecidableRel (WellFoundedRelation.rel (α := α))] in
/-- **The slice base**: level, where every name that the prepared initializer `r` may call covers. -/
theorem slice_ahead (H : Charges R d) (B : Between d D) (h : StatementSliceBaseGeneralOrder.SliceBaseComparisons C R p)
    {x : String} :
    (∀ i, Requests C R e i → rel (ahead D p i sc) (ahead D p (.stmt (.declMemory (.named "#sliceBase") x (some e))) sc)) ∧
    ∀ Γ v, R e v → ∀ E (path : MPath C Γ.toNCtx.ctx (.ref (.array E))), synth C Γ.toNCtx v = .ok (.mpath (.ref (.array E)) path) → ∀ r,
      Prepared C sc Γ (.declMemory (.array (rawTyW (exprShape C Γ v) E "[]")) x (some v))
        (.declMemory (.array (rawTyW (exprShape C Γ v) E "[]")) x (some r)) →
      (∀ f as, Left R r (.call f as) → Covers d sc f) →
        StatementSliceBaseGeneralOrder.InitializerComparisons C R (ahead D p) (.declMemory (.named "#sliceBase") x (some e)) sc r := by
  refine ⟨fun i q => B.up (h.base x e sc i q) (H.asks q (own_le (.head _))), fun Γ v hv E path run r prep cover => ?_⟩
  have k := h.initializer x e sc Γ v hv E path run r prep
  have low : cnt r ≤ val (.stmt (.declMemory (.named "#sliceBase") x (some e))) sc := by
    refine H.passes prep ?_ r (.head _)
    simpa [RawStmt.exprs] using Nat.le_trans (H.output sc _ _ hv) (own_le (s := .declMemory _ x (some e)) (.head _))
  refine ⟨fun a eq i q => B.up (k.hoist a eq i q) (H.asks q ?_),
    fun f args eq keep a ha i q => B.up (k.argument f args eq keep a ha i q) (H.asks q (parts_le (eq ▸ low) a ha)),
    fun f args eq keep order known T y z => B.up (k.lateCopy f args eq keep order known T y z) (H.late T y z),
    fun f args left => (k.result f args left).map₂ (H.dispatch (cover f args left) (H.left left low))
      fun i low le form => B.up (low form) le⟩
  unfold StatementSliceBaseGeneralOrder.initializerHoist at eq
  split at eq
  · cases eq; simpa [exprPotential, callWeights] using low
  · split at eq <;> cases eq; exact low
  · cases eq; exact low

/-! ### Empty push and pop, and tuples -/

omit [DecidableRel (WellFoundedRelation.rel (α := α))] in
/-- **`b.push();` and `b.pop(…);`**: level. -/
theorem empty_ahead (H : Charges R d) (B : Between d D) {m : String} {b : RawExpr} (own' : m = "push" ∨ m = "pop")
    (h : StatementEmptyPushPopGeneralOrder.Bounds C R p (own m b as) m) :
    StatementEmptyPushPopGeneralOrder.Bounds C R (ahead D p) (own m b as) m :=
  { callArgument := fun sc Γ f as o prep a ha i q => B.up (h.callArgument sc Γ f as o prep a ha i q)
      (H.asked own' (.getterArgument prep ha q))
    lateCopy := fun sc Γ f as o prep order known T y x => B.up (h.lateCopy sc Γ f as o prep order known T y x) (H.late T y x)
    callGetter := fun sc Γ f as bs prep same => B.up (h.callGetter sc Γ f as bs prep same)
      (H.asked own' (.getter prep (.inl ⟨EntryStatementPush.prepared_empty prep, rfl⟩)
        (EntryStatementPush.aligned_prepared same).1 (EntryStatementPush.aligned_prepared same).2 fun _ => same))
    ordinary := fun sc Γ r o prep plain i q => B.up (h.ordinary sc Γ r o prep plain i q)
      (q.elim (fun q => H.asked own' (.ordinary prep plain (.head _) q)) fun ⟨_, ha, q⟩ =>
        H.asked own' (.ordinary prep plain (.tail _ ha) q))
    ordinaryGetter := fun sc Γ r f as prep plain out => B.up (h.ordinaryGetter sc Γ r f as prep plain out)
      (H.asked own' (.hoistedGetter prep (.inl ⟨EntryStatementPush.prepared_empty prep, rfl⟩) plain out)) }

/-- **Tuples that do not decode**: every request of `RaisedStatementTuples.Reached` is level, if the charges are at
most one and a dispatched name costs one where a head that a dispatch writes does. -/
theorem Charges.tuple (H : Charges R d) {Δ : ECtx} (one : ∀ f, d sc f ≤ 1)
    (cover : ∀ f as h rest, RaisedStatementTuples.Dispatches C sc Δ f as h rest → ∀ g, Head sc g → d sc g ≤ d sc f)
    {direct' : Bool} {ts' : List (Option RawExpr)} {r' : RawExpr} (tuple : RaisedStatementTuples.Assigns s direct' ts' r')
    (q : RaisedStatementTuples.Reached C R sc Γ Δ s i) : entry d i sc ≤ val (.stmt s) sc := by
  rcases q with _ | @⟨s', direct, ts, r, _, prep, form, q⟩
  · exact H.quiet (by still) (Nat.zero_le _)
  have rhs : cnt r ≤ val (.stmt s) sc := H.prep prep r (by cases form <;> simp [RawStmt.exprs])
  -- the landed comparison, at heads that all cost the most that a dispatch asks for
  have main (t) (eq : i = .stmt t) (quiet : Quiet t) : entry d (.stmt t) sc ≤ val (.stmt s) sc := by
    have calm {t : RawStmt} (none : t.flatMapDeep roots = []) (c : Nat) :
        value (fun sc => scheme (d sc) (fun _ => c) .leading) (.stmt t) sc = val (.stmt t) sc := by
      simp only [value, Scheme.weight, none, most, scheme]
    have none : t.flatMapDeep roots = [] := quiet roots fun t h => by cases t <;> first | rfl | cases h
    subst eq
    refine H.same quiet ?_
    have ⟨c, heads, enter⟩ : ∃ c, (∀ g, Head sc g → d sc g ≤ c) ∧ ∀ f as h rest,
        RaisedStatementTuples.Dispatches C sc Δ f as h rest → c ≤ d sc f := by
      by_cases hc : ∃ g, Head sc g ∧ d sc g = 1
      · obtain ⟨g, hg, eq⟩ := hc
        exact ⟨1, fun g _ => one g, fun f as h rest m => eq ▸ cover f as h rest m g hg⟩
      · exact ⟨0, fun g hg => by have := one g; have : d sc g ≠ 1 := fun eq => hc ⟨g, hg, eq⟩; omega,
          fun _ _ _ _ _ => Nat.zero_le _⟩
    have suits : RaisedStatementTuples.Suits C R (fun sc => scheme (d sc) (fun _ => c) .leading) sc :=
      { pays := fun _ => ⟨scheme_light .., heads, fun _ => Nat.le_refl _⟩
        passes := PassCodings.prepared_peak (H.conditions sc)
        asks := fun q => by
          have same := (heads_unread (c := d) (h := fun _ _ => c) (p := .leading) (sc := sc) q).trans
            (heads_unread (c := d) (h := d) (p := .leading) (sc := sc) q).symm
          exact Nat.le_trans (Nat.le_of_eq same) (Nat.le_trans (H.between.1.high _ _) (H.asks q (Nat.le_refl _)))
        keeps := H.output sc }
    have low := RaisedStatementTuples.reached_le suits (fun f as enters => by
      obtain ⟨_, _, _, _, _, ⟨_, _, ⟨⟩⟩ | ⟨h, rest, _, _, _, _, m, _⟩⟩ := enters
      exact enter f as h rest m) (.request prep form q)
    rwa [calm none, calm (by cases tuple <;> simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, roots])] at low
  cases q with
  | argument ha q => exact H.asks q (parts_le rhs _ ha)
  | lateCopy T y x => exact H.late T y x
  | result _ prepared => exact Nat.le_trans (Nat.add_le_add_left (H.args prepared (Nat.le_refl _)) _) rhs
  | component c => cases c <;> exact main _ rfl (by still)
  | capture _ h => obtain ⟨_, _, _, _, rfl | rfl | rfl⟩ := h <;> exact main _ rfl (by still)
  | chain _ _ _ _ _ last =>
    exact main _ rfl (chain_quiet (body := fun g => .tupleAssign ts (.call g _)) (fun _ => by still) last _)
  | _ => exact main _ rfl (by still)

omit [FreshNames] in
private theorem heads_low (H : Charges R d) {x : String} {e : RawExpr} {ts : List RawExpr}
    (low : cnt (.call "abi.decode" [e, .tuple ts]) ≤ n) (k : Nat) :
    cnt e ≤ n ∧ cnt ((abiDecodeHeads C x ts (if e.isSliceView then e else .name x)).2 k) ≤ n := by
  have decode := H.decode sc
  have item : cnt ts[k]! ≤ exprPotentials (callWeights (d sc)) ts := by
    by_cases h : k < ts.length
    · rw [getElem!_pos ts k h]; exact argument_le _ (List.getElem_mem h)
    · rw [getElem!_neg ts k h]; exact Nat.zero_le _
  have base : cnt (if e.isSliceView then e else .name x) ≤ cnt e := by split <;> first | exact Nat.le_refl _ | exact Nat.zero_le _
  simp only [abiDecodeHeads, count, exprPotential, exprPotentials, callWeights] at *
  omega

omit [FreshNames] in
/-- **`(…) = abi.decode(e, (ts));`**: the data and each component are level with any bound on the call. -/
theorem Charges.decoded (H : Charges R d) {x : String} {e : RawExpr} {ts : List RawExpr}
    (low : cnt (.call "abi.decode" [e, .tuple ts]) ≤ n) :
    (∀ vs, ∀ t ∈ StatementAbiDecodeTuples.decodeDecls C x vs e ts, entry d (.stmt t) sc ≤ n) ∧
    ∀ ls : List (Option RawExpr), (∀ l, some l ∈ ls → cnt l ≤ n) →
      ∀ t ∈ StatementAbiDecodeTuples.decodeAssigns C x ls e ts, entry d (.stmt t) sc ≤ n := by
  have one := heads_low H (C := C) (x := x) low
  have data : ∀ t ∈ captureData x e, entry d (.stmt t) sc ≤ n := by
    unfold captureData; split
    · nofun
    · exact List.forall_mem_singleton.mpr (H.quiet (by still) (most_le.mpr (List.forall_mem_singleton.mpr (one 0).1)))
  constructor
  · intro vs t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact data t ht
    obtain ⟨⟨v, k⟩, _, eq⟩ := List.mem_filterMap.mp ht
    cases v <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at eq
    subst eq
    have low := (one k).2
    generalize (abiDecodeHeads C x ts (if e.isSliceView then e else .name x)).2 k = w at low ⊢
    split <;> try split
    all_goals exact H.quiet (by still) (most_le.mpr (List.forall_mem_singleton.mpr low))
  · intro ls targets t ht
    rcases List.mem_append.mp ht with ht | ht
    · exact data t ht
    obtain ⟨⟨l, k⟩, mem, eq⟩ := List.mem_filterMap.mp ht
    cases l <;> simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at eq
    subst eq
    exact H.quiet (by still) (most_le.mpr (by
      simpa [RawStmt.exprs] using ⟨targets _ (List.fst_mem_of_mem_zipIdx mem), (one k).2⟩))

omit [DecidableRel (WellFoundedRelation.rel (α := α))] in
/-- **`abi.decode` tuples**: level, in the form that the premises `low` of `StatementAbiDecodeTuples.tupleDecl` and `tupleAssign`
have, from the same drops of `p`. -/
theorem decode_ahead (H : Charges R d) (B : Between d D) {r r₁ e : RawExpr} {ts : List RawExpr} {x : String} :
    (∀ vs, r.orderNamed sc.funs = .ok r₁ → fnPure C Γ r₁ = .ok (.call "abi.decode" [e, .tuple ts]) →
      ∀ t ∈ StatementAbiDecodeTuples.decodeDecls C x vs e ts, rel (p (.stmt t) sc) (p (.stmt (.tupleDecl vs r)) sc) →
        rel (ahead D p (.stmt t) sc) (ahead D p (.stmt (.tupleDecl vs r)) sc)) ∧
    ∀ ls ls₁ ls₂, (RawStmt.tupleAssign ls r).mapExprsM (·.orderNamed sc.funs) = .ok (.tupleAssign ls₁ r₁) →
      (RawStmt.tupleAssign ls₁ r₁).mapExprsM (fnPure C Γ) = .ok (.tupleAssign ls₂ (.call "abi.decode" [e, .tuple ts])) →
      ∀ t ∈ StatementAbiDecodeTuples.decodeAssigns C x ls₂ e ts, rel (p (.stmt t) sc) (p (.stmt (.tupleAssign ls r)) sc) →
        rel (ahead D p (.stmt t) sc) (ahead D p (.stmt (.tupleAssign ls r)) sc) := by
  have c := H.conditions sc
  constructor
  · intro vs order fn t ht low
    exact B.up low ((H.decoded (Nat.le_trans (TryPushCodings.fnPure_le c _ _ fn) (Nat.le_trans
      (TryPushCodings.orderNamed_le c _ _ _ order) (own_le (s := .tupleDecl vs r) (.head _))))).1 vs t ht)
  · intro ls ls₁ ls₂ order fn t ht low
    have kept := most_le.mp (Nat.le_trans ((PassCodings.mapExprsM_kept (TryPushCodings.orderNamed_le c _) order).trans
      (PassCodings.mapExprsM_kept (TryPushCodings.fnPure_le c) fn)).2 (most_le.mpr fun _ => own_le))
    exact B.up low ((H.decoded (kept _ (by simp [RawStmt.exprs]))).2 ls₂ (fun l hl => kept l (by simp [RawStmt.exprs, hl])) t ht)

/-! ### The early form `#sliceDecode` -/

/-- **The prelude of a raw view drops**, whatever `p` is. -/
theorem slice_prelude (H : Charges R d) (B : Between d D) (opens : ∀ sc, Opens (d sc))
    (agrees : SliceRawOpenTransfer.RawOpenAgrees)
    {view : RawExpr} {rest : List RawExpr} (hp : .call f (view :: rest) ∈ s.exprs) (sc : ElabScope) (st) (memo : CallMemo) :
    StatementSliceTuplesGeneralOrder.PreludeDecrease C (ahead D p) s view sc st memo :=
  fun _ _ _ run t _ _ reached => by
    obtain ⟨_, b, i, j, rfl, ho, mem⟩ := reached_raw run reached
    have drop := EntryRawPrelude.depth_statement (h := d) (opens sc) agrees hp ho mem
    have quiet : Quiet t := by
      cases EntryRawPrelude.parts_writes (SliceOpenBoundsV2.flat_count (d sc)) (opens sc).nodes (opens sc).plain
        (agrees _ _ _ _ _ _ ho) _ mem <;> still
    have low := H.same (sc := sc) quiet (Nat.le_refl _)
    exact .right _ (.left _ _ (Nat.lt_of_le_of_lt (B.high _ _) (Nat.lt_of_le_of_lt low
      (Nat.lt_of_lt_of_le drop (B.low _ _)))))

omit [FreshNames] in
/-- The statement that resumes after the prelude is level with the tuple statement. -/
theorem slice_resumed (H : Charges R d) {tuple : RawExpr → RawStmt}
    (form : (∃ vs, tuple = .tupleDecl vs) ∨ ∃ ls, tuple = .tupleAssign ls) {t : String} {view : RawExpr}
    {rest : List RawExpr} {v : SliceView} {pre : List RawStmt} (run : inlineSliceOpen t view = .ok (v, pre)) :
    entry d (.stmt (StatementSliceTuplesGeneralOrder.resumed tuple rest v)) sc ≤
      val (.stmt (tuple (.call "#sliceDecode" (view :: rest)))) sc := by
  have low := SliceCodings.request_count (H.slices sc) (H.output sc) (.decode rest run)
  have own e (he : e ∈ (tuple (.call "#sliceDecode" (view :: rest))).exprs) := own_le (d := d) (sc := sc) he
  rcases form with ⟨vs, rfl⟩ | ⟨ls, rfl⟩ <;>
    refine H.quiet (by still) (most_le.mpr fun e he => ?_)
  · cases List.mem_singleton.mp he; exact Nat.le_trans low (own _ (.head _))
  · rcases List.mem_append.mp he with he | he
    · exact own _ (List.mem_append_left _ he)
    · cases List.mem_singleton.mp he
      exact Nat.le_trans low (own _ (List.mem_append_right _ (.head _)))

/-- **The resumed decode**, in a transitive order, from a certificate of the resumed statement at the new rank
and the drop of `p` to that statement. -/
theorem slice_resume (H : Charges R d) (B : Between d D) (trans : ∀ a b c : α, rel a b → rel b c → rel a c)
    {tuple : RawExpr → RawStmt} (form : (∃ vs, tuple = .tupleDecl vs) ∨ ∃ ls, tuple = .tupleAssign ls)
    {view : RawExpr} {rest : List RawExpr} (sc st memo)
    (cert : ∀ v st memo, StmtArmConditional.StmtSelectedDecreasesAt C (ahead D p)
      (StatementSliceTuplesGeneralOrder.resumed tuple rest v) sc st memo)
    (drop : ∀ t v pre, inlineSliceOpen t view = .ok (v, pre) → WellFoundedRelation.rel
      (p (.stmt (StatementSliceTuplesGeneralOrder.resumed tuple rest v)) sc)
      (p (.stmt (tuple (.call "#sliceDecode" (view :: rest)))) sc)) :
    StatementSliceTuplesGeneralOrder.ResumeDecrease C (ahead D p) tuple view rest sc st memo := by
  intro opened mid mm run P next nm _
  obtain ⟨t, ho⟩ := HoistBuiltinDecreases.open_shape view _ _ _ _ _ _ run
  obtain ⟨sites, trace, below⟩ := cert opened.1 next nm
  have step := B.up (drop t opened.1 opened.2 ho) (slice_resumed H form ho)
  have pair {a b c : Nat × α} (h : Prod.Lex (· < ·) rel a b)
      (g : Prod.Lex (· < ·) rel b c) : Prod.Lex (· < ·) rel a c := by
    simp only [Prod.lex_def] at *
    rcases h with h | ⟨h, r⟩ <;> rcases g with g | ⟨g, r'⟩
    · exact .inl (Nat.lt_trans h g)
    · exact .inl (g ▸ h)
    · exact .inl (h ▸ g)
    · exact .inr ⟨h.trans g, trans _ _ _ r r'⟩
  refine ⟨sites, trace, fun site hs => (Prod.lex_def.mp (below site hs)).elim (fun h => .left _ _ h) fun ⟨eq, h⟩ => ?_⟩
  exact Prod.lex_def.mpr (.inr ⟨eq, pair h step⟩)
end Families

/-! ## The repaired charge -/

/-- A scope that declares a name whose call opens a slice or runs a function value. -/
def Loud (sc : ElabScope) : Prop := ∃ g ∈ sc.funs.map (·.1), g ∈ ["#slice", "#sliceRaw", callValueName]

/-- **Where the count pays in advance**: at `#callValue`, and in a loud scope at each `Callable` name. -/
def Reserved (sc : ElabScope) (f : String) : Prop := f = callValueName ∨ Loud sc ∧ Callable f

/-- **The repaired charge**: one for each opened slice, and one at each reserved name. -/
noncomputable def repaired (sc : ElabScope) : String → Nat := charge (Reserved sc) 1 nesting

omit [FreshNames] in
/-- Names that the repaired charge leaves as they are. -/
private abbrev unpaid : List String := sliceViewName :: "#sliceIndex" :: abiDecodeName :: SliceRawBoundsReserved.nodeNames

omit [FreshNames] in
private theorem unreserved {sc : ElabScope} {f : String} (h : f ∈ unpaid) :
    ¬ Reserved sc f := by
  have key : f ≠ callValueName ∧ (f.get 0 = '#' ∨ byteBuiltin f = true) := by revert f; decide
  rintro (h | ⟨_, h | ⟨h, h', _⟩⟩)
  · exact key.1 h
  · exact key.1 h
  · exact key.2.elim h fun k => by rw [h'] at k; cases k

omit [FreshNames] in
/-- **It keeps `Opens`.** -/
theorem repaired_opens (sc : ElabScope) : Opens (repaired sc) :=
  EntryRawPrelude.nesting_opens.charge fun _ hf => unreserved (.tail _ (.tail _ (.tail _ hf)))

omit [FreshNames] in
/-- It is at most one. -/
theorem repaired_one (sc : ElabScope) (f : String) : repaired sc f ≤ 1 :=
  Nat.le_trans (charge_le _ f).2 (Nat.max_le.mpr ⟨EntryRawPrelude.nesting_routes.2.2.2 f, Nat.le_refl _⟩)

omit [FreshNames] in
/-- **It meets the conditions**, if hoisted outputs do not cost more than their source. -/
theorem repaired_charges (output : ∀ sc a b, R a b → count (repaired sc) b ≤ count (repaired sc) a) : Charges R repaired where
  free sc f h := (if_neg fun k => callable_written f h (k.elim .inl (·.2))).trans (EntryRawPrelude.nesting_routes.2.1 f h)
  callValue sc := by rw [repaired, charge, if_pos (.inl rfl)]; omega
  names sc sc' h := by simp only [repaired, funext_iff]; intro f; unfold charge Reserved Loud; rw [h]
  output := output
  slices sc := by
    have out {f} (h : f ∈ unpaid) : repaired sc f = nesting f :=
      if_neg (unreserved h)
    constructor
    · rw [out (by decide), out (by decide)]; decide
    · rw [out (by decide), out (by decide), out (by decide)]; decide
  decode sc := Nat.le_trans (Nat.le_of_eq (if_neg (unreserved (by decide)))) (by
    rw [show nesting abiDecodeName = 0 by decide]; exact Nat.zero_le _)

/-- **The hoister meets the condition on outputs**, at every knot measured by a rank `μ`. -/
theorem repaired_outputs {α : Type} [WellFoundedRelation α] [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : Call → ElabScope → α) (C : Contract) : Charges (fun e a => ∀ sc, count (repaired sc) a ≤ count (repaired sc) e) repaired ∧
      HoistBuiltinDecreases.OutputsWithin (fun e a => ∀ sc, count (repaired sc) a ≤ count (repaired sc) e) (knotWith μ C) := by
  have charges : Charges (fun e a => ∀ sc, count (repaired sc) a ≤ count (repaired sc) e) repaired :=
    repaired_charges fun sc _ _ h => h sc
  exact ⟨charges, fun e sc a run => (SliceCodings.outputsWithin_count μ C
    (fun sc f s => charges.free sc f (EntrySchemeLaws.silent_written s)) e sc a run).1⟩

omit [FreshNames] in
/-- The names of an opened slice and of the call of a function value cost no more than `f`, if `f` is reserved wherever one
of them may be called. -/
private theorem reserve_le {g : String} (h : ¬ Loud sc ∨ Callable f)
    (out : Loud sc ∨ g ∉ ["#slice", "#sliceRaw", callValueName]) :
    repaired sc g ≤ repaired sc f := by
  rcases Classical.em (Loud sc) with loud | calm
  · refine Nat.le_trans (repaired_one sc g) ?_
    rw [repaired, charge, if_pos (.inr ⟨loud, h.resolve_left (absurd loud)⟩)]; exact Nat.le_max_right _ _
  · have out := out.resolve_left calm
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.zero_le _)
    rw [repaired, charge, if_neg fun k => k.elim (fun h => out (by simp [h])) fun k => calm k.1, nesting,
      if_neg fun k => out (by rcases k with h | h <;> simp [h])]

omit [FreshNames] in
/-- **It covers every callable name**, and every name where the scope is not loud. -/
theorem repaired_covers (sc : ElabScope) (h : ¬ Loud sc ∨ Callable f) : Covers repaired sc f := fun g hg => by
  obtain ⟨x, hx, eq⟩ := List.any_eq_true.mp hg
  exact reserve_le h ((Classical.em (Loud sc)).imp_right fun calm m => calm ⟨g, List.mem_map.mpr ⟨x, hx, eq_of_beq eq⟩, m⟩)

/-- **Tuples that do not decode, at the repaired charge**: level, where each name that is dispatched is `Callable`, or the scope
is not loud, if no generated name clashes with the three reserved ones (`fresh`). -/
theorem repaired_tuple (H : Charges R repaired) {Δ : ECtx} (fresh : ∀ k, seName k ∉ ["#slice", "#sliceRaw", callValueName])
    (names : ∀ f as h rest, RaisedStatementTuples.Dispatches C sc Δ f as h rest →
      ¬ Loud sc ∨ Callable f) {direct : Bool} {ts : List (Option RawExpr)} {r : RawExpr} (tuple : RaisedStatementTuples.Assigns s direct ts r)
    (q : RaisedStatementTuples.Reached C R sc Γ Δ s i) : entry repaired i sc ≤ value (heads repaired) (.stmt s) sc :=
  H.tuple (repaired_one sc) (fun f as h rest m g hg => by
    have free {g} (w : Written g) : repaired sc g ≤ repaired sc f := Nat.le_trans (Nat.le_of_eq (H.free sc g w)) (Nat.zero_le _)
    rcases hg with ⟨k, rfl⟩ | hg | rfl | rfl
    · exact reserve_le (names f as h rest m) (.inr (fresh k))
    · exact repaired_covers sc (names f as h rest m) g hg
    · exact free (.fixed (by decide))
    · exact free (.primitive (.inr (.inr (.inr rfl))))) tuple q

/-! ## Where the count rises -/

section Rises
variable {C : Contract} {d : ElabScope → String → Nat} {R : RawExpr → RawExpr → Prop}

/-- **The obstruction at a tuple**: where `keccak256` is a local of a function type and `g` is declared, no charge
that is free at the names the passes write and positive at `g` keeps `(a, b) = keccak256();` level: the chain that
calls `g`, a candidate request (`RaisedStatementTuples.Reached`), costs more, in both values. That production makes it is not
proved: `Reached` leaves out some guards. -/
theorem dispatch_rises {sc : ElabScope} {Γ : ECtx} {g : String} (free : d sc "keccak256" = 0) (pos : 0 < d sc g)
    (scope : sc.funs.any (·.1 == g) = true) (own : sc.funs.all (·.1 != "keccak256") = true)
    (typed : ∃ ty, fnTyOfExpr C Γ (.name "keccak256") = some ty) :
    ∃ t, RaisedStatementTuples.Reached C R sc Γ Γ RaisedStatementTuples.keccakPair (.stmt t) ∧
      value (heads d) (.stmt RaisedStatementTuples.keccakPair) sc < value (heads d) (.stmt t) sc ∧
      entry d (.stmt RaisedStatementTuples.keccakPair) sc < entry d (.stmt t) sc := by
  refine ⟨StatementTupleDispatch.tree [some (.name "a"), some (.name "b")] (.name "keccak256") [] [(g, 1)] .revert,
    .request (keccak_prepared C sc _) (.assign _ _) (.chain ⟨.inr ⟨own, rfl, rfl⟩, typed⟩ (.inr ⟨_, rfl⟩)
      nofun rfl (List.forall_mem_singleton.mpr scope) (.inl rfl)), ?_⟩
  have low : value (heads d) (.stmt RaisedStatementTuples.keccakPair) sc ≤ 0 := keccak_free (scheme_light ..) free
  have high := Nat.lt_of_not_le fun low => Nat.not_le_of_lt pos (RaisedStatementTuples.chain_call (S := heads d) (sc := sc)
    (ts := [some (.name "a"), some (.name "b")]) (tag := .name "keccak256") (as := []) (fail := .revert)
    (cands := [(g, 1)]) (n := 0) low (g, 1) (.head _))
  refine ⟨Nat.lt_of_le_of_lt low high, Nat.lt_of_le_of_lt ?_ (Nat.lt_of_lt_of_le high
    ((paid_iff _ sc _).mp (valueAt_le _ _)).1)⟩
  have : entry d (.stmt RaisedStatementTuples.keccakPair) sc = value (heads d) (.stmt RaisedStatementTuples.keccakPair) sc := by
    simp [entry, EntryStatementValue.entryValue, valueAt, value, Scheme.weight, RaisedStatementTuples.keccakPair,
      RawStmt.flatMapDeep_eq, RawStmt.blocks, withErrors, paid, roots, self, errorRoots]
  exact this ▸ low

/-- **No charge that opens slices escapes it**: `Opens` asks for a positive charge at `#sliceRaw`. So the exclusion of
names that the passes write in `repaired_covers` cannot be dropped by another choice of charge. -/
theorem opens_rises {sc : ElabScope} {Γ : ECtx} (opens : Opens (d sc)) (free : ∀ f, Written f → d sc f = 0)
    (scope : sc.funs.any (·.1 == "#sliceRaw") = true) (own : sc.funs.all (·.1 != "keccak256") = true)
    (typed : ∃ ty, fnTyOfExpr C Γ (.name "keccak256") = some ty) :
    ∃ t, RaisedStatementTuples.Reached C R sc Γ Γ RaisedStatementTuples.keccakPair (.stmt t) ∧
      value (heads d) (.stmt RaisedStatementTuples.keccakPair) sc < value (heads d) (.stmt t) sc ∧
      entry d (.stmt RaisedStatementTuples.keccakPair) sc < entry d (.stmt t) sc :=
  dispatch_rises (free _ (.fixed (by decide))) opens.positive scope own typed

/-! ### Fields that the count cannot meet, whatever `p` is -/
variable {α : Type} [WellFoundedRelation α] {p : Call → ElabScope → α} {D : Call → ElabScope → Nat}

omit [FreshNames] in
private theorem level {i j : Call} {sc sc' : ElabScope} (h : rel (ahead D p i sc) (ahead D p j sc')) :
    D i sc ≤ D j sc' := by
  rcases Prod.lex_def.mp h with h | h
  · exact Nat.le_of_lt h
  · exact Nat.le_of_eq h.1

/-- **`bytes memory x = keccak256();` breaks `Own.memoryCalled`** at both values, in a scope that declares `#sliceRaw`: that
field asks for the dispatch of every name, and the chain that calls `#sliceRaw` counts one. So `Own` fails at
`ahead D p` for a charge that opens slices if the contract has a function: `OwnLevel` leaves the field out. -/
theorem memory_fails [DecidableRel (WellFoundedRelation.rel (α := α))] (H : Charges R d) (B : Between d D)
    (opens : ∀ sc, Opens (d sc))
    (funs : C.funs ≠ []) : ¬ Own C R (ahead D p) := fun own => by
  let sc := LeadingCount.declares "#sliceRaw"
  have prep : Prepared C sc [] (.declMemory (.named "bytes") "x" (some (.call "keccak256" [])))
      (.declMemory (.named "bytes") "x" (some (.call "keccak256" []))) := by
    obtain ⟨_, _, _, h₁, h₂, h₃, h₄⟩ := keccak_prepared C sc []
    obtain ⟨_, _, h₁⟩ := StmtDecreases.bind_ok h₁
    obtain ⟨r₁, k₁, ⟨⟩⟩ := StmtDecreases.bind_ok h₁
    obtain ⟨_, _, h₂⟩ := StmtDecreases.bind_ok h₂
    obtain ⟨r₂, k₂, ⟨⟩⟩ := StmtDecreases.bind_ok h₂
    obtain ⟨_, h₃, eq⟩ := StmtDecreases.bind_ok h₃
    obtain ⟨_, _, h₃⟩ := StmtDecreases.bind_ok h₃
    obtain ⟨r₃, k₃, ⟨⟩⟩ := StmtDecreases.bind_ok h₃
    cases eq
    obtain ⟨_, _, h₄⟩ := StmtDecreases.bind_ok h₄
    obtain ⟨r₄, k₄, eq⟩ := StmtDecreases.bind_ok h₄
    cases eq
    refine ⟨.declMemory (.named "bytes") "x" (some r₁), .declMemory (.named "bytes") "x" (some r₂),
      .declMemory (.named "bytes") "x" (some r₃), ?_, ?_, ?_, ?_⟩ <;>
      simp only [bytesStmt, RawStmt.mapExprsM, Option.mapM, k₁, k₂, k₃, k₄] <;> rfl
  have low := level ((own.memoryCalled _ _ _ (by simp) sc [] _ prep "keccak256" []
    (.inr (.inr ⟨_, _, _, rfl, rfl, nofun, Nat.le_refl _⟩))).tree (.name "keccak256") [] (.inr ⟨by decide, rfl, rfl⟩)
      (.name "keccak256") "y" .revert [] [("#sliceRaw", 1)] (.inl rfl) rfl
      (List.length_pos_iff.mpr funs) (List.forall_mem_singleton.mpr (by decide)) (.head _))
  have zero : entry d (.stmt (.declMemory (.named "bytes") "x" (some (.call "keccak256" [])))) sc ≤ 0 :=
    H.quiet (by intro q none; simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, none]) (most_le.mpr (List.forall_mem_singleton.mpr
      (Nat.le_of_eq (H.free sc _ (.fixed (by decide))))))
  have call : count (d sc) (.call "#sliceRaw" []) ≤ value (heads d) (.stmt (.assign (.name "y") (.call "#sliceRaw" []))) sc :=
    own_le (.tail _ (.head _))
  have pos := (opens sc).positive
  have := Nat.le_trans (Nat.le_trans call (nested_le (S := heads d) (sc' := sc) (List.Mem.head _) (List.Mem.head _) rfl))
    (Nat.le_trans (B.low _ _) (Nat.le_trans low (Nat.le_trans (B.high _ _) zero)))
  exact absurd (Nat.le_trans (Nat.le_add_right _ _) this) (Nat.not_le_of_lt pos)

/-- **`try this.#sliceRaw() {}` breaks `Own.tryCall` at `DispatchReserve.value`**, where the contract has such an external
function: the statement counts nothing, and the call that it attempts counts one. The repaired value pays (`selfPaid`). -/
theorem attempt_fails [DecidableRel (WellFoundedRelation.rel (α := α))] (opens : ∀ sc, Opens (d sc))
    (external : fnExternalEntry C "#sliceRaw" = true) : ¬ Own C R (ahead (value (heads d)) p) := fun own => by
  have low := level ((own.tryCall (.name "this") "#sliceRaw" [] [] [] [] none [] [] (LeadingCount.declares "#sliceRaw")).attempt
    (by decide) external [] false rfl nofun)
  have pos := (opens (LeadingCount.declares "#sliceRaw")).positive
  simp [value, Scheme.weight, RawStmt.flatMapDeep_eq, RawStmt.blocks, roots, scheme, stmtCount,
    peak, LoopCodings.peaks, most, exprPotentials, exprPotential, callWeights] at low
  omega

private theorem raw_bytes : bytesPure C [] (.call "#sliceRaw" []) = pure (.call "#sliceRaw" []) := by
  have ty : bytesTy? "#sliceRaw" = none := by
    unfold bytesTy?; rw [HoistConditional.prefix_first_ne_export _ "bytes" (by decide) (by decide)]; rfl
  have own : "#sliceRaw".startsWith "#bytesPrefix" = false := by decide
  rw [bytesPure_call _ _ _ _ (by decide), own, ty,
    show dynBytesTy "#sliceRaw" = false by decide, show encodeBuiltin "#sliceRaw" = false by decide,
    show ("#sliceRaw" == "string.concat") = false by decide, show ("#sliceRaw" == "bytes.concat") = false by decide,
    show ("#sliceRaw" == "erc7201") = false by decide]
  simp only [Bool.false_and, Bool.false_eq_true, if_false, List.mapM_nil, pure_bind]
  split
  · simp only [List.zip_nil_right, List.mapM_nil, pure_bind, ite_self]
  · rfl

/-- **A send that assigns its result to `#sliceRaw()` breaks `Own.sendWrite` at `DispatchReserve.value`**: `RawStmt.exprs` leaves the
target out, and the assignment to it counts one. The repaired value pays (`selfPaid`). -/
theorem send_fails [DecidableRel (WellFoundedRelation.rel (α := α))] (opens : ∀ sc, Opens (d sc)) (T : RawTy) :
    ¬ Own C R (ahead (value (heads d)) p) := fun own => by
  let sc : ElabScope := { funs := [] }
  have prep : Prepared C sc [] (.send (some T) (.call "#sliceRaw" []) (.num 0) (.num 0) true)
      (.send (some T) (.call "#sliceRaw" []) (.num 0) (.num 0) true) := by
    refine ⟨.send (some T) (.call "#sliceRaw" []) (.num 0) (.num 0) true, .send (some T) (.call "#sliceRaw" []) (.num 0) (.num 0) true,
      .send (some T) (.call "#sliceRaw" []) (.num 0) (.num 0) true, ?_, ?_, ?_, ?_⟩ <;>
      simp only [bytesStmt, RawStmt.mapExprsM, fnPure_call_nil, fnPure_other C [], raw_bytes, bytesPure_other C [], narrowPure_call,
        narrowPure_other C _ []] <;> rfl
  have low := level (own.sendWrite _ _ _ _ sc [] _ _ _ prep true)
  have pos := (opens sc).positive
  simp [value, Scheme.weight, RawStmt.flatMapDeep_eq, RawStmt.blocks, RawStmt.exprs, roots, scheme, stmtCount,
    peak, most, exprPotentials, exprPotential, callWeights] at low
  omega

/-- **`require(true, #sliceRaw());` breaks `Own.requireErr` at `DispatchReserve.value`**, where `#sliceRaw` is no error of the
contract: it is lowered to `require(true, m)` with the call as its message `m`, whose hoist counts one. The repaired value drops
there (`error_ahead`). -/
theorem require_fails [DecidableRel (WellFoundedRelation.rel (α := α))] (opens : ∀ sc, Opens (d sc))
    (undeclared : lookupBy "#sliceRaw" C.errors = none) :
    ¬ Own C R (ahead (value (heads d)) p) := fun own => by
  let sc : ElabScope := { funs := [] }
  have lowered : StatementRequireErrorGeneralOrder.Lowered C sc ([], 0) (.bool true) "#sliceRaw" []
      (.requireReason (.bool true) (.call "#sliceRaw" [])) :=
    ⟨.bool true, [], [], {}, {}, rfl, by unfold ElabAgree.entryErrorArgs; rw [undeclared]; rfl, .inl ⟨undeclared, rfl⟩⟩
  have prep : StatementRequireErrorGeneralOrder.Prepared C sc [] (.requireReason (.bool true) (.call "#sliceRaw" []))
      (.requireReason (.bool true) (.call "#sliceRaw" [])) := by
    refine ⟨.requireReason (.bool true) (.call "#sliceRaw" []), .requireReason (.bool true) (.call "#sliceRaw" []), ?_, ?_, ?_⟩ <;>
      simp only [bytesStmt, RawStmt.mapExprsM, fnPure_call_nil, fnPure_other C [], raw_bytes, bytesPure_other C [], narrowPure_call,
        narrowPure_other C _ []] <;> rfl
  have low := level ((own.requireErr (.bool true) "#sliceRaw" [] sc ([], 0)).hoist lowered prep (.tail _ (.head _)) (.call _ _))
  have pos := (opens sc).positive
  simp [value, Scheme.weight, RawStmt.flatMapDeep_eq, RawStmt.blocks, RawStmt.exprs, roots, scheme, stmtCount,
    peak, most, exprPotentials, exprPotential, callWeights] at low
  omega
end Rises

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDepthStatement.Charges.between' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Charges.between
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDepthStatement.Charges.loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Charges.loop
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDepthStatement.branch_ahead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms branch_ahead
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDepthStatement.hoist_ahead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms hoist_ahead
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDepthStatement.nested_ahead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms nested_ahead
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDepthStatement.own_ahead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms own_ahead
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDepthStatement.error_ahead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms error_ahead
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDepthStatement.revert_ahead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms revert_ahead
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDepthStatement.slice_ahead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms slice_ahead
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDepthStatement.empty_ahead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms empty_ahead
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDepthStatement.decode_ahead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms decode_ahead
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDepthStatement.slice_prelude' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms slice_prelude
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDepthStatement.slice_resume' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms slice_resume
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDepthStatement.repaired_opens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms repaired_opens
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDepthStatement.repaired_outputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms repaired_outputs
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDepthStatement.repaired_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms repaired_covers
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDepthStatement.repaired_tuple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms repaired_tuple
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDepthStatement.opens_rises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms opens_rises
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDepthStatement.memory_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms memory_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDepthStatement.attempt_fails' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms attempt_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDepthStatement.send_fails' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms send_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryDepthStatement.require_fails' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms require_fails
end Solidity.ElabKnotLaws.RankClosed.EntryDepthStatement
