import Solidity.Correctness.Elab.KnotStable.HoistSliceConditional
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.BoundsV2
import Solidity.Correctness.Elab.StmtClosureCongruence

/-!
# The early ABI tuple-decode payload

The tuple selector runs after the function pass and before the bytes pass.
`selected` certifies that production arm from comparisons at the reached
payload requests, in the well-founded order used by `AnyHoistV2`.
The original statement is the parent of each request.

The bounds `ElabV3.abiDecode_tupleDecl_height` and
`ElabV3.abiDecode_tupleAssign_height` concern the prepared tuple. The
assignment bound permits equality because of the left-hand sides. The
certificate asks for the strict comparison in the caller's chosen order.
-/
namespace Solidity.ElabKnotLaws.RankClosed.StatementTupleAbi
open Semantics ElabV2 ElabAgree StmtDecreases
open StmtArmConditional (StmtSelectedDecreasesAt)

/-- The tuple decode selector at the output of the function pass. -/
inductive Selected : RawStmt → RawExpr → List RawExpr → Prop where
  | decl (vs) (d) (ts) : Selected (.tupleDecl vs (.call "abi.decode" [d, .tuple ts])) d ts
  | assign (ls) (d) (ts) : Selected (.tupleAssign ls (.call "abi.decode" [d, .tuple ts])) d ts

private def checkedSlots {β : Type} (arity : Nat) (slots : List (Option β))
    (emit : Nat → β → RawStmt) : ElabM (List RawStmt) := do
  unless slots.length == arity do
    throw s!"abi.decode gives {arity} values, not {slots.length}"
  pure (slots.zipIdx.filterMap fun (slot, i) => slot.map (emit i))

/-- Arity is checked after capture. Omitted components produce no statement. -/
def targets (C : Contract) (s : RawStmt) (d : RawExpr) (ts : List RawExpr) (x : String) :
    ElabM (List RawStmt) :=
  let one := (abiDecodeHeads C x ts (if d.isSliceView then d else .name x)).2
  match s with
  | .tupleDecl vs _ => checkedSlots ts.length vs fun i (T, y) => match T with
    | .named t =>
      if dynBytesTy t || (C.structName? t).isSome then .declMemory T y (some (one i))
      else .decl T y (some (one i))
    | _ => .declMemory T y (some (one i))
  | .tupleAssign ls _ => checkedSlots ts.length ls fun i l => .assign l (one i)
  | _ => pure []

/-- A slice view is used directly. Otherwise the data is held before the components. -/
def payload (d : RawExpr) (x : String) (rest : List RawStmt) : List RawStmt :=
  (if d.isSliceView then [] else [.declMemory (.named "bytes") x (some d)]) ++ rest

variable [FreshNames] {C : Contract}

private def arm (rc : ElabRec C) (s : RawStmt) (d : RawExpr) (ts : List RawExpr) :
    ElabM (SProg C) := do
  let v ← freshCapture "mv"
  let rest ← targets C s d ts (toString v)
  rc.elabStmtsP (payload d (toString v) rest)

private theorem decomposition (rc : ElabRec C) :
    ∃ next : RawStmt → ElabM (SProg C),
      (∀ s, elabStmtPWith C rc s = entryGuarded C rc s next) ∧
      ∀ s d ts, Selected s d ts → ∀ sc st memo,
        sc.funs.all (·.1 != "abi.decode") = true →
        next s sc st memo = arm rc s d ts sc st memo := by
  refine ⟨?next, fun s => ?production, ?branch⟩
  case production => rfl
  intro s d ts chosen sc st memo builtin
  cases chosen
  all_goals
    change ((if sc.funs.all (·.1 != "abi.decode") then _ else _) : ElabM (SProg C)) sc st memo = _
    rw [if_pos builtin]
    simp only [arm, targets, checkedSlots, payload, pure_bind, bind_pure]
    rename_i slots
    by_cases arity : (slots.length == ts.length) = true <;>
      simp only [arity, if_true, pure_bind] <;> rfl

private theorem ordinary_prefix (rc : ElabRec C) (s : RawStmt) (next : RawStmt → ElabM (SProg C))
    (tuple : (∃ vs e, s = .tupleDecl vs e) ∨ ∃ ls e, s = .tupleAssign ls e)
    (slice : slicedDecode? s = none) :
    entryGuarded C rc s next = (entryPrefix C s >>= next) := by
  rw [← entryPrefixK_eq]
  rcases tuple with ⟨vs, e, rfl⟩ | ⟨ls, e, rfl⟩
  all_goals
    unfold entryGuarded
    extract_lets route literalTarget prefixStep literalStep sliceStep
    have routeNone : route = none := slice
    change (pure PUnit.unit >>= sliceStep) = _
    simp only [sliceStep, routeNone, literalStep, prefixStep, pure_bind]

variable {α : Type} [WellFoundedRelation α] [DecidableRel (WellFoundedRelation.rel (α := α))]
  {p : Call → ElabScope → α}

/-- The guarded certificate for the ordinary tuple entry when its actual
post-function statement selects the undeclared ABI builtin. Arity refusal
leaves no payload requests. Each comparison is at a site of the emitted list,
with its state and memo following the successful prefix, capture and list
predecessors, even if the request itself fails. -/
theorem selected (s ready : RawStmt) (d : RawExpr) (ts : List RawExpr)
    (sc : ElabScope) (st mid : ECtx × Nat) (memo mm : CallMemo)
    (tuple : (∃ vs e, s = .tupleDecl vs e) ∨ ∃ ls e, s = .tupleAssign ls e)
    (slice : slicedDecode? s = none)
    (prepared : entryPrefix C s sc st memo = .ok ((ready, mid), mm))
    (chosen : Selected ready d ts)
    (builtin : sc.funs.all (·.1 != "abi.decode") = true)
    (low : ∀ v captured cm, freshCapture "mv" sc mid mm = .ok ((v, captured), cm) →
      ∀ rest final fm, targets C ready d ts (toString v) sc captured cm = .ok ((rest, final), fm) →
      ∀ t next nm, DecodeStmtReached C (knotWith (ElabV3.weightedRank C p) C) sc
        (payload d (toString v) rest) final fm t next nm →
        WellFoundedRelation.rel (p (.stmt t) sc) (p (.stmt s) sc)) :
    StmtSelectedDecreasesAt C p s sc st memo := by
  change Below C (knotWith (ElabV3.weightedRank C p) C) (Under C p s sc)
    (fun K => knotF C K (.stmt s)) sc st memo
  have base : ∀ x e, s ≠ .declMemory (.named "#sliceBase") x (some e) := by
    rcases tuple with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp
  refine Below.transfer (G := fun K => entryPrefix C s >>= fun _ => arm (callBodyRec C K) ready d ts)
    (fun K => ?_) ?_
  · obtain ⟨next, production, suffix⟩ := decomposition (callBodyRec C K)
    change elabStmtPClosedWith C (callBodyRec C K) s sc st memo = _
    rw [elabStmtPClosedWith_fallback C _ sc s base slice st memo, production,
      ordinary_prefix _ _ _ tuple slice]
    change (entryPrefix C s sc st memo >>= fun r => next r.1.1 sc r.1.2 r.2) =
      (entryPrefix C s sc st memo >>= fun r => arm (callBodyRec C K) ready d ts sc r.1.2 r.2)
    rw [prepared]
    exact suffix ready d ts chosen sc mid mm builtin
  · refine .known prepared ?_
    unfold arm
    refine .bind (.const _ _ _ _) fun v captured cm capture => ?_
    refine .bind (.const _ _ _ _) fun rest final fm emitted => ?_
    obtain ⟨sites, traced, below⟩ := HoistSlice.Covered.stmts (C := C)
      (k := knotWith (ElabV3.weightedRank C p) C) (sc := sc) (st := final) (memo := fm)
      (P := Under C p s sc) (payload d (toString v) rest) fun t next nm h =>
        Prod.Lex.right _ (low v captured cm capture rest final fm emitted t next nm h)
    exact ⟨sites, .ofV1 traced, below⟩

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementTupleAbi.selected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms selected

end Solidity.ElabKnotLaws.RankClosed.StatementTupleAbi
