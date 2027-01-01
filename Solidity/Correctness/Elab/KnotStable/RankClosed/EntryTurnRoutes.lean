import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryTupleLast
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementClosed
import Solidity.Correctness.Elab.KnotStable.RankClosed.SliceRawOpenTransfer
import Solidity.Correctness.Elab.KnotStable.RankClosed.DecodeCodings
import Solidity.Correctness.Elab.KnotStable.RankClosed.DecodeLexLift
import Solidity.Correctness.Elab.KnotStable.RankClosed.NestedCallValueOutside
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementLoopLowerReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.ScopedEntryRoute
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedStatementErrors
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementPushPopReserve
import Solidity.Correctness.Elab.CallBodyCut
import Solidity.Syntax.Elab.Surface.PlainRun

/-!
# The tuple turn on the call-return, loop and other statement routes

`EntryTupleLast` puts a **turn** between `d` and `t` in `rank d t`. This file settles where it rises on requests which that file leaves out.

* **Quiet requests.** One without a tuple statement has turn zero at every scope (`Quiet`), so a drop of the rank without the turn is one of
  `rank d t` (`carry`), and between two of them the ranks drop together (`quiet_rank`). The call tail with its chain (`tail_quiet`), the
  built-in families (`builtin_quiet`, `early_quiet`, `encode_quiet`, `decode_quiet`), captures and external calls of a call return
  (`clauses_quiet`, `callValue_quiet`) are quiet; slices are exactly under `RawQuiet` (`slice_iff`), **which is not proved**.
* **Entered bodies.** Into a body with a tuple statement the turn rises, and the scope part of `weightedRank` drops (`body_rises`).
* **Loops as statements** (`prepared_deep`, `lowers_deep`): the turn does not rise at `lowerLoops none`, the route of `Lowers`. A callee body is
  lowered with `lowerLoops (some …)`, which can turn a `return` into a tuple assignment; only `body_rises` speaks of its statements.
* **`unchecked`** (`unchecked_stays`): the turn does not rise if every settled name stays settled, as in `nested_lifts`, which keeps the functions.
* **Other scopes.** It does not rise if no settled name is lost (`deep_stays`); if one is, it can (`lost_rises`, at two given
  scopes; no request of production is shown to do so). So of the requests treated, only entered bodies are shown to raise it.
* **Statements.** `nested_lifts`, `branch_lifts`, `hoist_lifts`, `try_lifts` carry the comparisons without the turn over. `own_lifts` does so for
  `StatementClosed.Own`, with premises for computed calls, a pushed value, `revert E(…)` (`revert_quiet`) and `#sliceDecode` tuples. The
  requests that `StatementPushPopReserve.Asks` lists, for `push` and `pop`, are quiet (`asks_quiet`).

That the rank without the turn drops is a premise throughout, and `WithinV2` at `rank d t` is not derived. Tuple statements as parents are
not treated, and **`Solidity.Goals.elabKernelTotal` is not proved here**.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntryTurnRoutes
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.StmtDecreases ElabAgree.HoistBuiltinDecreases ElabAgree.HoistBuiltinDecreases.Encodings
  ElabAgree.HoistBuiltinDecreases.Decode ElabAgree.HoistBuiltinDecreases.CallEntry CallArm RankCompose
open ElabAgree.CallDispatchConditional (candidateCall)
open HoistCallTailDecreases (Requests CallTailBoundsV2)
open StatementLexLift (Stays) open TailLexLift renaming pair → bare
open TailLexLift (TailRequest boundsV2_iff_requests) open EntryTupleLast
variable {C : Contract} {R : RawExpr → RawExpr → Prop} {sc sc' : ElabScope} {e r r' : RawExpr} {f g : String} {args as : List RawExpr}
  {i j : Call} {n m : Nat} {s s' u : RawStmt} {ss body : List RawStmt} {h k : RawExpr → Nat}
  {α β : Type} [WellFoundedRelation α] [WellFoundedRelation β] {d : Call → ElabScope → α} {t : Call → ElabScope → β}
local infix:50 " ≺ " => WellFoundedRelation.rel
/-- Read private names of a sibling module, instead of copying them: `x` as `x'`. -/
local elab "borrow " m:ident ids:ident* : command =>
  Lean.Elab.Command.modifyScope fun s => { s with openDecls := ids.toList.map (fun id =>
    Lean.OpenDecl.explicit (id.getId.appendAfter "'") (Lean.mkPrivateNameCore (`Solidity.Correctness.Elab.KnotStable.RankClosed ++ m.getId)
      (`Solidity.ElabKnotLaws.RankClosed ++ m.getId ++ id.getId))) ++ s.openDecls }
borrow EntryTupleLast lex constructors
borrow LoopPreparationPeak mapMFuel_keep
/-! ## Quiet requests -/
/-- The turn of `i` is zero at every scope: no tuple statement occurs in it. -/
def Quiet (i : Call) : Prop := ∀ sc, turn i sc = (0, 0)
theorem quiet_hoist : Quiet (.hoist e) := fun _ => rfl
theorem quiet_ret {res w a b c d} : Quiet (.callRet f args res w a b c d) := fun _ => rfl
/-- A measure that rises at no right side rises at no statement. -/
theorem deep_mono (low : ∀ r, h r ≤ k r) (s : RawStmt) : deep h s ≤ deep k s := by
  refine deep_le.mpr ⟨?_, fun b hb u hu => Nat.le_trans (deep_mono low u) ((deep_le.mp (Nat.le_refl _)).2 b hb u hu)⟩
  cases hs : source? s with
  | none => exact Nat.zero_le _
  | some r => exact Nat.le_trans (low r) (deep_own k hs)
termination_by sizeOf s decreasing_by exact SurfacePlainRun.sizeOf_blocks hb hu
/-- One scope decides: a tuple statement has a first component of at least one. -/
theorem quiet_at : Quiet (.stmt s) ↔ deep (forks · + 1) s = 0 := by
  refine ⟨fun q => (Prod.mk.inj (q { funs := [] })).1, fun z sc => Prod.ext z (Nat.le_zero.mp (Nat.le_trans (deep_mono (fun r => ?_) s) (Nat.le_of_eq z)))⟩
  unfold kind; (repeat' split) <;> omega
theorem quiet_iff : Quiet (.stmt s) ↔ source? s = none ∧ ∀ b ∈ s.blocks, ∀ u ∈ b, Quiet (.stmt u) := by
  simp only [quiet_at, ← Nat.le_zero]; rw [deep_le]; refine and_congr_left fun _ => ?_; cases source? s <;> simp
/-- Below any parent, at any two scopes, the turn of a quiet request does not rise. -/
theorem Quiet.stays (q : Quiet i) : Stays turn i sc' (turn j sc) := by
  rw [Stays, q]; generalize turn j sc = v; obtain ⟨a, b⟩ := v
  by_cases z : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := z; exact .inr rfl
  · exact .inl (lex' (by omega))
/-- **Where the turn does not rise it costs nothing**: a drop of the rank without the turn is one of the rank. -/
theorem carry (stay : Stays turn i sc' (turn j sc)) (low : bare d t i sc' ≺ bare d t j sc) : rank d t i sc' ≺ rank d t j sc := by
  rcases Prod.lex_def.mp low with low | ⟨tie, low⟩ <;> first | exact .left _ _ low | exact (transfer_iff tie low).mpr stay
/-- **Between quiet requests the turn decides nothing**: the ranks with and without it drop together. -/
theorem quiet_rank (qi : Quiet i) (qj : Quiet j) : rank d t i sc' ≺ rank d t j sc ↔ bare d t i sc' ≺ bare d t j sc := by
  refine ⟨fun low => ?_, carry qi.stays⟩
  rcases Prod.lex_def.mp low with low | ⟨tie, low⟩
  · exact .left _ _ low
  · rcases Prod.lex_def.mp low with low | ⟨-, low⟩
    · replace low : turn i sc' ≺ turn j sc := low
      rw [qi, qj] at low; exact (Stratified.irrefl _ low).elim
    · exact Prod.lex_def.mpr (.inr ⟨tie, low⟩)

/-- Read off the constructor at hand that no tuple statement occurs. -/
local macro "hush" : tactic => `(tactic| repeat' first
  | assumption | exact trivial | refine And.intro ?_ ?_ | refine (quiet_iff).mpr ⟨rfl, ?_⟩
  | simp only [RawStmt.blocks, List.forall_mem_cons, List.forall_mem_append, List.not_mem_nil, false_implies, implies_true, and_true])
theorem requests_quiet (q : Requests C R e i) : Quiet i := fun _ => requests_tie (sc := { funs := [] }) q
theorem chain_quiet {tag dst fail cands} (stop : Quiet (.stmt fail)) : Quiet (.stmt (CallArm.memoryChain tag dst as fail cands)) := by
  induction cands with
  | nil => exact stop
  | cons c cs ih => simp only [CallArm.memoryChain, List.foldr_cons] at ih ⊢; hush
theorem stop_quiet {fail : RawStmt} (stop : fail = .revert ∨ fail = panicRevert) : Quiet (.stmt fail) := by
  rcases stop with rfl | rfl <;> (try unfold panicRevert) <;> hush
theorem fail_quiet {c : Prop} [Decidable c] : Quiet (.stmt (if c then panicRevert else .revert)) := stop_quiet (by split <;> simp)
theorem candidate_quiet [FreshNames] {res} : Quiet (.stmt (candidateCall res args g)) := by unfold candidateCall; split <;> hush
theorem external_quiet (x : GeneratedExtCall r g as s) : Quiet (.stmt s) := by cases x <;> hush
theorem selector_quiet {a b : String} (x : SelectorChain a b as n s) : Quiet (.stmt s) := by
  induction x with
  | other x => exact external_quiet x
  | test _ _ _ x ih => have := external_quiet x; hush
/-- **The call tail** requests no tuple statement: arguments, captures, struct literals, the dispatch chain, the result call. -/
theorem tail_quiet (q : TailRequest C R sc f args i) : Quiet i := by
  cases q with
  | conversion _ _ q | argument _ _ _ q | base _ q => exact requests_quiet q
  | structCapture => unfold StructLiterals.capture; split <;> hush
  | structWrite _ _ hs =>
    simp only [StructLiterals.writes, List.mem_cons, List.mem_map] at hs; rcases hs with rfl | ⟨_, _, rfl⟩ <;> hush
  | dispatchCapture _ _ hs =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; rcases hs with rfl | rfl | rfl | rfl <;> hush
  | dispatchTree => exact chain_quiet fail_quiet
  | _ => first | exact quiet_ret | exact quiet_hoist | hush
/-- **The bounds of the call tail** hold with the turn exactly where they hold without it. -/
theorem tail_bounds : CallTailBoundsV2 C R (rank d t) ↔ CallTailBoundsV2 C R (bare d t) := by
  simp only [boundsV2_iff_requests]
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun q => quiet_rank (tail_quiet q) quiet_hoist
/-! ## The built-in calls -/
/-- The encoders and the decoders write words, copies and loops of these. -/
theorem encoded_quiet {V} (x : Encoded V s) : Quiet (.stmt s) := by induction x <;> hush
theorem decoded_quiet {V} (x : Decoded V s) : Quiet (.stmt s) := by induction x <;> hush
theorem builtin_quiet (x : HoistBuiltinDecreases.Generated R e s) : Quiet (.stmt s) := by
  cases x with
  | power _ _ b hs | conditional _ b hs =>
    cases b <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hs <;> (try rcases hs with rfl | rfl) <;> (try subst hs) <;> hush
  | array hs | bytes _ hs =>
    first | unfold inlineArrayBody at hs | unfold bytesLiteralBody at hs
    simp only [List.mem_cons, List.mem_map, Prod.exists] at hs; rcases hs with rfl | ⟨_, _, _, rfl⟩ <;> hush
  | _ => hush
theorem early_quiet (x : EarlyGenerated R e s) : Quiet (.stmt s) := by
  cases x with
  | prefixBytes => hush
  | prefixStep _ _ _ hs =>
    simp only [HoistBytesPrefix.stmts, List.mem_cons, List.mem_map] at hs; rcases hs with rfl | ⟨_, _, rfl⟩ <;> (try unfold HoistBytesPrefix.step) <;> hush
theorem encode_quiet (x : EncodeGenerated R e s) : Quiet (.stmt s) := by cases x; exact encoded_quiet ‹_›
theorem decode_quiet [FreshNames] (x : DecodeGenerated C R e s) : Quiet (.stmt s) := by
  obtain ⟨_, rfl⟩ : ∃ args, e = .call abiDecodeName args := by cases x <;> exact ⟨_, rfl⟩
  obtain ⟨_, _, _, _, _, ⟨_, _, _, rfl⟩ | x⟩ := DecodeCodings.generated_named x <;> first | exact decoded_quiet x | hush
/-- **What slices leave open**: the prelude of a raw slice has no tuple statement. It comes from `sliceOpen`, which is `partial`. -/
def RawQuiet : Prop := ∀ x b i j v pre, inlineSliceOpen x (.call "#sliceRaw" [b, i, j]) = .ok (v, pre) → ∀ s ∈ pre, Quiet (.stmt s)
/-- It follows from the agreement with the total opener (a premise of the slice routes, not proved). -/
theorem raw_quiet (agrees : SliceRawOpenTransfer.RawOpenAgrees) : RawQuiet := fun x b i j v pre run s hs => by
  cases SliceOpenBoundsV2.open_writes (SliceOpenBoundsV2.flat_count fun _ => 0)
    ⟨rfl, Nat.le_refl _, rfl, Nat.le_refl _, Nat.le_refl _⟩ (.inl ⟨rfl, rfl⟩) (agrees _ _ _ _ _ _ run) s hs <;> hush
/-- **Slices** request no tuple statement exactly under `RawQuiet`: held indices and copy loops never do, nor do views by descriptor. -/
theorem slice_iff : (∀ e s, SliceGenerated R e s → Quiet (.stmt s)) ↔ RawQuiet := by
  refine ⟨fun all x b i j v pre run s hs => all _ _ (.prelude (f := "#sliceLength") [] rfl run hs), fun raw e s q => ?_⟩
  cases q with
  | held => hush
  | prelude _ _ run hs =>
    rcases ElabCallHeight.inlineSliceOpen_cases _ _ _ _ run with ⟨_, rfl⟩ | ⟨b, i, j, rfl⟩ <;> first | (cases hs; done) | exact raw _ _ _ _ _ _ run _ hs
  | copy _ _ _ _ _ hc hs =>
    have loop : ∀ u ∈ ‹List RawStmt›, Quiet (.stmt u) := by cases hc <;> hush
    simp only [sliceCopyBody, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> hush
theorem capture_quiet {E} (x : Capture E s) : Quiet (.stmt s) := by obtain ⟨_, _, _, _, rfl | rfl | rfl⟩ := x <;> hush
/-- **Bounds of a built-in family** `Q`, `G` hold with the turn exactly where they hold without it, if `G` is quiet. -/
theorem scoped_bounds {Q G} (quiet : ∀ sc e s, G sc e s → Quiet (.stmt s)) :
    ScopedEntryRoute.ScopedBounds Q G (rank d t) ↔ ScopedEntryRoute.ScopedBounds Q G (bare d t) :=
  ⟨fun b => ⟨fun _ _ _ q => (quiet_rank quiet_hoist quiet_hoist).mp (b.1 _ _ _ q), fun _ _ _ q => (quiet_rank (quiet _ _ _ q) quiet_hoist).mp (b.2 _ _ _ q)⟩,
    fun b => ⟨fun _ _ _ q => carry quiet_hoist.stays (b.1 _ _ _ q), fun _ _ _ q => carry (quiet _ _ _ q).stays (b.2 _ _ _ q)⟩⟩
/-- One request in each clause: a call return, a generated tree or statement, or a capture. -/
local macro "clauses" : tactic => `(tactic| (constructor <;> intros <;> first
  | exact quiet_ret | exact chain_quiet fail_quiet | exact chain_quiet (stop_quiet ‹_›)
  | exact candidate_quiet | exact external_quiet ‹_› | exact selector_quiet ‹_› | exact capture_quiet ‹_› | (hush; done)))
/-! ## The call returns -/
section Calls
variable [FreshNames] {res : Option (Var × PrimTy)} {w : Nat} {rn a b c : Bool} {x : RawExpr}
theorem clauses_quiet : CallLexLift.CallClauses C sc f args res w rn Quiet := by clauses
theorem callValue_quiet : NestedCallLift.CallValueClauses C sc x args res w rn Quiet ∧
    NestedCallValueOutside.ReachedClauses C sc x args res w rn Quiet := ⟨by clauses, by clauses⟩
/-- **The bounds of a call-return parent** hold with the turn exactly where they hold without it. -/
theorem call_bounds : let p := Call.callRet f args res w a b rn c
    CallBoundsV2 C (rank d t) sc f args res w rn (rank d t p sc) ↔ CallBoundsV2 C (bare d t) sc f args res w rn (bare d t p sc) := by
  simp only [CallLexLift.bounds_iff_clauses]
  exact ⟨(clauses_quiet).map₂ fun _ q => (quiet_rank q quiet_ret).mp, clauses_quiet.map₂ fun _ q => (quiet_rank q quiet_ret).mpr⟩
end Calls
/-- **Entering a body with a tuple statement the turn rises and the scope pays.** The premises on `sc'` are those of
`weightedRank_body`; `elabCallRetCore_agree` asks for agreement at entered bodies only at such scopes. `s` is any statement there. -/
theorem body_rises {res : Option (Var × PrimTy)} {w : Nat} {rn a b c : Bool} (tuple : ¬ Quiet (.stmt s)) (top : sc'.top = false)
    (enter : (sc'.recs = sc.recs ∧ (b = true ∨ ∃ i, sc.funs.findIdx? (·.1 == f) = some i ∧ sc'.funs = sc.funs.take i)) ∨
      (isRecursiveC C f = true ∧ sc.recs.find? (·.name == f) = none ∧ ∃ rf : RecFrame, rf.name = f ∧ sc'.recs = rf :: sc.recs)) :
    turn (.callRet f args res w a b rn c) sc ≺ turn (.stmt s) sc' ∧
    weightedRank C (rank d t) (.stmt s) sc' ≺ weightedRank C (rank d t) (.callRet f args res w a b rn c) sc := by
  refine ⟨?_, weightedRank_body C _ _ _ _ _ _ _ _ _ _ _ _ top enter⟩
  exact (quiet_ret.stays (sc := sc')).resolve_right fun z => tuple ((quiet_at).mpr (Prod.mk.inj z).1.symm)
/-! ## Loops -/
section Loops
borrow LoopCodings Obs obs_pure obs_bind obs_any obs_throw obs_outside
/-- The largest `h` of the right side of a tuple statement in the statements is at most `n`. -/
private def Keeps (h : RawExpr → Nat) (n : Nat) (ss : List RawStmt) : Prop := ∀ s ∈ ss, deep h s ≤ n
private abbrev Small (h : RawExpr → Nat) (n : Nat) (x : LowerM (RawStmt × List Abrupt)) : Prop := Obs' x fun out => deep h out.1 ≤ n
private theorem keep_iff : deep h s ≤ n ↔ ((source? s).map h).getD 0 ≤ n ∧ ∀ b ∈ s.blocks, Keeps h n b := deep_le
private theorem keeps_nil : Keeps h n [] := fun _ m => nomatch m
private theorem keeps_append : Keeps h n (ss ++ body) ↔ Keeps h n ss ∧ Keeps h n body := List.forall_mem_append
private theorem keeps_cons : Keeps h n (s :: ss) ↔ deep h s ≤ n ∧ Keeps h n ss := List.forall_mem_cons
/-- Reduce the depths of statements that are no tuple statements to those of their blocks. -/
local macro "fits" : tactic => `(tactic| simp only [keeps_append, keeps_cons, keeps_nil, keep_iff, RawStmt.declBool, RawStmt.setBool, source?,
  Option.map_none, Option.getD_none, Nat.zero_le, RawStmt.blocks, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and, *])
set_option hygiene false in
/-- Follow a continuation to calls of the one that `h` treats. -/
local macro "follow " h:ident : tactic => `(tactic| repeat' first
  | (with_reducible apply $h <;> fits) | (with_reducible apply obs_pure'; fits) | (with_reducible apply obs_any'; intro x) | split | extract_lets)
/-- A condition with an increment, moved into the body as `if (!c) break;`. -/
private theorem rewrite_keeps (guard : LowerKernel.loopGuard s = true) (hs : deep h s ≤ n) : deep h (LowerKernel.loopRewrite s) ≤ n := by
  cases s <;> simp only [LowerKernel.loopGuard, LowerKernel.loopParts, Bool.false_and, Bool.false_eq_true] at guard; have body := (keep_iff.mp hs).2 _ List.mem_cons_self
  exact keep_iff.mpr ⟨Nat.zero_le _, fun b hb => List.mem_singleton.mp hb ▸ by fits⟩
private theorem parts_keep (hs : deep h s ≤ n) : Keeps h n (LowerKernel.loopParts s).2.2.1 ∧
    Keeps h n (LowerKernel.loopParts s).2.2.2.1 ∧ Keeps h n (LowerKernel.loopBody s) := by
  have blocks := (keep_iff.mp hs).2
  cases s <;> simp_all only [LowerKernel.loopParts, LowerKernel.loopBody, RawStmt.blocks, keeps_nil, List.forall_mem_cons, and_true]
variable [FreshNames] {Γ : ECtx}
/-- `loopFinish` puts flags, the initialisation, the update and an `if` around it at a lowered body. -/
private theorem finish_keeps {spec : RawLoopSpec} {c : RawExpr} {init upd : List RawStmt} (isDo : Bool)
    {bodyCall : LowerM (List RawStmt × List Abrupt)} (hi : Keeps h n init) (hu : Keeps h n upd) (hb : Obs' bodyCall fun out => Keeps h n out.1) :
    Small h n (LowerKernel.loopFinish spec c init upd isDo bodyCall) := by
  unfold LowerKernel.loopFinish; with_reducible refine obs_any' fun outer => obs_any' fun unused => obs_bind' hb fun out hbody => ?_
  split; simp only at hbody
  extract_lets exits before iter cond heads returns ab' j2 j1 j0
  have h2 : ∀ before cond heads iter y, Keeps h n before → Keeps h n iter → Small h n (j2 before cond heads iter y) := by
    intro before cond heads iter y hb hi; simp -zeta only [j2]; extract_lets j3
    have h3 : ∀ before cond heads y, Keeps h n before → Small h n (j3 before cond heads y) := by
      intro before cond heads y hb; simp -zeta only [j3]; with_reducible refine obs_any' fun fl => ?_
      extract_lets retX j5 j4
      have h5 : ∀ before heads y, Keeps h n before → Small h n (j5 before heads y) := by
        intro before heads y hb; simp -zeta only [j5]; extract_lets spec' w j7 j6
        have hw : deep h w ≤ n := keep_iff.mpr ⟨Nat.zero_le _, List.forall_mem_singleton.mpr hi⟩; clear_value w
        have h7 : ∀ before y, Keeps h n before → Small h n (j7 before y) := by
          intro before y hb; simp -zeta only [j7]; with_reducible refine obs_any' fun unused => ?_
          extract_lets j9 j8
          have h9 : ∀ y, Small h n (j9 y) := fun y => obs_pure' (by fits)
          have h8 : ∀ y, Small h n (j8 y) := by intros; simp -zeta only [j8]; clear_value j9; follow h9
          clear_value j8; follow h8
        have h6 : ∀ before y, Keeps h n before → Small h n (j6 before y) := by intros; simp -zeta only [j6]; clear_value j7; follow h7
        clear_value j6; follow h6
      have h4 : ∀ before heads y, Keeps h n before → Small h n (j4 before heads y) := by intros; simp -zeta only [j4]; clear_value j5; follow h5
      clear_value j4; follow h4
    clear_value j3; follow h3
  have h1 : ∀ before cond heads iter y, Keeps h n before → Keeps h n iter → Small h n (j1 before cond heads iter y) := by
    intros; simp -zeta only [j1]; clear_value j2; follow h2
  have h0 : ∀ before cond heads iter y, Keeps h n before → Keeps h n iter → Small h n (j0 before cond heads iter y) := by
    intros; simp -zeta only [j0]; clear_value j1; follow h1
  clear_value j0; simp only [before, iter]; follow h0
/-- The induction over the lowering kernel, the walk of `LoopCodings.kernel_le`: lists, statements, loops. -/
private theorem kernel_keeps (m : Nat) :
    (∀ ss, LowerKernel.listMeasure ss = m → Keeps h n ss → Obs' (lowerList none ss) fun out => Keeps h n out.1) ∧
    (∀ s, LowerKernel.stmtMeasure s = m → deep h s ≤ n → Small h n (lowerStmt none s)) ∧
    (∀ s, LowerKernel.loopMeasure s = m → deep h s ≤ n → Small h n (lowerLoop none s)) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    refine ⟨?_, ?_, ?_⟩ <;> intro s hm hn <;> subst m
    · rw [LowerKernel.fixed.1]
      cases s with
      | nil => exact obs_pure' keeps_nil
      | cons s ss =>
        obtain ⟨h₁, h₂⟩ := (keeps_cons).mp hn
        simp only [LowerKernel.listStep]; refine obs_bind' ((ih _ (LowerKernel.list_head_lt s ss)).2.1 s rfl h₁) fun out h => ?_
        repeat' first
          | (with_reducible apply obs_pure'; fits) | (with_reducible refine obs_bind' ((ih _ (LowerKernel.list_tail_lt s ss)).1 ss rfl h₂) fun out' h' => ?_)
          | (with_reducible apply obs_any'; intro x) | split
    · have hloop := (ih _ (LowerKernel.loop_phase_lt s)).2.2 s rfl hn
      have recL (b : List RawStmt) (h' : LowerKernel.listMeasure b < LowerKernel.stmtMeasure s) (hb : Keeps h n b) :
          Obs' (lowerList none b) fun out => Keeps h n out.1 := (ih _ h').1 b rfl hb
      rw [LowerKernel.fixed.2.1]
      cases s <;> (
        have whole := hn
        try simp only [keep_iff, RawStmt.blocks, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hn
        simp only [LowerKernel.stmtStep, LowerKernel.stmtOutside, LowerKernel.stmtInside, bind_assoc, pure_bind, bind_pure]
        repeat' first
          | contradiction | with_reducible exact obs_pure' whole | exact hloop
          | with_reducible exact obs_throw' | with_reducible exact obs_any' fun _ => obs_throw'
          | (with_reducible apply obs_pure'; fits; done)
          | (with_reducible refine obs_bind' (recL _ (by
              simp only [LowerKernel.listMeasure, LowerKernel.stmtMeasure, LowerKernel.stmtWeight]; omega) (by simp only [hn])) fun out h => ?_)
          | with_reducible apply obs_outside' | (with_reducible apply obs_any'; intro x) | split)
    · rw [LowerKernel.fixed.2.2, ← LowerKernel.factoredStep_eq]; unfold LowerKernel.factoredStep
      by_cases hg : LowerKernel.loopGuard s = true
      · simp only [hg, if_true, bind_pure]
        exact (ih _ (LowerKernel.loop_rewrite_lt s hg)).2.2 _ rfl (rewrite_keeps hg hn)
      · simp only [hg, Bool.false_eq_true, if_false, pure_bind]; obtain ⟨hi, hu, hb⟩ := parts_keep hn
        exact finish_keeps _ hi hu ((ih _ (LowerKernel.loop_body_lt s)).1 _ rfl hb)
/-- **Lowering a loop as a statement** (`lowerLoops none`, not a callee body) assigns no new right side to a tuple: no measure `h` of right sides rises, at any depth. -/
theorem lowers_deep (low : Lowers sc s ss) : ∀ u ∈ ss, deep h u ≤ deep h s := by
  obtain ⟨st, m, st', m', run⟩ := low; unfold lowerLoops at run
  obtain ⟨⟨⟨out', st₁⟩, m₁⟩, run, eq⟩ := StmtDecreases.bind_ok run
  obtain ⟨⟨⟨⟨r, fl⟩, st₂⟩, m₂⟩, run, eq'⟩ := StmtDecreases.bind_ok run; cases eq'; cases eq
  exact (kernel_keeps _).1 [s] rfl (keeps_cons.mpr ⟨Nat.le_refl _, keeps_nil⟩) _ _ _ _ _ run
/-- **The passes before the lowering keep every measure**: they rewrite the loop's own expressions, not its blocks. -/
theorem prepared_deep (source : sourceLoop s = true) (prep : LoopPrepared C sc Γ s s') : deep h s' = deep h s := by
  have kept := StatementLoopLowerReserve.prepared_loop source prep
  obtain ⟨_, _, named, fns, bytes⟩ := prep
  have blocks := (RawStmt.bytesStmt_blocks C Γ _ _ bytes).trans
    ((RawStmt.mapExprsM_blocks _ _ _ fns).trans (RawStmt.mapExprsM_blocks _ _ _ named))
  have own : ∀ {s}, sourceLoop s = true → source? s = none := by intro s h; cases s <;> first | rfl | cases h
  refine Nat.le_antisymm ?_ ?_ <;> refine deep_le.mpr ⟨by simp [own, source, kept], ?_⟩ <;>
    first | (rw [blocks]; exact (deep_le.mp (Nat.le_refl _)).2) | (rw [← blocks]; exact (deep_le.mp (Nat.le_refl _)).2)
end Loops
/-! ## Other scopes and the unchecked rewrite -/
/-- Every name that `sc` settles is settled in `sc'`: the functions called there are not lost. -/
abbrev Settles (sc sc' : ElabScope) : Prop := ∀ g, settledName sc g = true → settledName sc' g = true
theorem kind_mono (names : Settles sc sc') (r : RawExpr) : kind sc' r ≤ kind sc r := by
  unfold kind; (repeat' split) <;> first | omega | (rename_i a b; exact absurd (names _ ‹_›) ‹_›)
/-- **That is needed**: `(a, b) = g(…);` rises from a scope that settles `g` to one that does not. -/
theorem lost_rises {ts} (was : settledName sc g = true) (lost : settledName sc' g = false) :
    turn (.stmt (.tupleAssign ts (.call g as))) sc ≺ turn (.stmt (.tupleAssign ts (.call g as))) sc' := by
  simp only [turn, deep_flat (s := .tupleAssign _ _) rfl, source?, Option.map_some, Option.getD_some, kind, was, lost]
  exact lex' (.inr ⟨Nat.le_refl _, by decide⟩)
/-- **The turn does not rise** where no measure does and no settled name is lost. -/
theorem deep_stays (low : ∀ h, deep h u ≤ deep h s) (names : Settles sc sc') : Stays turn (.stmt u) sc' (turn (.stmt s) sc) := by
  have a := low (forks · + 1); have b := Nat.le_trans (deep_mono (kind_mono names) u) (low (kind sc))
  simp only [Stays, turn, Prod.mk.injEq]; exact Classical.byCases .inr fun ne => .inl (lex' (by omega))
private theorem fold_keep {a b : RawExpr} (run : a.foldConst = .ok b) : b = a ∨ ∃ n, b = .num n ∨ b = .unop .neg (.num n) :=
  (ElabHoist.foldConst_same_or_lit a b run).imp_right fun lit => by
    unfold RawExpr.isLit at lit; split at lit <;> first | exact ⟨_, .inl rfl⟩ | exact ⟨_, .inr rfl⟩ | cases lit
/-- **The unchecked rewrite nests no conditional deeper.** -/
theorem uncheck_forks (run : r.uncheck = .ok r') : forks r' ≤ forks r := by
  refine mapMFuel_keep' constructors' ?_ _ _ _ run
  intro a b hb; obtain ⟨m, hm, hc⟩ := bind_ok hb; clear hb
  rcases fold_keep hm with rfl | ⟨n, rfl | rfl⟩
  · split at hc <;> cases hc <;> simp only [forks, Nat.le_refl]
  all_goals cases hc; exact Nat.zero_le _
/-- **It keeps the head of a call**, so it starts no dispatch. -/
theorem uncheck_kind (run : r.uncheck = .ok r') : kind sc r' ≤ kind sc r := by
  cases r with
  | call g as =>
    obtain ⟨n, fuel⟩ : ∃ n, RawExpr.mapMSlack + (RawExpr.call g as).fuel = n + 1 :=
      ⟨_, (Nat.sub_add_cancel (by simp only [RawExpr.mapMSlack]; omega)).symm⟩
    unfold RawExpr.uncheck RawExpr.mapM at run; rw [fuel, RawExpr.mapMFuel_succ] at run
    obtain ⟨_, first, run⟩ := bind_ok run; cases first; obtain ⟨_, _, run⟩ := bind_ok run; cases run; exact Nat.le_refl _
  | _ => unfold kind; (repeat' split) <;> omega
/-- What is no worse at a rewritten right side is no worse at a rewritten block, at any depth. -/
theorem uncheck_deep (low : ∀ r r', r.uncheck = .ok r' → h r' ≤ k r) (n : Nat) (ss body : List RawStmt)
    (run : uncheckStmts ss = .ok body) (hs : ∀ s ∈ ss, deep k s ≤ n) : ∀ s ∈ body, deep h s ≤ n := by
  cases ss with
  | nil => rw [uncheckStmts.eq_def] at run; cases run; nofun
  | cons s ss =>
    obtain ⟨own, tail⟩ := List.forall_mem_cons.mp hs
    have ih (b out : List RawStmt) (_ : CalleeKernel.listWeight b < CalleeKernel.listWeight (s :: ss)) (run : uncheckStmts b = .ok out)
        (hb : ∀ s ∈ b, deep k s ≤ n) := uncheck_deep low n b out run hb
    have small := CalleeKernel.stmtWeight_pos s; obtain ⟨root, inner⟩ := deep_le.mp own
    simp only [CalleeKernel.listWeight] at ih; rw [uncheckStmts.eq_def] at run; clear hs own
    cases s; case' checked o b => cases o
    all_goals
      simp only [source?, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none, RawStmt.blocks, List.forall_mem_cons,
        List.not_mem_nil, false_implies, implies_true, and_true, RawStmt.mapExprsM, CalleeKernel.stmtWeight, pure_bind, bind_assoc] at run root inner ih small
      repeat obtain ⟨_, _, run⟩ := bind_ok run
      first
        | (cases ‹throw _ = _›; done)
        | cases run
          refine List.forall_mem_cons.mpr ⟨deep_le.mpr ⟨?_, ?_⟩, ih _ _ (by omega) ‹uncheckStmts ss = _› tail⟩
          · first | exact Nat.zero_le _ | exact Nat.le_trans (low _ _ ‹_›) root
          · simp only [RawStmt.blocks, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; repeat' refine And.intro ?_ ?_
            all_goals (refine ih _ _ ?_ ‹_› ?_ <;>
              first | omega | exact inner | exact inner.1 | exact inner.2 | exact inner.2.1 | exact inner.2.2 | exact inner.2.2.1 | exact inner.2.2.2)
termination_by CalleeKernel.listWeight ss
/-- **From `unchecked { ss }` to a rewritten statement** the turn does not rise, if no settled name is lost. -/
theorem unchecked_stays (run : uncheckStmts ss = .ok body) (hs : s ∈ body) (names : Settles sc sc') :
    Stays turn (.stmt s) sc' (turn (.stmt (.unchecked ss)) sc) := by
  have whole (k) : ∀ u ∈ ss, deep k u ≤ deep k (.unchecked ss) := (deep_le.mp (Nat.le_refl _)).2 ss (.head _)
  have a := uncheck_deep (h := (forks · + 1)) (k := (forks · + 1)) (fun _ _ q => Nat.succ_le_succ (uncheck_forks q)) _ _ _ run (whole _) s hs
  have b := uncheck_deep (h := kind sc') (k := kind sc) (fun _ _ q => Nat.le_trans (kind_mono names _) (uncheck_kind q)) _ _ _ run (whole _) s hs
  simp only [Stays, turn, Prod.mk.injEq]; exact Classical.byCases .inr fun ne => .inl (lex' (by omega))
private theorem quiet_low (q : Quiet i) (low : bare d t i sc' ≺ bare d t j sc) : rank d t i sc' ≺ rank d t j sc := carry q.stays low
/-- Into a block, below the top or in another mode. -/
theorem nested_low {b} (hb : b ∈ s.blocks) (hu : u ∈ b) (same : sc'.funs = sc.funs)
    (low : bare d t (.stmt u) sc' ≺ bare d t (.stmt s) sc) : rank d t (.stmt u) sc' ≺ rank d t (.stmt s) sc := carry (nested_stays hb hu same) low
theorem copy_quiet {T : RawTy} {x : String} {r : Option RawExpr} : Quiet (.stmt (.declMemory T x r)) := by hush
theorem pushes_quiet {op : BinOp} (q : Pushes op e r s) : Quiet (.stmt s) := by cases q <;> hush
theorem capture_list {T : RawTy} {y : String} (hs : s ∈ [.decl T y (some e), .declMemory T y (some e), .declStorage T y (some e), .declMemory T y none]) :
    Quiet (.stmt s) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; rcases hs with rfl | rfl | rfl | rfl <;> hush
theorem stop_list {bs : List Nat} (hs : s ∈ [.revert, .revertRaw (.bytesLit bs)]) : Quiet (.stmt s) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; rcases hs with rfl | rfl <;> hush
theorem reaches_quiet (q : Reaches C R e i) : Quiet i := by
  rcases q with q | ⟨_, _, _, ⟨_, _, q⟩ | ⟨_, _, _, rfl⟩⟩ <;> first | exact requests_quiet q | exact copy_quiet
/-- **The requests of `push` and `pop`**, whatever is known of the getter's run. -/
theorem asks_quiet {Run} {m : String} (q : StatementPushPopReserve.Asks C R sc Run m r as i) : Quiet i := by
  cases q <;> first | exact requests_quiet ‹_› | exact copy_quiet | exact quiet_ret
/-- `CallBelow` names quiet requests only. -/
theorem below_low (low : CallBelow C sc f as fun i => bare d t i sc' ≺ bare d t j sc) :
    CallBelow C sc f as fun i => rank d t i sc' ≺ rank d t j sc where
  result res w := quiet_low quiet_ret (low.result res w)
  capture h rest c T y e s he hs := quiet_low (capture_list hs) (low.capture h rest c T y e s he hs)
  tree h rest c tag dst fail ys cands a b l n hf := quiet_low (chain_quiet (stop_list hf)) (low.tree h rest c tag dst fail ys cands a b l n hf)
section Statements
variable [FreshNames]
/-- **Blocks, `unchecked`, `checked` and source loops.** -/
theorem nested_lifts (low : StatementClosed.Nested C (bare d t)) : StatementClosed.Nested C (rank d t) where
  block ss sc u hu := nested_low (.head _) hu rfl (low.block ss sc u hu)
  unchecked ss body sc run u hu := carry (unchecked_stays run hu fun _ => id) (low.unchecked ss body sc run u hu)
  checked o ss sc m u hu := nested_low (.head _) hu rfl (low.checked o ss sc m u hu)
  loop s s' Γ sc ss a p l u hu := carry (deep_stays (fun _ => prepared_deep a p ▸ lowers_deep l u hu) fun _ => id) (low.loop s s' Γ sc ss a p l u hu)
/-- **Conditionals, lowered loops and the generated reverts of `require`.** -/
theorem branch_lifts (low : AnyHoistV2.BranchBoundsV2 C (bare d t)) : AnyHoistV2.BranchBoundsV2 C (rank d t) where
  branch c a b sc u hu := hu.elim (fun h => nested_low (.head _) h rfl (low.branch c a b sc u hu))
    fun h => nested_low (.tail _ (.head _)) h rfl (low.branch c a b sc u hu)
  body a c ss sc u hu := nested_low (.head _) hu rfl (low.body a c ss sc u hu)
  message c m sc := quiet_low (by hush) (low.message c m sc)
  reason c c' m m' Γ sc p l := quiet_low (by hush) (low.reason c c' m m' Γ sc p l)
/-- **`try` and its clauses.** -/
theorem try_lifts {rets ok err code pnc other} (low : TryDecreases.TryBoundsV2 C R (bare d t) e g args rets ok err code pnc other sc
      (bare d t (.stmt (.tryCall e g args rets ok err code pnc other)) sc)) :
    TryDecreases.TryBoundsV2 C R (rank d t) e g args rets ok err code pnc other sc (rank d t (.stmt (.tryCall e g args rets ok err code pnc other)) sc) where
  operand s' Γ p a ha i q := quiet_low (requests_quiet q) (low.operand s' Γ p a ha i q)
  attempt a b raw ts l q := quiet_low quiet_ret (low.attempt a b raw ts l q)
  check u q := quiet_low (by cases q <;> hush) (low.check u q)
  own u hu := by rcases id hu with h | ⟨_, h⟩ <;> exact nested_low (by simp only [RawStmt.blocks, List.mem_cons, true_or, or_true]) h rfl (low.own u hu)
  clause u hu := by rcases id hu with h | h | h <;> exact nested_low (by simp only [RawStmt.blocks, List.mem_cons, true_or, or_true]) h rfl (low.clause u hu)
  binder T x n h := quiet_low copy_quiet (low.binder T x n h)
/-- The branches that a lowered `require(c, E(…))` elaborates. -/
theorem require_quiet {st c args} {c' : RawExpr} {yes no Γ} (l : StatementRequireErrorGeneralOrder.Lowered C sc st c f args s)
    (p : StatementRequireErrorGeneralOrder.Prepared C sc Γ s (.ite c' yes no)) (hu : u ∈ yes ∨ u ∈ no) : Quiet (.stmt u) := by
  obtain ⟨_, _, fns, bytes, narrow⟩ := p
  have blocks := ((RawStmt.mapExprsM_blocks _ _ _ narrow).trans (RawStmt.bytesStmt_blocks C Γ _ _ bytes)).trans (RawStmt.mapExprsM_blocks _ _ _ fns)
  suffices all : ∀ b ∈ s.blocks, ∀ u ∈ b, Quiet (.stmt u) by
    rw [← blocks] at all; exact hu.elim (all _ (.head _) _) (all _ (.tail _ (.head _)) _)
  obtain ⟨_, _, _, _, _, _, _, ⟨_, rfl⟩ | ⟨_, _, _, _, _, rfl⟩⟩ := l
  · nofun
  · unfold RawStmt.requireWith; (repeat' split) <;> hush
/-- **Every request of `revert E(…)`**, whatever knot answers its encoder. -/
theorem revert_quiet {k : DecodeKnot C} {e : String} (site : RaisedStatementErrors.RevertSite C R k e args sc i sc') : Quiet i := by
  cases site with
  | argument _ _ q => exact requests_quiet q
  | encode _ _ reached => exact encoded_quiet ((EncoderStatements.standard_covered (V := fun _ => True) false _ _ _
      (fun _ _ => trivial) (fun _ _ => trivial) _ sc _ _).1 _ _ _ _ _ reached).2
  | memory _ _ _ _ reached => exact encoded_quiet ((EncoderStatements.bytes_shape (V := fun _ => True) trivial _ sc _ _).1 _ _ _ _ _ reached).2
/-- Carry a comparison over: its request is quiet. -/
local macro "lift " b:term : tactic => `(tactic| (intros; refine quiet_low ?_ ?_; rotate_left; apply $b <;> assumption; first
    | exact quiet_ret | exact copy_quiet | exact requests_quiet ‹_› | exact reaches_quiet ‹_› | exact pushes_quiet ‹_› | exact capture_list ‹_›
    | exact chain_quiet (stop_list ‹_›) | exact require_quiet ‹_› ‹_› ‹_› | (hush; done)
    | (cases ‹_ ∨ _› <;>
      first | exact requests_quiet ‹_› | exact reaches_quiet ‹_› | (obtain ⟨_, _, q⟩ := ‹∃ _, _›; exact requests_quiet q))))
/-- **Hoists of a statement's own expressions**, and the holders of revert data. -/
theorem hoist_lifts {S} (low : AnyHoistV2.HoistBoundsV2 C R (bare d t) S) : AnyHoistV2.HoistBoundsV2 C R (rank d t) S :=
  ⟨by lift low.own, by lift low.data, by lift low.held, by lift low.read⟩
/-- **The other families** of `StatementClosed.Own`: transfers, declarations, assignments, `op=`, sends, pushes, call statements, `try`.
Premises are the four fields of tuple parents and, whole, the four with a clause guarded by a run of the measured knot, which differs between
the ranks. Their requests are quiet too, which leaves the drop without the turn at runs of the knot of `rank d t`; `low` does not give it. -/
theorem own_lifts [DecidableRel (WellFoundedRelation.rel (α := α × β))] [DecidableRel (WellFoundedRelation.rel (α := α × (Nat × Nat) × β))]
    (low : StatementClosed.Own C R (bare d t))
    (member : ∀ b m args, m ≠ "push" → m ≠ "pop" → m ≠ "transfer" → ∀ sc Γ,
      StatementComputedCallGeneralOrder.Comparisons C R (rank d t) (.call (.field b m) args) sc Γ)
    (value : ∀ f args, (∀ g, f ≠ .name g) → (∀ b m, f ≠ .field b m) → ∀ sc Γ,
      StatementComputedCallGeneralOrder.Comparisons C R (rank d t) (.call f args) sc Γ)
    (pushed : ∀ b a, (∀ f args, b ≠ .call f args) → StatementPushValueGeneralOrder.PushValueBounds C R (rank d t) b a)
    (reverted : StatementRevertErrorGeneralOrder.RevertErrorBounds C R (rank d t))
    (declPrelude : ∀ vs view rest sc st memo, StatementSliceTuplesGeneralOrder.PreludeDecrease C (rank d t)
      (.tupleDecl vs (.call "#sliceDecode" (view :: rest))) view sc st memo)
    (declResume : ∀ vs view rest sc st memo, StatementSliceTuplesGeneralOrder.ResumeDecrease C (rank d t) (.tupleDecl vs) view rest sc st memo)
    (assignPrelude : ∀ ls view rest sc st memo, StatementSliceTuplesGeneralOrder.PreludeDecrease C (rank d t)
      (.tupleAssign ls (.call "#sliceDecode" (view :: rest))) view sc st memo)
    (assignResume : ∀ ls view rest sc st memo, StatementSliceTuplesGeneralOrder.ResumeDecrease C (rank d t) (.tupleAssign ls) view rest sc st memo) :
    StatementClosed.Own C R (rank d t) :=
  ⟨by lift low.transfer, by lift low.loweredLoop, by lift low.declInitLow, by lift low.declInitCalled, by lift low.assignLow,
    fun _ _ _ _ _ _ p _ _ q => below_low (low.assignCalled _ _ _ _ _ _ p _ _ q),
    by lift low.storageWhole, by lift low.storageArgument, by lift low.storageLateCopy, by lift low.storageResult,
    fun _ _ _ n _ _ _ p => have b := low.memoryLow _ _ _ n _ _ _ p; ⟨by lift b.size, by lift b.whole, by lift b.argument, by lift b.lateCopy⟩,
    fun _ _ _ n _ _ _ p _ _ l => have b := low.memoryCalled _ _ _ n _ _ _ p _ _ l; ⟨fun res w h h' => quiet_low quiet_ret (b.result res w h h'), by lift b.capture, by lift b.tree⟩,
    have b := low.opAssignOther; ⟨by lift b.left, by lift b.right, by lift b.rewritten⟩,
    by lift low.pushOpAssign, by lift low.pushIncDec, by lift low.sendOperands, by lift low.sendBody, by lift low.sendWrite, by lift low.sendNested,
    pushed, by lift low.pushManyGetter, by lift low.pushManyLateCopy, by lift low.pushManyOrdinary,
    fun f args sc Γ => have b := low.callName f args sc Γ
      ⟨by lift b.discard, by lift b.builtin, by lift b.modular, by lift b.argument, by lift b.lateCopy, by lift b.ordinary, by lift b.constructor⟩,
    member, value,
    have b := low.sliceBase; ⟨by lift b.base, fun _ _ _ _ _ o _ _ ty _ p =>
      have b := b.initializer _ _ _ _ _ o _ _ ty _ p; ⟨by lift b.hoist, by lift b.argument, by lift b.lateCopy,
        fun _ _ l => have b := b.result _ _ l; ⟨by lift b.result, by lift b.capture, by lift b.tree⟩⟩⟩,
    reverted,
    fun c e args sc st => have b := low.requireErr c e args sc st
      ⟨by lift b.hoist, by lift b.branch, by lift b.literal, by lift b.holder, by lift b.read⟩,
    fun _ _ _ _ _ _ _ _ _ _ => try_lifts (low.tryCall ..),
    have b := low.receiverPush; ⟨by lift b.first, by lift b.late, by lift b.getter, by lift b.pushed⟩,
    declPrelude, declResume, assignPrelude, assignResume⟩
end Statements
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryTurnRoutes.tail_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/ #guard_msgs (whitespace := lax) in #print axioms tail_bounds
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryTurnRoutes.builtin_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/ #guard_msgs (whitespace := lax) in #print axioms builtin_quiet
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryTurnRoutes.early_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/ #guard_msgs (whitespace := lax) in #print axioms early_quiet
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryTurnRoutes.encode_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/ #guard_msgs (whitespace := lax) in #print axioms encode_quiet
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryTurnRoutes.decode_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/ #guard_msgs (whitespace := lax) in #print axioms decode_quiet
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryTurnRoutes.raw_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/ #guard_msgs (whitespace := lax) in #print axioms raw_quiet
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryTurnRoutes.slice_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/ #guard_msgs (whitespace := lax) in #print axioms slice_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryTurnRoutes.scoped_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/ #guard_msgs (whitespace := lax) in #print axioms scoped_bounds
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryTurnRoutes.callValue_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/ #guard_msgs (whitespace := lax) in #print axioms callValue_quiet
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryTurnRoutes.call_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/ #guard_msgs (whitespace := lax) in #print axioms call_bounds
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryTurnRoutes.body_rises' depends on axioms: [propext, Classical.choice, Quot.sound] -/ #guard_msgs (whitespace := lax) in #print axioms body_rises
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryTurnRoutes.lost_rises' depends on axioms: [propext, Quot.sound] -/ #guard_msgs (whitespace := lax) in #print axioms lost_rises
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryTurnRoutes.asks_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/ #guard_msgs (whitespace := lax) in #print axioms asks_quiet
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryTurnRoutes.nested_lifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/ #guard_msgs (whitespace := lax) in #print axioms nested_lifts
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryTurnRoutes.branch_lifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/ #guard_msgs (whitespace := lax) in #print axioms branch_lifts
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryTurnRoutes.hoist_lifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/ #guard_msgs (whitespace := lax) in #print axioms hoist_lifts
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryTurnRoutes.revert_quiet' depends on axioms: [propext, Classical.choice, Quot.sound] -/ #guard_msgs (whitespace := lax) in #print axioms revert_quiet
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryTurnRoutes.own_lifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/ #guard_msgs (whitespace := lax) in #print axioms own_lifts
end Solidity.ElabKnotLaws.RankClosed.EntryTurnRoutes
