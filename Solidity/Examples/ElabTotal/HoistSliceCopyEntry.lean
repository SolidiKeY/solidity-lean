import Solidity.Goals.ElabTotal
import Solidity.Correctness.Elab.KnotStable.HoistArgumentTrace
import Solidity.Correctness.Elab.KnotStable.StmtTraceExistence.Hoist
import Solidity.Correctness.Lowering.Total.FunctionTypeParserLaws.Strings

/-! Kernel controls using the production knot bodies, with bounded unfolding
only in this example module. No successful final-result hypothesis is supplied. -/
namespace Solidity.Examples.ElabTotal.HoistSliceCopyEntry
open Solidity Semantics ElabAgree ElabAgree.HoistConditional

private def C0 : Contract := { vars := [] }
private abbrev Knot0 := DecodeKnot C0
private def unfoldKnot : Nat → Knot0
  | 0 => fun _ => throw "control recursion exhausted"
  | n + 1 => knotF C0 (unfoldKnot n)
private def view : RawExpr := .call "#sliceDesc" [.name "input", .num 0, .num 1]
private def request : ElabV2.Call := .hoist (.call "#sliceCopy" [view])
private def sc : ElabScope := { funs := [] }
private def source (E : Ty) : ECtx := [("input", .mem (.array E))]
private def rank (_ : ElabV2.Call) (_ : ElabScope) : Nat := 0

-- Normalize only the shared reader/state plumbing of actual callback runs.
local macro "control_state" : tactic => `(tactic|
  dsimp only [nctx, ctx, get, getThe, liftM, MonadLift.monadLift, MonadLiftT.monadLift,
    MonadStateOf.get, ReaderT.bind, StateT.bind, bind, ReaderT.pure, StateT.pure,
    pure, StateT.get, Except.bind, Except.pure, read, readThe, MonadReaderOf.read,
    ReaderT.read, set, MonadStateOf.set, StateT.set])

-- Expose the same private production helper by checked definitional equality.
local macro "expose_assignment" : tactic => `(tactic|
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let type ← Lean.Meta.deltaExpand (← goal.getType)
      (fun n => n.toString.endsWith ".hoistAssignPartsWith")
    Lean.Elab.Tactic.replaceMainGoal [← goal.replaceTargetDefEq type])

/-- The actual supported primitive element producer emits the source-to-target
assignment used by the copy block, preserving its incoming state and memo. -/
theorem supported_element_copy :
    sliceElementCopy (.prim .uint) []
      (.index (.name "input") (sliceAdd (.num 0) (.name "se2")))
      (.index (.name "mv3") (.name "se2")) sc (source (.prim .uint), 4) {} =
      .ok (([.assign (.index (.name "mv3") (.name "se2"))
        (.index (.name "input") (.name "se2"))], (source (.prim .uint), 4)), {}) := by
  rfl

-- Evaluator regression for the complete production entry. The kernel control
-- above certifies the element producer; this guard additionally checks the full
-- finite unfolding reaches a nonempty program and its allocated result name.
#guard match knotF C0 (unfoldKnot 3) request sc (source (.prim .uint), 0) {} with
  | .ok (((program, .name x), (_, counter)), _) =>
      !program.isEmpty && x == toString (Var.fresh "mv" 3) && counter ≥ 4
  | _ => false

/-- The delivered theorem applies to the real supported entry and preserves
its complete result, including program, locals, counter and memo. -/
theorem supported_cut_agreement :
    knotF C0 (unfoldKnot 3) request sc (source (.prim .uint), 0) {} =
      knotF C0 (ElabV2.cut rank 1 (unfoldKnot 3)) request sc
        (source (.prim .uint), 0) {} := by
  apply sliceCopy_entry_cut_run
  · unfold SlicePreludeBelow
    intros
    exact Nat.zero_lt_succ 0
  · unfold SliceCopyBodyBelow
    intros
    exact Nat.zero_lt_succ 0

/-- Cutting the first reached copy-block statement at equality refuses: the
strict decrease cannot be replaced by a non-strict bound. -/
theorem supported_empty_cut :
    knotF C0 (ElabV2.cut rank 0 (unfoldKnot 3)) request sc
      (source (.prim .uint), 0) {} = .error "" := by
  conv => lhs; whnf
  rw [synth]
  rfl

/-- A dynamic reference row reaches the production unsupported-copy boundary
before any generated block callback, even under an empty cut. -/
theorem reference_refusal :
    knotF C0 (ElabV2.cut rank 0 (unfoldKnot 3)) request sc
      (source (.ref (.array (.prim .uint))), 0) {} =
      .error "sliceReferenceCopyUnsupported: a slice reference element needs a fixed primitive row; other reference shapes are refused" := by
  conv => lhs; whnf
  rw [synth]
  rfl

private theorem bytesDecl (Γ : ECtx) (x : String) (n : Nat) :
    bytesStmt C0 Γ (.decl (.named "uint") x (some (.num n))) =
      .ok (.decl (.named "uint") x (some (.num n))) := by
  simp only [bytesStmt, RawStmt.mapExprsM, Option.mapM, (bytesPure_other C0 Γ).1,
    pure, Except.pure, bind, Except.bind]
  rfl

open Solidity.Correctness.Lowering.Total.FunctionTypeParserLaws
private theorem uintNarrow : narrowTy? "uint" = none := by
  unfold narrowTy?
  rw [Str.startsWith_mk "uint".data "uint".data]
  simp only [show decide ("uint".data.take "uint".data.length = "uint".data) = true from rfl, ↓reduceIte]
  rw [Str.drop_mk "uint".data 4]
  rfl
private theorem uintBytes : bytesTy? "uint" = none := rfl
private theorem uintFn : fnTy? "uint" = false := rfl
private theorem uintDecl : elabDeclTy C0 (.named "uint") = .ok (.uint, 256) := by
  unfold elabDeclTy
  dsimp only
  rw [uintNarrow, uintBytes]
  dsimp only
  rw [uintFn, elabTy]
  rfl

-- Shared tactic script; each invocation produces its own kernel proof.
local macro "literal_decl_control" : tactic => `(tactic|
  (refine ⟨?_, ?_⟩
   case refine_2 =>
     conv => lhs; whnf
     conv => pattern (RawStmt.mapExprsM _ _)
             simp only [RawStmt.mapExprsM, Option.mapM, (fnPure_other C0 _).1,
               pure, Except.pure, bind, Except.bind]
     conv => pattern (ElabM.lift _ _ _ _); whnf
     simp only [pure_bind]
     conv => lhs; whnf
     rw [bytesDecl]
     conv => pattern (ElabM.lift _ _ _ _); whnf
     conv => lhs; whnf
     conv => pattern (forIn _ _ _); whnf
     dsimp only
     simp only [Bool.false_eq_true, ↓reduceIte]
     rw [(narrowWholeUse?_other C0 _).1]
     conv => lhs; whnf
     conv => pattern (RawStmt.mapExprsM _ _)
             simp only [RawStmt.mapExprsM, Option.mapM, (narrowPure_other C0 _ _).1,
               pure, Except.pure, bind, Except.bind]
     conv => pattern (ElabM.lift _ _ _ _); whnf
     conv => lhs; whnf
     conv => pattern (ElabRec.elabStmt1 _ _ _ _ _); whnf
     conv => pattern (ElabM.lift _ _ _ _); whnf
     conv => lhs; whnf
     rw [uintDecl]
     conv => lhs; whnf
     conv => pattern (StateT.lift _ _); whnf
     conv => lhs; whnf
     dsimp only
     simp only [pure, StateT.pure, Except.pure]
     conv => lhs; whnf
     simp only [nctx, bind, ReaderT.bind, StateT.bind, Except.bind]
     conv => lhs; whnf
     simp only [get, pure, ReaderT.pure, StateT.pure, Except.pure, Option.mapM, checkIn]
     simp only [getThe, MonadStateOf.get]
     simp only [liftM, MonadLift.monadLift, MonadLiftT.monadLift, StateT.get, pure, StateT.pure, Except.pure]
     rw [check.eq_def]
     conv => lhs; whnf
     rw [uintBytes]
     rfl))

/-- The first statement of the supported generated copy block succeeds with
its actual context, counter and memo. This is a component control, not a
full-entry success theorem. -/
theorem supported_length_declaration : ∃ P,
    knotF C0 (unfoldKnot 2) (.stmt (.decl (.named "uint") "se1" (some (.num 1)))) sc (source (.prim .uint), 4) {} =
      .ok ((P, (("se1", .val .uint) :: source (.prim .uint), 4)), {}) := by
  literal_decl_control

private def alloc : RawStmt := .declMemory (.array (.named "uint")) "mv3"
  (some (.newArr (.array (.named "uint")) (.name "se1")))
private def afterLength : ECtx := ("se1", .val .uint) :: source (.prim .uint)
private theorem bytesAlloc (Γ : ECtx) : bytesStmt C0 Γ (.declMemory (.array (.named "uint")) "mv3"
  (some (.newArr (.array (.named "uint")) (.name "se1")))) = .ok alloc := by
  simp only [alloc, bytesStmt, RawStmt.mapExprsM, Option.mapM, bytesPure_newArr,
    (bytesPure_other C0 Γ).2.1, pure, Except.pure, bind, Except.bind]
  rfl
private theorem uintArray : elabTyW C0 (.array (.named "uint")) =
    .ok (.ref (.array (.prim .uint)), []) := by
  simp only [elabTyW, valueRows?, uintNarrow]
  rfl
/-- The actual supported allocation callback succeeds with its resulting memory
local, counter and memo. Full-entry success remains a separate obligation. -/
theorem supported_allocation : ∃ P,
    knotF C0 (unfoldKnot 2) (.stmt alloc) sc (afterLength, 4) {} =
      .ok ((P, (("mv3", .mem (.array (.prim .uint))) :: afterLength, 4)), {}) := by
  refine ⟨?_, ?_⟩
  case refine_2 =>
    conv => lhs; whnf
    conv => pattern (RawStmt.mapExprsM _ _)
            simp only [RawStmt.mapExprsM, Option.mapM, fnPure_newArr, (fnPure_other C0 _).2.1,
              pure, Except.pure, bind, Except.bind]
    conv => pattern (ElabM.lift _ _ _ _); whnf
    simp only [pure_bind]
    conv => lhs; whnf
    rw [bytesAlloc]
    conv => pattern (ElabM.lift _ _ _ _); whnf
    conv => lhs; whnf
    rw [uintArray]
    conv => lhs; whnf
    rw [shapeCheck]
    rw [exprShape]
    rw [uintArray]
    conv => lhs; whnf
    conv => pattern (forIn _ _ _); whnf
    dsimp only
    simp only [↓reduceIte]
    rw [narrowWholeAt?, narrowBase?, narrowWholeUse?_newArr, narrowWholeUse?_name]
    conv => lhs; whnf
    conv => pattern (RawStmt.mapExprsM _ _)
            simp only [alloc, RawStmt.mapExprsM, Option.mapM, narrowPure_newArr,
              (narrowPure_other C0 _ _).2.1, pure, Except.pure, bind, Except.bind]
    conv => pattern (ElabM.lift _ _ _ _); whnf
    conv => lhs; whnf
    rw [uintArray]
    conv => lhs; whnf
    rw [shapeCheck, exprShape, uintArray]
    conv => lhs; whnf
    conv => pattern (ElabRec.elabStmt1 _ _ _ _ _); whnf
    rw [uintArray]
    conv => lhs; whnf
    simp only [Functor.map, Except.map]
    conv => pattern (ElabM.lift _ _ _ _); whnf
    conv => lhs; whnf
    dsimp only
    conv => lhs; whnf
    simp only [elabNewTy, uintArray, Functor.map, Except.map]
    simp only [bind, ReaderT.bind, StateT.bind, Except.bind]
    conv => lhs; whnf
    conv => pattern (ElabM.lift _ _ _ _); whnf
    dsimp only
    simp only [pure, ReaderT.pure, StateT.pure, Except.pure]
    conv => lhs; whnf
    simp only [RefTy.newArrOk, Ty.mapFree, Ty.defaultOkS]
    conv => lhs; whnf
    dsimp only [Bool.and, ReaderT.pure, StateT.pure, Except.pure]
    conv => lhs; whnf
    control_state
    simp only [↓reduceIte]
    conv => lhs; whnf
    control_state
    conv => lhs; whnf
    conv => pattern (elabSize _ _ _ _ _); whnf
    control_state
    conv => lhs; whnf
    simp only [checkIn]
    rw [check]
    conv => lhs; whnf
    rw [checkVia]
    rw [synth]
    conv => lhs; whnf
    rfl
    all_goals intros; contradiction
private def afterAllocation : ECtx := ("mv3", .mem (.array (.prim .uint))) :: afterLength
/-- The generated index initializer succeeds after the allocation callback,
retaining its memory local, fresh counter and memo. -/
theorem supported_index_declaration : ∃ P,
    knotF C0 (unfoldKnot 2) (.stmt (.decl (.named "uint") "se2" (some (.num 0)))) sc (afterAllocation, 4) {} =
      .ok ((P, (("se2", .val .uint) :: afterAllocation, 4)), {}) := by
  literal_decl_control

private def afterIndex : ECtx := ("se2", .val .uint) :: afterAllocation

private theorem synthSe2 : synth C0 afterIndex.toNCtx (.name "se2") =
    .ok (.val .uint (.simple (.local .here))) := by
  rw [synth]; rfl
private theorem checkSe2 : check C0 afterIndex.toNCtx .uint (.name "se2") =
    .ok (.simple (.local .here)) := by
  rw [check, checkVia, synthSe2]
  rfl
  all_goals intros; contradiction
private theorem bytesCopy : bytesStmt C0 afterIndex
    (.assign (.index (.name "mv3") (.name "se2")) (.index (.name "input") (.name "se2"))) =
    .ok (.assign (.index (.name "mv3") (.name "se2")) (.index (.name "input") (.name "se2"))) := by
  simp only [bytesStmt, RawStmt.mapExprsM, bytesPure_index, (bytesPure_other C0 afterIndex).2.1,
    pure, Except.pure, bind, Except.bind]
  rfl
private theorem narrowMv : narrowWholeUse? C0 afterIndex (.index (.name "mv3") (.name "se2")) = none := by
  rw [narrowWholeUse?_index, narrowWholeUse?_name, narrowBase?]
  rfl
private theorem narrowInput : narrowWholeUse? C0 afterIndex (.index (.name "input") (.name "se2")) = none := by
  rw [narrowWholeUse?_index, narrowWholeUse?_name, narrowBase?]
  rfl
private theorem hoistIndexWith (rc : ElabRec C0) (x : String)
    (hx : rc.hoist (.name x) = pure ([], .name x)) :
    hoistWith C0 rc (.index (.name x) (.name "se2")) {sc with top := false} (afterIndex, 4) {} =
      .ok ((([], .index (.name x) (.name "se2")), (afterIndex, 4)), {}) := by
  unfold hoistWith
  rw [show (liftM (RawExpr.index (.name x) (.name "se2")).foldConst : ElabM RawExpr) =
    pure (.index (.name x) (.name "se2")) from rfl]
  simp -zeta only [pure_bind, hx]
  rw [show (RawExpr.name "se2").hasIncDec = false from by simp [RawExpr.hasIncDec, RawExpr.any]]
  simp -zeta only [Bool.false_eq_true, if_false]
  control_state
  simp -zeta only [powerDataNeeded, RawExpr.any, RawExpr.hasIdxLen, RawExpr.hasCast,
    hasNarrow, checkedNarrow?, Bool.false_or, Option.isSome_none,
    Bool.false_eq_true, if_false]
  rfl
private theorem hoistIndex (x : String) :
    hoistWithCallbacks C0 (fun e => unfoldKnot 0 (.hoist e)) (fun s => unfoldKnot 0 (.stmt s))
      (fun f args res w t c rn sf => unfoldKnot 0 (.callRet f args res w t c rn sf))
      (.index (.name x) (.name "se2")) {sc with top := false} (afterIndex, 4) {} =
      .ok ((([], .index (.name x) (.name "se2")), (afterIndex, 4)), {}) := by
  unfold hoistWithCallbacks
  rw [ElabHoist.namedStructural_eq]
  apply hoistIndexWith
  rfl
private theorem synthMv : synth C0 afterIndex.toNCtx (.name "mv3") =
    .ok (.mpath (.ref (.array (.prim .uint))) (.var (.there .here) rfl)) := by
  rw [synth]
  rfl
private theorem synthInput : synth C0 afterIndex.toNCtx (.name "input") =
    .ok (.mpath (.ref (.array (.prim .uint))) (.var (.there (.there (.there .here))) rfl)) := by
  rw [synth]
  rfl
private theorem synthSourceIndex : synth C0 afterIndex.toNCtx (.index (.name "input") (.name "se2")) =
    .ok (.mpath (.prim .uint) (.loc (.index .dyn
      (.var (.there (.there (.there .here))) rfl) (.simple (.local .here))))) := by
  rw [synth, synthInput]
  control_state
  rw [checkSe2]
private theorem synthTargetIndex (i : RawExpr) (v : Val C0 afterIndex.toNCtx.ctx .uint)
    (hi : check C0 afterIndex.toNCtx .uint i = .ok v) :
    synth C0 afterIndex.toNCtx (.index (.name "mv3") i) =
      .ok (.mpath (.prim .uint) (.loc (.index .dyn (.var (.there .here) rfl) v))) := by
  rw [synth, synthMv]
  control_state
  rw [hi]
private theorem checkZero : check C0 afterIndex.toNCtx .uint (.num 0) =
    .ok (.simple (.lit 0 (by decide))) := by
  rw [check]
  rfl
private def copyWrite : Stmt C0 afterIndex.toNCtx.ctx afterIndex.toNCtx.ctx :=
  .assignMem (.index .dyn (.var (.there .here) rfl) (.simple (.local .here)))
    (.val (.readMem (.index .dyn (.var (.there (.there (.there .here))) rfl) (.simple (.local .here)))))
/-- The actual copy assignment emits the typed memory write, retaining its
reader-selected scope, locals, counter and memo. -/
theorem supported_copy_assignment :
  knotF C0 (unfoldKnot 0) (.stmt (.assign (.index (.name "mv3") (.name "se2"))
    (.index (.name "input") (.name "se2")))) { sc with top := false } (afterIndex, 4) {} =
    .ok (([.of afterIndex.toNCtx copyWrite], (afterIndex, 4)), {}) := by
  conv => lhs; whnf
  conv => pattern (RawStmt.mapExprsM _ _)
          simp only [RawStmt.mapExprsM, fnPure_index, (fnPure_other C0 _).2.1,
            pure, Except.pure, bind, Except.bind]
  conv => pattern (ElabM.lift _ _ _ _); whnf
  conv => lhs; whnf
  rw [bytesCopy]
  conv => pattern (ElabM.lift _ _ _ _); whnf
  conv => lhs; whnf
  conv => pattern (forIn _ _ _); whnf
  dsimp only
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [narrowMv]
  conv => lhs; whnf
  conv => pattern (List.forIn'.loop _ _ _ _ _); whnf
  dsimp only
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [narrowInput]
  conv => lhs; whnf
  dsimp only
  conv => pattern (RawStmt.mapExprsM _ _)
          simp only [RawStmt.mapExprsM, narrowPure_index, (narrowPure_other C0 _ _).2.1,
            pure, Except.pure, bind, Except.bind]
  conv => pattern (ElabM.lift _ _ _ _); whnf
  conv => lhs; whnf
  conv => pattern (ElabRec.hoistStmt _ _ _ _ _); whnf
  expose_assignment
  conv => lhs; whnf
  dsimp only
  simp -zeta only [Bool.false_eq_true, if_false]
  control_state
  rw [hoistIndex]
  control_state
  rw [synthSourceIndex]
  dsimp only
  conv => pattern (synth _ _ _)
          change synth C0 afterIndex.toNCtx (.index (.name "mv3") (.num 0))
  rw [synthTargetIndex _ _ checkZero]
  dsimp only
  rw [show (RawExpr.index (.name "mv3") (.name "se2")).hasIncDec = false from
    by simp [RawExpr.hasIncDec, RawExpr.any]]
  simp -zeta only [Bool.false_eq_true, if_false]
  control_state
  rw [hoistIndex]
  dsimp only
  rw [show widthPath? C0 afterIndex (.index (.name "mv3") (.name "se2")) =
    some ([], "[]", .prim .uint) from rfl]
  dsimp only [Option.any]
  simp -zeta only [Bool.false_eq_true, if_false]
  control_state
  conv => pattern (ElabRec.elabStmt1 _ _ _ _ _); whnf
  simp only [synthM]
  control_state
  rw [synthTargetIndex _ _ checkSe2]
  conv => pattern (ElabM.lift _ _ _ _); whnf
  dsimp only
  simp only [checkIn]
  rw [check, checkVia, synthSourceIndex]
  rfl
  all_goals intros; contradiction
private def incExpr : RawExpr := .binop .add (.name "se2") (.num 1)
private def incStmt : RawStmt := .assign (.name "se2") incExpr
private theorem bytesInc : bytesStmt C0 afterIndex (.assign (.name "se2") (.binop .add (.name "se2") (.num 1))) = .ok incStmt := by
  simp only [incStmt, incExpr, bytesStmt, RawStmt.mapExprsM, bytesPure_binop,
    (bytesPure_other C0 afterIndex).2.1, (bytesPure_other C0 afterIndex).1,
    pure, Except.pure, bind, Except.bind]
  rfl
private theorem narrowInc : narrowWholeUse? C0 afterIndex (.binop .add (.name "se2") (.num 1)) = none := by
  simp only [incExpr, narrowWholeUse?_binop, narrowWholeUse?_name, (narrowWholeUse?_other C0 afterIndex).1]
  rfl
private theorem incTy : intTyOf C0 afterIndex (.binop .add (.name "se2") (.num 1)) = some (.uint, 256) := rfl
private theorem incPure : narrowPure C0 false afterIndex (.binop .add (.name "se2") (.num 1)) = .ok incExpr := by
  rw [narrowPure_binop]
  simp only [(narrowPure_other C0 _ _).1, (narrowPure_other C0 _ _).2.1,
    pure, Except.pure, bind, Except.bind]
  unfold narrowWrapNode
  rw [incTy]
  rfl
private theorem hoistTopIncWith (H : RawExpr → ElabM (SProg C0 × RawExpr))
    (h1 : H (.num 1) = pure ([], .num 1)) :
    hoistTopWith C0 H (.binop .add (.name "se2") (.num 1))
      {sc with top := false} (afterIndex, 4) {} =
      .ok ((([], incExpr), (afterIndex, 4)), {}) := by
  conv => lhs; whnf
  conv => pattern (hoistPairWith _ _ _ _ _ _ _); whnf
  rw [h1]
  control_state
  simp -zeta only [powerDataNeeded, RawExpr.any, RawExpr.hasIncDec, RawExpr.hasIdxLen, RawExpr.hasCast,
    hasNarrow, checkedNarrow?, Bool.false_or, Bool.false_and, Option.isSome_none,
    Bool.false_eq_true, if_false]
  simp -zeta only [Bool.and_false, Bool.false_eq_true, if_false, captureBefore,
    List.any_cons, List.any_nil, RawExpr.hasIncDec, RawExpr.any]
  rfl
private def incWrite : Stmt C0 afterIndex.toNCtx.ctx afterIndex.toNCtx.ctx :=
  .assignLocal .here (.binop .add rfl rfl (.simple (.local .here)) (.simple (.lit 1 (by decide))))
/-- The actual copy-loop increment preserves the exact locals, counter and memo. -/
theorem supported_increment_assignment :
  knotF C0 (unfoldKnot 0) (.stmt incStmt) {sc with top := false} (afterIndex, 4) {} =
    .ok (([.of afterIndex.toNCtx incWrite], (afterIndex, 4)), {}) := by
  conv => lhs; whnf
  conv => pattern (RawStmt.mapExprsM _ _)
          simp only [RawStmt.mapExprsM, fnPure_binop, (fnPure_other C0 _).1,
            (fnPure_other C0 _).2.1, pure, Except.pure, bind, Except.bind]
  conv => pattern (ElabM.lift _ _ _ _); whnf
  conv => lhs; whnf
  rw [bytesInc]
  conv => pattern (ElabM.lift _ _ _ _); whnf
  conv => lhs; whnf
  conv => pattern (forIn _ _ _); whnf
  dsimp only
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [show narrowWholeUse? C0 afterIndex (.name "se2") = none from by rw [narrowWholeUse?_name]; rfl]
  conv => lhs; whnf
  conv => pattern (List.forIn'.loop _ _ _ _ _); whnf
  dsimp only
  simp only [Bool.false_eq_true, ↓reduceIte]
  dsimp only [incExpr]
  rw [narrowInc]
  conv => lhs; whnf
  dsimp only
  conv => pattern (RawStmt.mapExprsM _ _)
          simp only [incStmt, incExpr, sc, RawStmt.mapExprsM, incPure,
            (narrowPure_other C0 _ _).2.1, pure, Except.pure, bind, Except.bind]
  conv => pattern (ElabM.lift _ _ _ _); whnf
  conv => lhs; whnf
  conv => pattern (ElabRec.hoistStmt _ _ _ _ _); whnf
  expose_assignment
  dsimp only
  simp -zeta only [if_true]
  control_state
  rw [hoistTopIncWith _ (hoistWithCallbacks_num C0 (unfoldKnot 0) 1)]
  control_state
  conv => pattern (synth _ _ _)
          change synth C0 afterIndex.toNCtx (.name "se2")
  rw [synthSe2]
  dsimp only
  rw [show (RawExpr.name "se2").hasIncDec = false from by simp [RawExpr.hasIncDec, RawExpr.any]]
  simp -zeta only [Bool.false_eq_true, if_false, hoistWithCallbacks_name]
  control_state
  rw [show widthPath? C0 afterIndex (.name "se2") = none from rfl]
  dsimp only [Option.any]
  simp -zeta only [Bool.false_eq_true, if_false]
  control_state
  conv => pattern (ElabRec.elabStmt1 _ _ _ _ _); whnf
  simp only [synthM]
  control_state
  rw [synthSe2]
  conv => pattern (ElabM.lift _ _ _ _); whnf
  dsimp only
  simp only [checkIn]
  rw [check]
  simp only [RawExpr.constRat?, RawExpr.isLit, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    bind, Option.bind]
  rw [checkVia, synth]
  simp only [RawExpr.constRat?, RawExpr.isLit, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    bind, Option.bind]
  rw [synthSe2]
  dsimp only [bind, Except.bind, TExpr.toVal?]
  simp only [pure, Except.pure, show (PrimTy.uint == PrimTy.int) = false from rfl,
    Bool.false_and, Bool.false_eq_true, if_false, BinOp.accepts, BinOp.ret,
    PrimTy.isNumeric, BinOp.isArith]
  rw [checkSe2, show check C0 afterIndex.toNCtx .uint (.num 1) =
    .ok (.simple (.lit 1 (by decide))) from by rw [check]; rfl]
  rfl
  all_goals intros; contradiction
private def copyBody : List RawStmt :=
  [.assign (.index (.name "mv3") (.name "se2")) (.index (.name "input") (.name "se2")),
   .assign (.name "se2") (.binop .add (.name "se2") (.num 1))]
private def copyLoop : RawStmt := .whileLoop {} (.binop .lt (.name "se2") (.name "se1")) copyBody
private theorem bytesLoop : bytesStmt C0 afterIndex (.whileLoop {} (.binop .lt (.name "se2") (.name "se1")) copyBody) = .ok copyLoop := by
  simp only [copyLoop, bytesStmt, RawStmt.mapExprsM, RawLoopSpec.mapM,
    bytesPure_binop, (bytesPure_other C0 afterIndex).2.1, pure, Except.pure, bind, Except.bind]
  rfl
private theorem bytesLoopCore : bytesStmt C0 afterIndex
    (.loop {} (.binop .lt (.name "se2") (.name "se1")) copyBody) =
    .ok (.loop {} (.binop .lt (.name "se2") (.name "se1")) copyBody) := by
  simp only [bytesStmt, RawStmt.mapExprsM, RawLoopSpec.mapM,
    bytesPure_binop, (bytesPure_other C0 afterIndex).2.1, pure, Except.pure, bind, Except.bind]
  rfl
private theorem lowerAssign (a b : RawExpr) :
    lowerStmt none (.assign a b) = pure (.assign a b, []) := by
  rw [LowerKernel.fixed.2.1]
  funext fl
  rcases fl with ⟨brk, cnt, ret, inside⟩
  cases inside <;> rfl
private theorem lowerCopyLoop : lowerLoops none [copyLoop] sc (afterIndex, 4) {} =
    .ok (([.loop {} (.binop .lt (.name "se2") (.name "se1")) copyBody], (afterIndex, 4)), {}) := by
  unfold lowerLoops
  rw [LowerKernel.fixed.1]
  simp only [LowerKernel.listStep]
  rw [LowerKernel.fixed.2.1]
  simp only [copyLoop, LowerKernel.stmtStep, ↓reduceIte, bind_pure_comp]
  rw [LowerKernel.fixed.2.2]
  simp only [LowerKernel.loopStep,
    show (RawExpr.binop .lt (.name "se2") (.name "se1")).hasIncDec = false from by simp [RawExpr.hasIncDec, RawExpr.any],
    Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, bind_pure_comp]
  rw [LowerKernel.fixed.1]
  simp only [copyBody, LowerKernel.listStep, lowerAssign, pure_bind, List.isEmpty_nil, ↓reduceIte, LowerKernel.fixed.1]
  rfl
private theorem condNarrow : narrowWholeUse? C0 afterIndex
    (.binop .lt (.name "se2") (.name "se1")) = none := by
  simp only [narrowWholeUse?_binop, narrowWholeUse?_name]
  rfl
private theorem condTy : intTyOf C0 afterIndex
    (.binop .lt (.name "se2") (.name "se1")) = some (.bool, 256) := by
  rfl
private theorem condWrap : narrowWrapNode C0 false afterIndex
    (.binop .lt (.name "se2") (.name "se1")) = .ok (.binop .lt (.name "se2") (.name "se1")) := by
  unfold narrowWrapNode
  rw [condTy]
  rfl
private theorem condPure : narrowPure C0 false afterIndex
    (.binop .lt (.name "se2") (.name "se1")) = .ok (.binop .lt (.name "se2") (.name "se1")) := by
  rw [narrowPure_binop]
  simp only [(narrowPure_other C0 false afterIndex).2.1, pure, Except.pure, bind, Except.bind]
  exact condWrap
private theorem captureCond : captureBefore C0 (.name "se1") [.name "se2"] { funs := [] } (afterIndex, 4) {} =
    .ok ((([], .name "se1"), (afterIndex, 4)), {}) := by
  simp only [captureBefore, List.any_cons, List.any_nil, RawExpr.hasIncDec, RawExpr.any]
  rfl
private theorem checkSe1 : check C0 afterIndex.toNCtx .uint (.name "se1") =
    .ok (.simple (.local (.there (.there .here)))) := by
  rw [check, checkVia, synth]
  rfl
  all_goals intros; contradiction
private theorem body_run : ∃ b,
    elabScopeWith C0 (elabBranchWith C0 (fun s => unfoldKnot 1 (.stmt s)))
      afterIndex.toNCtx copyBody {funs := []} (afterIndex, 4) {} =
      .ok ((b, (afterIndex, 4)), {}) := by
  refine ⟨?_, ?_⟩
  case refine_2 =>
    apply Solidity.Correctness.Lowering.Sim.CoverageBranch.scope_run
    · apply Solidity.Correctness.Lowering.Sim.CoverageBranch.branch_run
      exact .cons supported_copy_assignment (.cons supported_increment_assignment (.nil _ _))
    · rfl
private theorem loop_run : ∃ P,
    knotF C0 (unfoldKnot 2) (.stmt copyLoop) sc (afterIndex, 4) {} =
      .ok ((P, (afterIndex, 4)), {}) := by
  obtain ⟨b, hb⟩ := body_run
  refine ⟨?_, ?_⟩
  case refine_2 =>
    conv => lhs; whnf
    conv => pattern (RawStmt.mapExprsM _ _)
            simp only [RawStmt.mapExprsM, RawLoopSpec.mapM, fnPure_binop,
              (fnPure_other C0 _).2.1, pure, Except.pure, bind, Except.bind]
    conv => pattern (ElabM.lift _ _ _ _); whnf
    simp only [pure_bind]
    conv => lhs; whnf
    simp only [List.reverse_nil]
    rw [bytesLoop]
    conv => pattern (ElabM.lift _ _ _ _); whnf
    conv => lhs; whnf
    dsimp only
    rw [lowerCopyLoop]
    conv => lhs; whnf
    conv => pattern (ElabRec.elabStmtsP _ _ _ _ _); whnf
    dsimp only
    conv => pattern (unfoldKnot _ _ _ _ _); whnf
    conv => pattern (RawStmt.mapExprsM _ _)
            simp only [RawStmt.mapExprsM, RawLoopSpec.mapM, fnPure_binop,
              (fnPure_other C0 _).2.1, pure, Except.pure, bind, Except.bind]
    conv => pattern (ElabM.lift _ _ _ _); whnf
    simp only [pure_bind]
    conv => lhs; whnf
    simp only [List.reverse_nil]
    control_state
    rw [bytesLoopCore]
    conv => pattern (ElabM.lift _ _ _ _); whnf
    conv => lhs; whnf
    control_state
    conv => lhs; whnf
    dsimp only [pure, StateT.pure, Except.pure, sc]
    simp only [Bool.false_eq_true, ↓reduceIte]
    conv => lhs; whnf
    control_state
    conv => pattern (forIn _ _ _); whnf
    dsimp only
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [condNarrow]
    conv => lhs; whnf
    control_state
    conv => lhs; whnf
    conv => pattern (List.forIn'.loop _ _ _ _ _); whnf
    control_state
    conv => pattern (RawStmt.mapExprsM _ _)
            simp only [RawStmt.mapExprsM, RawLoopSpec.mapM, condPure, pure, Except.pure, bind, Except.bind]
    conv => pattern (ElabM.lift _ _ _ _); whnf
    dsimp only
    conv => pattern (ElabRec.hoistStmt _ _ _ _ _); whnf
    dsimp only
    control_state
    conv => pattern (ElabRec.elabStmt1 _ _ _ _ _); whnf
    conv => pattern (ElabRec.loopExpr _ _ _ _ _ _ _ _); whnf
    conv => pattern (hoistWithCallbacks _ _ _ _ _ _ _ _); whnf
    conv => pattern (ElabRec.hoistBinop _ _ _ _ _ _ _); whnf
    conv => pattern (hoistPairWith _ _ _ _ _ _ _); whnf
    rw [captureCond]
    dsimp only
    simp only [RawExpr.hasIncDec, RawExpr.hasIdxLen, RawExpr.hasCast, hasNarrow,
      RawExpr.any, checkedNarrow?, powerDataNeeded]
    control_state
    simp only [Bool.false_or, Bool.false_and, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    control_state
    simp only [show C0.evalOrder.binaryLeftToRight = false from rfl, Bool.false_eq_true, ↓reduceIte]
    conv => pattern (narrowCapture _ _ _ _ _); whnf
    dsimp only
    simp only [List.nil_append, List.isEmpty_nil, ↓reduceIte]
    control_state
    simp only [checkIn]
    rw [check]
    conv => pattern (ElabM.lift _ _ _ _); whnf
    simp only [RawExpr.constRat?, RawExpr.isLit, Bool.false_and, Bool.false_eq_true, ↓reduceIte, pure_bind]
    simp only [bind, Option.bind]
    rw [checkVia, synth]
    simp only [RawExpr.constRat?, RawExpr.isLit, Bool.false_and, Bool.false_eq_true, ↓reduceIte, pure_bind, bind, Option.bind]
    rw [synth]
    conv => pattern (StateT.lift _ _); whnf
    control_state
    conv => pattern (NCtx.lookupTy _ _); whnf
    simp only [LocalTy.toLTy]
    conv => pattern (NCtx.idx _ _ _); whnf
    dsimp only
    simp only [TExpr.toVal?, show (PrimTy.uint == PrimTy.int) = false from rfl,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte, BinOp.accepts, BinOp.ret]
    dsimp only [PrimTy.isNumeric, BinOp.isArith]
    rw [checkSe2, checkSe1]
    dsimp only
    simp only [Bool.false_eq_true, ↓reduceIte, List.reverse_nil, List.isEmpty_nil, Bool.not_true, Bool.and_false]
    simp only [dite_true, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.map_none, Option.getD_none]
    control_state
    rw [hb]
    rfl
    all_goals intros; contradiction
/-- The real supported entry elaborates its generated copy loop and preserves
its exact result name, final locals, fresh counter and memo. -/
theorem supported_entry : ∃ P,
    knotF C0 (unfoldKnot 3) request sc (source (.prim .uint), 0) {} =
      .ok (((P, .name "mv3"), (afterIndex, 4)), {}) := by
  obtain ⟨P1, h1⟩ := supported_length_declaration
  obtain ⟨P2, h2⟩ := supported_allocation
  obtain ⟨P3, h3⟩ := supported_index_declaration
  obtain ⟨P4, h4⟩ := loop_run
  have hb : Solidity.Correctness.Lowering.Sim.CoverageBranch.Runs
      (elabStmtsPWith C0 (fun s => unfoldKnot 3 (.stmt s))
        [.decl (.named "uint") "se1" (some (.num 1)), alloc,
         .decl (.named "uint") "se2" (some (.num 0)), copyLoop])
      sc (source (.prim .uint), 4) {} (P1 ++ (P2 ++ (P3 ++ (P4 ++ [])))) (afterIndex, 4) {} := by
    apply Solidity.Correctness.Lowering.Sim.CoverageBranch.list_run
    exact .cons h1 (.cons h2 (.cons h3 (.cons h4 (.nil _ _))))
  refine ⟨?_, ?_⟩
  case refine_2 =>
    conv => lhs; whnf
    rw [show synth C0 (source (.prim .uint)).toNCtx (.name "input") =
      .ok (.mpath (.ref (.array (.prim .uint))) (.var .here rfl)) from by rw [synth]; rfl]
    conv => pattern (ElabM.lift _ _ _ _); whnf
    dsimp only
    rw [show exprShape C0 (source (.prim .uint)) (.name "input") = [] from by
      rw [exprShape]
      rfl
      all_goals intros; contradiction]
    simp only [List.any_nil, Bool.false_eq_true, if_false]
    dsimp only [freshCapture, get, getThe, set, MonadStateOf.get, MonadStateOf.set, StateT.get, StateT.set,
      liftM, MonadLift.monadLift, MonadLiftT.monadLift, bind, ReaderT.bind, StateT.bind,
      pure, ReaderT.pure, StateT.pure, Except.bind, Except.pure]
    rw [show toString (Var.fresh "se" (0 + 1)) = "se1" from rfl,
      show toString (Var.fresh "se" (0 + 1 + 1)) = "se2" from rfl,
      show toString (Var.fresh "mv" (0 + 1 + 1 + 1)) = "mv3" from rfl]
    rw [supported_element_copy]
    dsimp only
    rw [show (abiTyName [] "" (.ref (.array (.prim .uint))) == some "bytes") = false from by
      rw [abiTyName]
      simp only [show lookupBy ("" ++ "[]#bytes") ([] : List (String × Nat)) = none from rfl]
      rw [abiTyName]
      rfl]
    simp only [Bool.false_eq_true, if_false]
    rw [show rawTyW [] (.ref (.array (.prim .uint))) "" = .array (.named "uint") from by
      rw [rawTyW_eq]
      dsimp only
      rw [rawTyW_eq]
      rfl]
    conv => pattern (ElabRec.elabStmtsP _ _ _ _ _)
            change elabStmtsPWith C0 (fun s => unfoldKnot 3 (.stmt s))
              [.decl (.named "uint") "se1" (some (.num 1)), alloc,
               .decl (.named "uint") "se2" (some (.num 0)), copyLoop]
              sc (source (.prim .uint), 4) {}
    dsimp only [Solidity.Correctness.Lowering.Sim.CoverageBranch.Runs, ReaderT.run, StateT.run] at hb
    rw [hb]
/-- The admitted strict cut also completes the real supported entry. -/
theorem supported_cut_success : ∃ P,
    knotF C0 (ElabV2.cut rank 1 (unfoldKnot 3)) request sc (source (.prim .uint), 0) {} =
      .ok (((P, .name "mv3"), (afterIndex, 4)), {}) := by
  obtain ⟨P, ran⟩ := supported_entry
  exact ⟨P, supported_cut_agreement.symm.trans ran⟩
end Solidity.Examples.ElabTotal.HoistSliceCopyEntry
