import Solidity.Correctness.Lowering.Total.Decode.FullDomain.Concrete
import Solidity.Correctness.Lowering.Sim.Expr.Scope

/-! Scoped overflow composition. Ambient flags alone do not install the typed
overflow guard; explicit regions do. These receipts retain the existing kernel
hypothesis and do not establish full-domain association or either refinement. -/
namespace Solidity.Correctness.Lowering.Total.Decode.FullDomain.Overflow

open RawAddKernel
local instance : FreshNames := names

/-- The same ordinary add elaborates in the branch context of an explicit region. -/
theorem elaborated_top (hk : Solidity.Goals.elabKernelTotal) (u top : Bool)
    (mode : Option OFMode) (n : Nat) (memo : CallMemo) :
    elabStmtP contract statement { funs := [], unchecked := u, overflow := mode, top := top }
      (RawAddKernel.locals, n) memo = .ok ((parts, (RawAddKernel.locals, n)), memo) := by
  cases u
  all_goals
    rw [show elabStmtP contract = elabStmtPWith contract (elabRec contract ()) from
      (hk.1 contract).1.2.2.1]
    conv => lhs; whnf
    simp only [statement, expression, RawStmt.mapExprsM, fnPure_binop, fnPure_other]
    conv => lhs; whnf
    simp only [bytesStmt, RawStmt.mapExprsM, bytesPure_binop, bytesPure_other]
    conv => lhs; whnf
    simp only [RawStmt.exprs, List.map_cons, List.map_nil, List.forIn_cons, List.forIn_nil,
      Bool.false_eq_true, if_false, narrowWholeUse?_other, narrowWholeUse?_name, narrowWholeUse?_binop]
    conv => lhs; whnf
    simp only [narrowPure_binop, narrowPure_other]
    conv => lhs; whnf
    rw [(hk.1 contract).1.2.2.2.2.1]
    unfold hoistStmtWith
    dsimp only
    rw [(hk.1 contract).2.1.2.2.2.1]
    dsimp only [nctx, ctx, get, getThe, liftM, MonadLift.monadLift, MonadLiftT.monadLift,
      MonadStateOf.get, Bind.bind, Pure.pure, ReaderT.bind, StateT.bind, bind,
      ReaderT.pure, StateT.pure, pure, StateT.get, Except.bind, Except.pure]
    have hh (sc : ElabScope) : hoistAssign contract (.name "x")
        (.binop .add (.name "x") (.num 1)) sc (RawAddKernel.locals, n) memo =
        .ok ((([], statement), (RawAddKernel.locals, n)), memo) := hoisted hk sc n memo
    rw [hh]
    dsimp only [Bind.bind, ReaderT.bind, StateT.bind, Except.bind, Pure.pure,
      ReaderT.pure, StateT.pure, Except.pure]
    conv => lhs; whnf
    rw [(hk.1 contract).1.2.2.2.1]
    unfold elabStmt1With
    dsimp only [statement, expression]
    conv => lhs; whnf
    have hp (sc : ElabScope) : narrowPost contract (.name "x")
        (.binop .add (.name "x") (.num 1))
        sc (RawAddKernel.locals, n) memo =
        .ok (([], (RawAddKernel.locals, n)), memo) := rfl
    dsimp only [Bind.bind, ReaderT.bind, StateT.bind, Except.bind]
    rw [hp]
    dsimp only [synthM, nctx, get, getThe, liftM, MonadLift.monadLift, MonadLiftT.monadLift,
      MonadStateOf.get, Bind.bind, Pure.pure, ReaderT.bind, StateT.bind, bind,
      ReaderT.pure, StateT.pure, pure, StateT.get, Except.bind, Except.pure]
    have hs : synth contract (ECtx.toNCtx RawAddKernel.locals) (.name "x") =
        .ok (.val .uint (.simple (.local .here))) := by rw [synth.eq_def]; rfl
    rw [hs]
    dsimp only [ElabM.lift, StateT.lift, Bind.bind, ReaderT.bind, StateT.bind,
      Pure.pure, ReaderT.pure, StateT.pure, Except.bind, Except.pure]
    have hv : check contract (ECtx.toNCtx RawAddKernel.locals) .uint
        (.binop .add (.name "x") (.num 1)) = .ok
        (.binop .add rfl rfl (.simple (.local .here)) (.simple (.lit 1 (by decide)))) := by
      simp only [check, RawExpr.constRat?, checkVia, synth.eq_def]
      rfl
    simp only [checkIn, hv]
    rfl


/-- Actual branch entry restores the complete local frame and keeps the counter
and memo, while the child runs with deployment disabled. -/
theorem branch (hk : Solidity.Goals.elabKernelTotal) (u : Bool)
    (mode : Option OFMode) (n : Nat) (memo : CallMemo) :
    elabBranch contract [statement] { funs := [], unchecked := u, overflow := mode }
      (RawAddKernel.locals, n) memo = .ok ((parts, (RawAddKernel.locals, n)), memo) := by
  unfold elabBranch elabBranchWith elabStmtsPWith
  dsimp only [get, getThe, MonadStateOf.get, Bind.bind, Pure.pure, ReaderT.bind,
    StateT.bind, bind, ReaderT.pure, StateT.pure, pure, StateT.get,
    Except.bind, Except.pure, withReader, withTheReader, MonadWithReaderOf.withReader,
    liftM, MonadLift.monadLift, MonadLiftT.monadLift]
  rw [elaborated_top hk]
  rfl

/-- The production overflow transform, with the direct request's self-frame flags. -/
def guarded (o : OFMode) : SProg contract := parts.flatMap (SStmt.withOF o false)

/-- An explicit outer region installs guards after its actual child branch;
this equation deliberately differs from ambient-mode elaboration. -/
theorem region (hk : Solidity.Goals.elabKernelTotal) (o : OFMode)
    (n : Nat) (memo : CallMemo) :
    elabStmtP contract (.checked o [statement]) { funs := [] }
      (RawAddKernel.locals, n) memo = .ok ((guarded o, (RawAddKernel.locals, n)), memo) := by
  rw [show elabStmtP contract = elabStmtPWith contract (elabRec contract ()) from
    (hk.1 contract).1.2.2.1]
  conv => lhs; whnf
  simp only [RawStmt.mapExprsM]
  conv => lhs; whnf
  rw [(hk.1 contract).1.2.2.2.1]
  rw [Sim.stmt1_checked]
  have hb : (elabRec contract ()).elabBranch = elabBranch contract :=
    (hk.1 contract).2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [hb]
  dsimp only [Bind.bind, Pure.pure, ReaderT.bind, StateT.bind, bind,
    ReaderT.pure, StateT.pure, pure, Except.bind, Except.pure,
    read, readThe, ReaderT.read, MonadReaderOf.read, liftM, MonadLift.monadLift, MonadLiftT.monadLift, withReader, withTheReader, MonadWithReaderOf.withReader]
  rw [branch hk]
  rfl

/-- Actual lowering, explicit guard elaboration and placement succeed for the
refused ignoring region under precisely the existing open kernel hypothesis. -/
theorem ignoring_succeeds (hk : Solidity.Goals.elabKernelTotal) :
    (V2.Fixed.RawModes.request false none [.checked .ignoring [V2.Fixed.RawModes.bump]]).Succeeds := by
  have he : elabStmtsP contract [.checked .ignoring [statement]] { funs := [] }
      (RawAddKernel.locals, 1) {} =
      .ok ((guarded .ignoring, (RawAddKernel.locals, 1)), {}) := by
    rw [show elabStmtsP contract [.checked .ignoring [statement]] = (do
      let P ← elabStmtP contract (.checked .ignoring [statement])
      let Q ← elabStmtsP contract []
      pure (P ++ Q)) from (hk.1 contract).1.2.1 _ []]
    rw [elabStmtsP_nil]
    dsimp only [Bind.bind, ReaderT.bind, StateT.bind, Except.bind]
    rw [region hk]
    rfl
  let r := V2.Fixed.RawModes.request false none [.checked .ignoring [V2.Fixed.RawModes.bump]]
  refine ⟨⟨[.checked .ignoring [V2.Fixed.RawModes.bump]], r.input.before⟩,
    r.input.before, guarded .ignoring, ?_, V2.Fixed.RawModes.lowering_region, he, ?_⟩
  case refine_2 => rfl

/-- The fixed partial selector's refusal is a genuine missing successful request;
there is no decoder-success or frontend-origin assumption in this control. -/
theorem ignoring_coverage_gap (hk : Solidity.Goals.elabKernelTotal) :
    (V2.Fixed.RawModes.request false none [.checked .ignoring [V2.Fixed.RawModes.bump]]).Succeeds ∧
      V2.Fixed.decode (V2.Fixed.RawModes.input false none
        [.checked .ignoring [V2.Fixed.RawModes.bump]]) = none :=
  ⟨ignoring_succeeds hk, V2.Fixed.RawModes.explicit_ignoring⟩

/-- Installing either explicit policy adds a guard to this ordinary addition. -/
theorem guarded_length (o : OFMode) : (guarded o).length = 2 := by cases o <;> rfl

/-- Explicit guarded parts are structurally different from ordinary parts. -/
theorem guarded_ne_parts (o : OFMode) : guarded o ≠ parts := by
  intro h
  have lengths := congrArg List.length h
  rw [guarded_length] at lengths
  cases lengths

/-- This particular fixed selector is not a certificate of unconditional request
coverage. The witness retains an explicit guard absent from the ordinary parts. -/
example (hk : Solidity.Goals.elabKernelTotal) :
    guarded .ignoring ≠ parts ∧
      ¬ (∀ i : V2.ReferenceLocation.Packet.Input,
        (V2.ReferenceLocation.Packet.project i).Succeeds → (V2.Fixed.decode i).isSome = true) := by
  refine ⟨guarded_ne_parts .ignoring, ?_⟩
  intro covered
  obtain ⟨hs, hd⟩ := ignoring_coverage_gap hk
  have h := covered (V2.Fixed.RawModes.input false none
    [.checked .ignoring [V2.Fixed.RawModes.bump]]) hs
  rw [hd] at h
  cases h

namespace Runtime

abbrev frame : Ctx := [.val .uint]

def add : Val contract frame .uint :=
  .binop .add rfl rfl (.simple (.local .here)) (.simple (.lit 1 (by decide)))

def bound : Val contract frame .bool :=
  Checked.cmpU .le rfl rfl (.simple (.local .here))
    (Checked.arU .addW rfl rfl (.simple (.local .here)) (.simple (.lit 1 (by decide))))

def ordinary : Prog contract frame frame := .cons (.assignLocal .here add) .nil

def explicit (o : OFMode) : Prog contract frame frame :=
  .cons (o.guardStmt bound false) ordinary

/-- The programs below are the exact production placements, not a surrogate run. -/
theorem place_ordinary : SProg.chain [.user "x"] frame parts = .ok ⟨frame, ordinary⟩ := rfl

theorem place_explicit (o : OFMode) :
    SProg.chain [.user "x"] frame (guarded o) = .ok ⟨frame, explicit o⟩ := by cases o <;> rfl

/-- The same initial state is used for both modes of operation. -/
def maximum : State contract frame :=
  (State.init contract).push (t := .val .uint) (uintOfNat (2 ^ 256 - 1))

theorem bound_false : bound.evalT maximum = .ok false := rfl

theorem ordinary_reverts : Prog.run maximum ordinary = .error .revert := rfl

theorem ignoring_exhausts : Prog.run maximum (explicit .ignoring) = .error .exhausted := rfl

/-- The ambient-mode receipt exposes the exact placed program and all snapshots. -/
theorem ordinary_pipeline (hk : Solidity.Goals.elabKernelTotal) (u : Bool)
    (mode : Option OFMode) :
    let r := V2.Fixed.RawModes.request u mode [V2.Fixed.RawModes.bump]
    r.pipeline ⟨[V2.Fixed.RawModes.bump], r.input.before⟩ r.input.before
      parts ⟨frame, ordinary⟩ := by
  refine ⟨V2.Fixed.RawModes.lowering u mode, ?_, place_ordinary⟩
  change elabStmtsP contract [statement]
    { funs := [], unchecked := u, overflow := mode } (RawAddKernel.locals, 1) {} =
      .ok ((parts, (RawAddKernel.locals, 1)), {})
  rw [show elabStmtsP contract [statement] = (do
    let P ← elabStmtP contract statement
    let Q ← elabStmtsP contract []
    pure (P ++ Q)) from (hk.1 contract).1.2.1 _ []]
  rw [elabStmtsP_nil]
  dsimp only [Bind.bind, ReaderT.bind, StateT.bind, Except.bind]
  rw [RawAddKernel.elaborated hk]
  rfl

/-- The explicit ignoring receipt retains the guard in its actual placement. -/
theorem ignoring_pipeline (hk : Solidity.Goals.elabKernelTotal) :
    let raw := [.checked .ignoring [V2.Fixed.RawModes.bump]]
    let r := V2.Fixed.RawModes.request false none raw
    r.pipeline ⟨raw, r.input.before⟩ r.input.before
      (guarded .ignoring) ⟨frame, explicit .ignoring⟩ := by
  refine ⟨V2.Fixed.RawModes.lowering_region, ?_, place_explicit .ignoring⟩
  change elabStmtsP contract [.checked .ignoring [statement]] { funs := [] }
    (RawAddKernel.locals, 1) {} = .ok ((guarded .ignoring, (RawAddKernel.locals, 1)), {})
  rw [show elabStmtsP contract [.checked .ignoring [statement]] = (do
    let P ← elabStmtP contract (.checked .ignoring [statement])
    let Q ← elabStmtsP contract []
    pure (P ++ Q)) from (hk.1 contract).1.2.1 _ []]
  rw [elabStmtsP_nil]
  dsimp only [Bind.bind, ReaderT.bind, StateT.bind, Except.bind]
  rw [region hk]
  rfl

/-- The actual two programs cannot share an exact intrinsic execution result. -/
theorem different_outcomes : Prog.run maximum ordinary ≠ Prog.run maximum (explicit .ignoring) := by
  rw [ordinary_reverts, ignoring_exhausts]
  intro h
  cases h

/-- Both successful direct pipelines are retained; changing ambient flags does
not turn an ordinary add into the explicit ignoring-region operation. -/
example (hk : Solidity.Goals.elabKernelTotal) :
    (let r := V2.Fixed.RawModes.request false (some .ignoring) [V2.Fixed.RawModes.bump];
      r.pipeline ⟨[V2.Fixed.RawModes.bump], r.input.before⟩ r.input.before parts ⟨frame, ordinary⟩) ∧
    (let raw := [.checked .ignoring [V2.Fixed.RawModes.bump]];
      let r := V2.Fixed.RawModes.request false none raw;
      r.pipeline ⟨raw, r.input.before⟩ r.input.before (guarded .ignoring) ⟨frame, explicit .ignoring⟩) ∧
    bound.evalT maximum = .ok false ∧
    Prog.run maximum ordinary ≠ Prog.run maximum (explicit .ignoring) :=
  ⟨ordinary_pipeline hk false (some .ignoring), ignoring_pipeline hk, bound_false, different_outcomes⟩

end Runtime

end Solidity.Correctness.Lowering.Total.Decode.FullDomain.Overflow
