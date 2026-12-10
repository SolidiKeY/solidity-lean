import Solidity.Correctness.Lowering.Total.Decode.FullDomain.Concrete
import Solidity.Correctness.Lowering.Sim.Expr.Scope
import Solidity.Correctness.Lowering.Total.Decode.FullDomain.ExpressionRoots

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

namespace Scopes

/-- An incoming mode does not imply that this body installed overflow guards. -/
inductive Decision where
  | install | reuse | conflict
  deriving DecidableEq

def decideRegion (active : Option OFMode) (requested : OFMode) : Decision :=
  match active with
  | none => .install
  | some current => if current == requested then .reuse else .conflict

/-- Interpret the fixed decision using the original branch callback and flags. -/
def regionWith (C : Contract) (rc : ElabRec C) (o : OFMode) (raw : List RawStmt) :
    ElabM (SProg C) := fun sc =>
  match decideRegion sc.overflow o with
  | .reuse => rc.elabBranch raw sc
  | .conflict => (throw "`checked { … }` and `ignoringOverflow { … }` do not nest in each other" :
      ElabM (SProg C)) sc
  | .install => (do
      let P ← withReader (fun (c : ElabScope) => { c with overflow := some o }) (rc.elabBranch raw)
      pure (P.flatMap (SStmt.withOF o (sc.selfFrame || sc.retainFailureData)))) sc

/-- The scope decision agrees with the production region arm for every callback,
raw body, reader scope, local state and memo, including failure. -/
theorem regionWith_exact (C : Contract) (rc : ElabRec C) (o : OFMode) (raw : List RawStmt) :
    elabStmt1With C rc (.checked o raw) = regionWith C rc o raw := by
  rw [Sim.stmt1_checked]
  funext sc st memo
  dsimp only [regionWith, Bind.bind, Pure.pure, ReaderT.bind, StateT.bind, bind,
    ReaderT.pure, StateT.pure, pure, Except.bind, Except.pure,
    read, readThe, ReaderT.read, MonadReaderOf.read, liftM, MonadLift.monadLift,
    MonadLiftT.monadLift, withReader, withTheReader, MonadWithReaderOf.withReader]
  cases h : sc.overflow with
  | none => simp only [decideRegion, h]; rfl
  | some current => cases current <;> cases o <;> simp only [decideRegion, h] <;> rfl

/-- Keep operator spelling, lexical uncheckedness and actual guard installation
separate. This is a scope reading, not an assertion of Source association. -/
structure Context where
  unchecked : Bool
  active : Option OFMode
  installed : Option OFMode
  viaUnchecked : Bool
  panicGuard : Bool
  deriving DecidableEq

/-- A direct root has no implicit installed guard, even with an ambient mode.
Entered callees use the exact unchecked reset from Request.elabScope. -/
def root (r : Request) : Context :=
  ⟨if r.callee.isSome then false else r.input.scope.unchecked, r.input.scope.overflow, none,
    false, (r.callee.map (·.selfFrame) |>.getD r.input.scope.selfFrame) ||
      r.input.scope.retainFailureData⟩

theorem root_scope (r : Request) (o : ProductionOutput) :
    (root r).unchecked = (r.elabScope o).unchecked ∧
    (root r).active = (r.elabScope o).overflow ∧ (root r).installed = none ∧
    (root r).viaUnchecked = false ∧
    (root r).panicGuard = ((r.elabScope o).selfFrame || (r.elabScope o).retainFailureData) := by
  cases h : r.callee <;> simp [root, Request.elabScope, h]

/-- Only a newly entered outer region installs a policy. Reusing an ambient
policy retains the prior installed status; opposite policies are distinguished. -/
def enter (c : Context) (o : OFMode) : Option Context :=
  match decideRegion c.active o with
  | .install => some { c with active := some o, installed := some o }
  | .reuse => some c
  | .conflict => none

/-- Record lexical markers without rewriting any RawExpr. `viaUnchecked` is
separate from ambient uncheckedness; transformed-body correspondence and the
production uncheck pass's checking-region refusal are separate obligations. -/
def edge (c : Context) : V2.BodyEdge → Option Context
  | .unchecked => some { c with unchecked := true, viaUnchecked := true }
  | .checked o => enter c o
  | _ => some c

/-- Fixed positional reader over the exact retained raw bodies. A path refusal
is not an exclusion of its Request from Request.Succeeds. -/
def body (raw : List RawStmt) (c : Context) : List (Nat × V2.BodyEdge) →
    Option (List RawStmt × Context)
  | [] => some (raw, c)
  | (slot, e) :: path => do
      let statement ← raw[slot]?
      let child ← V2.bodyChild e statement
      let next ← edge c e
      body child next path

def read (r : Request) (path : List (Nat × V2.BodyEdge)) :
    Option (List RawStmt × Context) := body r.input.raw (root r) path

/-- Every request, including every successful request, has its exact root read. -/
theorem read_root (r : Request) : read r [] = some (r.input.raw, root r) := rfl

/-- Success never substitutes a different body for the positional carrier. -/
theorem body_original (raw : List RawStmt) (c : Context)
    (path : List (Nat × V2.BodyEdge)) {out : List RawStmt × Context}
    (h : body raw c path = some out) : V2.bodyAt raw path = some out.1 := by
  induction path generalizing raw c with
  | nil => cases h; rfl
  | cons step path ih =>
    rcases step with ⟨slot, e⟩
    simp only [body, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨statement, hs, child, hb, next, he, h⟩ := h
    simpa only [V2.bodyAt, hs, hb, Option.bind_eq_bind, Option.bind_some] using ih child next h

/-- Prefix traversal composes both the raw body and its lexical policy. -/
theorem body_append (raw : List RawStmt) (c : Context)
    (p q : List (Nat × V2.BodyEdge)) :
    body raw c (p ++ q) = (body raw c p).bind (fun x => body x.1 x.2 q) := by
  induction p generalizing raw c with
  | nil => rfl
  | cons step p ih =>
    rcases step with ⟨slot, e⟩
    simp only [List.cons_append, body, Option.bind_eq_bind, Option.bind_assoc]
    congr 1; funext statement
    congr 1; funext child
    congr 1; funext next
    exact ih child next

/-- A valid edge preserves the panic policy, any existing active overflow policy,
and both already-enabled unchecked flags. No Source interpretation is assumed. -/
theorem edge_preserves (c next : Context) (e : V2.BodyEdge)
    (h : edge c e = some next) :
    next.panicGuard = c.panicGuard ∧
    (∀ o, c.active = some o → next.active = some o) ∧
    (c.unchecked = true → next.unchecked = true) ∧
    (c.viaUnchecked = true → next.viaUnchecked = true) := by
  cases e <;> simp only [edge] at h
  all_goals try { cases h; exact ⟨rfl, fun _ h => h, fun h => h, fun h => h⟩ }
  · cases h
    exact ⟨rfl, fun _ h => h, fun _ => rfl, fun _ => rfl⟩
  · rename_i o
    cases ha : c.active with
    | none =>
      simp only [enter, decideRegion, ha] at h
      cases h
      exact ⟨rfl, by simp [ha], fun h => h, fun h => h⟩
    | some current =>
      cases current <;> cases o <;> simp [enter, decideRegion, ha] at h
      all_goals cases h
      all_goals exact ⟨rfl, fun _ h => ha.trans h, fun h => h, fun h => h⟩

/-- The edge laws lift to every successful positional traversal, including
recursive loop bodies. An ambient policy cannot silently become another mode. -/
theorem body_preserves (raw : List RawStmt) (c : Context)
    (path : List (Nat × V2.BodyEdge)) {out : List RawStmt × Context}
    (h : body raw c path = some out) :
    out.2.panicGuard = c.panicGuard ∧
    (∀ o, c.active = some o → out.2.active = some o) ∧
    (c.unchecked = true → out.2.unchecked = true) ∧
    (c.viaUnchecked = true → out.2.viaUnchecked = true) := by
  induction path generalizing raw c with
  | nil => cases h; exact ⟨rfl, fun _ h => h, fun h => h, fun h => h⟩
  | cons step path ih =>
    rcases step with ⟨slot, e⟩
    simp only [body, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨statement, hs, child, hb, next, he, h⟩ := h
    obtain ⟨panic, active, unchecked, via⟩ := edge_preserves c next e he
    obtain ⟨panic', active', unchecked', via'⟩ := ih child next h
    exact ⟨panic'.trans panic, fun o h => active' o (active o h),
      fun h => unchecked' (unchecked h), fun h => via' (via h)⟩

/-- For every Request, successful lexical reads retain the actual root panic
policy and every ambient overflow mode. This does not assert guard execution. -/
example (r : Request) (o : ProductionOutput) (path : List (Nat × V2.BodyEdge))
    {out : List RawStmt × Context} (h : read r path = some out) :
    out.2.panicGuard = ((r.elabScope o).selfFrame || (r.elabScope o).retainFailureData) ∧
    (∀ mode, (r.elabScope o).overflow = some mode → out.2.active = some mode) := by
  obtain ⟨panic, active, _, _⟩ := body_preserves r.input.raw (root r) path h
  obtain ⟨_, scope, _, _, flags⟩ := root_scope r o
  exact ⟨panic.trans flags, fun mode h => active mode (scope.trans h)⟩

/-- Once a mode is active, successful edges reuse it rather than recording
another installation. This also applies to an ambient mode with no installation. -/
theorem edge_installed_of_active (c next : Context) (e : V2.BodyEdge) (mode : OFMode)
    (active : c.active = some mode) (h : edge c e = some next) :
    next.installed = c.installed := by
  cases e <;> simp only [edge] at h
  all_goals try { cases h; rfl }
  rename_i requested
  cases mode <;> cases requested <;> simp [enter, decideRegion, active] at h
  all_goals cases h; rfl

/-- An installation already recorded by the reader agrees with its active mode. -/
def InstalledConsistent (c : Context) : Prop :=
  ∀ mode, c.installed = some mode → c.active = some mode

/-- Each lexical step preserves installation consistency, including a fresh
outer region; opposite nested modes refuse rather than corrupt the record. -/
theorem edge_installed_consistent (c next : Context) (e : V2.BodyEdge)
    (hc : InstalledConsistent c) (h : edge c e = some next) :
    InstalledConsistent next := by
  cases e <;> simp only [edge] at h
  all_goals try { cases h; exact hc }
  rename_i requested
  cases ha : c.active with
  | none =>
    simp only [enter, decideRegion, ha] at h
    cases h
    exact fun _ h => h
  | some current =>
    cases current <;> cases requested <;> simp [enter, decideRegion, ha] at h
    all_goals cases h; exact hc

/-- A successful body path keeps a previously active policy's installation
record and preserves consistency of any installation made along that path. -/
theorem body_installed (raw : List RawStmt) (c : Context)
    (path : List (Nat × V2.BodyEdge)) {out : List RawStmt × Context}
    (h : body raw c path = some out) :
    (∀ mode, c.active = some mode → out.2.installed = c.installed) ∧
    (InstalledConsistent c → InstalledConsistent out.2) := by
  induction path generalizing raw c with
  | nil => cases h; exact ⟨fun _ _ => rfl, fun h => h⟩
  | cons step path ih =>
    rcases step with ⟨slot, e⟩
    simp only [body, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨statement, hs, child, hb, next, he, h⟩ := h
    obtain ⟨record, consistent⟩ := ih child next h
    constructor
    · intro mode active
      have nextActive := (edge_preserves c next e he).2.1 mode active
      exact (record mode nextActive).trans (edge_installed_of_active c next e mode active he)
    · intro hc
      exact consistent (edge_installed_consistent c next e hc he)

/-- Every successful root read has a consistent installation record. An ambient
mode remains inherited, never reclassified as a lexical installation. -/
theorem read_installed (r : Request) (path : List (Nat × V2.BodyEdge))
    {out : List RawStmt × Context} (h : read r path = some out) :
    InstalledConsistent out.2 ∧
    (∀ mode, r.input.scope.overflow = some mode → out.2.installed = none) := by
  obtain ⟨record, consistent⟩ := body_installed r.input.raw (root r) path h
  exact ⟨consistent (by intro mode h; cases h), record⟩

/-- A nonempty installation record is evidence of absent ambient policy,
not evidence that any guard ran or any Source association was established. -/
example (r : Request) (path : List (Nat × V2.BodyEdge))
    {out : List RawStmt × Context} (h : read r path = some out) (mode : OFMode)
    (installed : out.2.installed = some mode) : r.input.scope.overflow = none := by
  cases ambient : r.input.scope.overflow with
  | none => rfl
  | some current =>
    have absent := (read_installed r path h).2 current ambient
    rw [installed] at absent
    cases absent

/-- Even a region below a loop reuses an ambient policy without claiming it
installed the policy. The raw body and unchecked spelling remain untouched. -/
example : read (V2.Fixed.RawModes.request true (some .ignoring)
      [.whileLoop {} (.bool true) [.checked .ignoring [V2.Fixed.RawModes.bump]]])
      [(0, .whileBody), (0, .checked .ignoring)] =
    some ([V2.Fixed.RawModes.bump], ⟨true, some .ignoring, none, false, false⟩) := rfl

/-- Read only scope tags. Success does not validate any raw statement, slot or
body: positional lookup remains an independent, necessary part of the reader. -/
def policy (c : Context) : List V2.BodyEdge → Option Context
  | [] => some c
  | e :: rest => (edge c e).bind fun next => policy next rest

/-- The fixed reader is exactly original-body lookup paired with the scope
fold. Both directions and all failures hold without a Request success premise. -/
theorem body_factor (raw : List RawStmt) (c : Context)
    (path : List (Nat × V2.BodyEdge)) :
    body raw c path = (V2.bodyAt raw path).bind fun b =>
      (policy c (path.map Prod.snd)).map fun next => (b, next) := by
  induction path generalizing raw c with
  | nil => rfl
  | cons step path ih =>
    rcases step with ⟨slot, e⟩
    cases hs : raw[slot]? with
    | none => simp [body, V2.bodyAt, hs]
    | some statement =>
      cases hb : V2.bodyChild e statement with
      | none => simp [body, V2.bodyAt, hs, hb]
      | some child =>
        cases he : edge c e with
        | none =>
          cases ht : V2.bodyAt child path <;>
            simp [body, V2.bodyAt, policy, hs, hb, he, ht]
        | some next => simp [body, V2.bodyAt, policy, hs, hb, he, ih]

/-- Neither independent success may be omitted from an exact body reading. -/
theorem body_eq_some (raw : List RawStmt) (c : Context)
    (path : List (Nat × V2.BodyEdge)) (b : List RawStmt) (next : Context) :
    body raw c path = some (b, next) ↔
      V2.bodyAt raw path = some b ∧ policy c (path.map Prod.snd) = some next := by
  rw [body_factor]
  cases hb : V2.bodyAt raw path <;> cases hp : policy c (path.map Prod.snd) <;>
    simp [Option.bind_eq_bind, Option.map, Prod.mk.injEq]

/-- Refusal has precisely the two independent causes, including their overlap.
This diagnoses the reader; it is not an exclusion of any successful Request. -/
theorem body_eq_none (raw : List RawStmt) (c : Context)
    (path : List (Nat × V2.BodyEdge)) :
    body raw c path = none ↔
      V2.bodyAt raw path = none ∨ policy c (path.map Prod.snd) = none := by
  rw [body_factor]
  cases hb : V2.bodyAt raw path <;> cases hp : policy c (path.map Prod.snd) <;> simp

/-- Exact positional composition for this reader follows from
its two independently stated readings, not from compiler or producer success. -/
example (r : Request) (path : List (Nat × V2.BodyEdge))
    (b : List RawStmt) (next : Context)
    (raw : V2.bodyAt r.input.raw path = some b)
    (scope : policy (root r) (path.map Prod.snd) = some next) :
    read r path = some (b, next) :=
  (body_eq_some r.input.raw (root r) path b next).mpr ⟨raw, scope⟩

example (r : Request) (path : List (Nat × V2.BodyEdge)) :
    read r path = none ↔ V2.bodyAt r.input.raw path = none ∨
      policy (root r) (path.map Prod.snd) = none :=
  body_eq_none r.input.raw (root r) path

/-- Valid raw positions can still conflict with the incoming overflow policy. -/
example : V2.bodyAt [.checked .checking []] [(0, .checked .checking)] = some [] ∧
    policy ⟨false, some .ignoring, none, false, false⟩ [.checked .checking] = none :=
  ⟨rfl, rfl⟩

/-- Conversely a benign policy fold cannot supply a missing raw loop body. -/
example : V2.bodyAt [] [(0, .whileBody)] = none ∧
    policy ⟨false, none, none, false, false⟩ [.whileBody] =
      some ⟨false, none, none, false, false⟩ := ⟨rfl, rfl⟩

/-- Explicit installation and ambient reuse remain observably different data. -/
example : enter ⟨false, none, none, false, false⟩ .ignoring =
      some ⟨false, some .ignoring, some .ignoring, false, false⟩ ∧
    enter ⟨false, some .ignoring, none, false, false⟩ .ignoring =
      some ⟨false, some .ignoring, none, false, false⟩ ∧
    enter ⟨false, some .checking, none, false, false⟩ .ignoring = none := by decide

/-- Nested unchecked/region positions preserve the raw ordinary add. -/
example : read (V2.Fixed.RawModes.request false none
      [.checked .ignoring [.unchecked [V2.Fixed.RawModes.bump]]])
      [(0, .checked .ignoring), (0, .unchecked)] =
    some ([V2.Fixed.RawModes.bump], ⟨true, some .ignoring, some .ignoring, true, false⟩) := rfl

/-- The selected root policy uses the actual callee/caller flags, for every
request and every output, without assuming pipeline success. -/
example (r : Request) (o : ProductionOutput) :
    ∃ c, read r [] = some (r.input.raw, c) ∧
      c.unchecked = (r.elabScope o).unchecked ∧ c.active = (r.elabScope o).overflow ∧
      c.installed = none ∧ c.viaUnchecked = false ∧
      c.panicGuard = ((r.elabScope o).selfFrame || (r.elabScope o).retainFailureData) :=
  ⟨root r, read_root r, root_scope r o⟩

example (r : Request) (p q : List (Nat × V2.BodyEdge)) :
    read r (p ++ q) = (read r p).bind (fun x => body x.1 x.2 q) :=
  body_append r.input.raw (root r) p q

example (r : Request) (p : List (Nat × V2.BodyEdge))
    {out : List RawStmt × Context} (h : read r p = some out) :
    V2.bodyAt r.input.raw p = some out.1 := body_original r.input.raw (root r) p h

/-- The opposite policy fails before invoking a branch callback. -/
example (C : Contract) (rc : ElabRec C) (raw : List RawStmt) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) (h : sc.overflow = some .ignoring) :
    elabStmt1With C rc (.checked .checking raw) sc st memo =
      .error "`checked { … }` and `ignoringOverflow { … }` do not nest in each other" := by
  rw [regionWith_exact]
  simp only [regionWith, decideRegion, h]
  rfl

/-- Loop nesting does not change policy installation or rewrite the raw add. -/
example : read (V2.Fixed.RawModes.request true none
      [.whileLoop {} (.bool true) [.checked .ignoring [V2.Fixed.RawModes.bump]]])
      [(0, .whileBody), (0, .checked .ignoring)] =
    some ([V2.Fixed.RawModes.bump], ⟨true, some .ignoring, some .ignoring, false, false⟩) := rfl

end Scopes



namespace Expressions

/-- Original syntax coordinates, including the supplementary typed-send root.
These are not positions in an unchecked rewrite: constant folding can change
that tree. Scope reading does not supply the local frame at a nested body. -/
structure Site where
  body : List (Nat × V2.BodyEdge)
  statement : Nat
  root : ExpressionRoots.Root
  operands : List Nat

/-- Pair the selected original expression with its actual lexical policy.
No Source inference, operand evaluation or rewrite is performed here. Loop
specification roots are included; their lexical context does not imply that
production rewrites them or installs guards on them. -/
def read (r : Request) (site : Site) : Option (RawExpr × Scopes.Context) := do
  let (raw, scope) ← Scopes.read r site.body
  let statement ← raw[site.statement]?
  let root ← ExpressionRoots.rootAt statement site.root
  let expression ← ExpressionRoots.lookup root site.operands
  pure (expression, scope)

/-- Exact success, including every intermediate original carrier. In particular,
a failed body, statement, root or operand lookup cannot be replaced by data
from a different input. This is a reader law, not a Request admission premise. -/
theorem read_eq_some (r : Request) (site : Site) (expression : RawExpr)
    (scope : Scopes.Context) :
    read r site = some (expression, scope) ↔
      ∃ raw statement root, Scopes.read r site.body = some (raw, scope) ∧
        raw[site.statement]? = some statement ∧
        ExpressionRoots.rootAt statement site.root = some root ∧
        ExpressionRoots.lookup root site.operands = some expression := by
  simp only [read, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨raw, context⟩, hb, statement, hs, root, hr, value, hv, he, hc⟩
    subst value
    change context = scope at hc
    subst context
    exact ⟨raw, statement, root, hb, hs, hr, hv⟩
  · rintro ⟨raw, statement, root, hb, hs, hr, hv⟩
    exact ⟨(raw, scope), hb, statement, hs, root, hr, expression, hv, rfl, rfl⟩

/-- Every structural occurrence of every direct field of a selected statement
has a reading. The premise identifies a body whose policy fold succeeded; this
is syntactic coverage, not full successful-Request or Source coverage. -/
theorem occurrence_coverage (r : Request) (path : List (Nat × V2.BodyEdge))
    (raw : List RawStmt) (scope : Scopes.Context) (index : Nat)
    (statement : RawStmt) (expression : RawExpr)
    (hb : Scopes.read r path = some (raw, scope))
    (hs : raw[index]? = some statement)
    (he : ∃ root ∈ ExpressionRoots.direct statement,
      ExpressionRoots.Occurs expression root) :
    ∃ root operands, read r ⟨path, index, root, operands⟩ = some (expression, scope) := by
  obtain ⟨root, _, carrier, hr, operands, _, hp⟩ :=
    (ExpressionRoots.direct_occurrence_coverage statement expression).mp he
  exact ⟨root, operands, (read_eq_some _ _ _ _).mpr
    ⟨raw, statement, carrier, hb, hs, hr, hp⟩⟩

/-- A typed-send destination uses its own coordinate, without shifting the
legacy receiver/value indices. -/
example (r : Request) (raw : List RawStmt) (scope : Scopes.Context)
    (path : List (Nat × V2.BodyEdge)) (index : Nat) (t : RawTy)
    (destination receiver amount : RawExpr) (full : Bool)
    (hb : Scopes.read r path = some (raw, scope))
    (hs : raw[index]? = some (.send (some t) destination receiver amount full)) :
    read r ⟨path, index, .typedSendDestination, []⟩ = some (destination, scope) :=
  (read_eq_some _ _ _ _).mpr ⟨raw, _, destination, hb, hs, rfl, rfl⟩

/-- Structural coverage reaches the original add below a loop and an explicit
ignoring region, retaining installation provenance without evaluating the add. -/
example : ∃ root operands,
    read (V2.Fixed.RawModes.request false none
      [.whileLoop {} (.bool true) [.checked .ignoring [V2.Fixed.RawModes.bump]]])
      ⟨[(0, .whileBody), (0, .checked .ignoring)], 0, root, operands⟩ =
        some (RawAddKernel.expression, ⟨false, some .ignoring, some .ignoring, false, false⟩) := by
  apply occurrence_coverage _ _ [V2.Fixed.RawModes.bump] _ 0
    V2.Fixed.RawModes.bump RawAddKernel.expression rfl rfl
  exact ⟨RawAddKernel.expression, List.mem_cons_of_mem _ (List.mem_cons_self ..), .here⟩

end Expressions

namespace MetadataExpressions

/-- Read original retained metadata, including recorded-contract owners. This
is syntax provenance only: no executing frame or overflow policy is inferred. -/
def expression (r : Request) (owner : V2.Metadata.ExpressionOwner)
    (operands : List Nat) : Option RawExpr :=
  (V2.Metadata.expression r owner).bind (fun root => ExpressionRoots.lookup root operands)

/-- Nested declaration/modifier bodies retain their positional owner. A recorded
contract body is not identified with the frame's intrinsic thunk by this lookup. -/
def bodyExpression (r : Request) (owner : V2.Metadata.BodyOwner)
    (path : List (Nat × V2.BodyEdge)) (index : Nat)
    (root : ExpressionRoots.Root) (operands : List Nat) : Option RawExpr := do
  let raw ← V2.Metadata.body r owner
  let nested ← V2.bodyAt raw path
  let statement ← nested[index]?
  let carrier ← ExpressionRoots.rootAt statement root
  ExpressionRoots.lookup carrier operands

theorem expression_eq_some (r : Request) (owner : V2.Metadata.ExpressionOwner)
    (operands : List Nat) (out : RawExpr) :
    expression r owner operands = some out ↔ ∃ root,
      V2.Metadata.expression r owner = some root ∧
      ExpressionRoots.lookup root operands = some out := Option.bind_eq_some_iff

theorem bodyExpression_eq_some (r : Request) (owner : V2.Metadata.BodyOwner)
    (path : List (Nat × V2.BodyEdge)) (index : Nat)
    (root : ExpressionRoots.Root) (operands : List Nat) (out : RawExpr) :
    bodyExpression r owner path index root operands = some out ↔
      ∃ raw nested statement carrier, V2.Metadata.body r owner = some raw ∧
        V2.bodyAt raw path = some nested ∧ nested[index]? = some statement ∧
        ExpressionRoots.rootAt statement root = some carrier ∧
        ExpressionRoots.lookup carrier operands = some out := by
  simp only [bodyExpression, Option.bind_eq_bind, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨raw, hr, nested, hn, statement, hs, carrier, hc, ho⟩
    exact ⟨raw, nested, statement, carrier, hr, hn, hs, hc, ho⟩
  · rintro ⟨raw, nested, statement, carrier, hr, hn, hs, hc, ho⟩
    exact ⟨raw, hr, nested, hn, statement, hs, carrier, hc, ho⟩

/-- Exact structural coverage for every retained expression owner, without a
producer-success premise or a selection among different Source readings. -/
theorem expression_occurs (r : Request) (owner : V2.Metadata.ExpressionOwner)
    (out : RawExpr) :
    (∃ root, V2.Metadata.expression r owner = some root ∧
      ExpressionRoots.Occurs out root) ↔ ∃ operands, expression r owner operands = some out := by
  constructor
  · rintro ⟨root, hr, ho⟩
    obtain ⟨operands, hp⟩ := (ExpressionRoots.occurs_iff_lookup out root).mp ho
    exact ⟨operands, (expression_eq_some _ _ _ _).mpr ⟨root, hr, hp⟩⟩
  · rintro ⟨operands, hp⟩
    obtain ⟨root, hr, ho⟩ := (expression_eq_some _ _ _ _).mp hp
    exact ⟨root, hr, (ExpressionRoots.occurs_iff_lookup out root).mpr ⟨operands, ho⟩⟩

/-- This covers direct fields and their operands in each selected original body;
it does not establish Source association or semantic coverage of recursive calls. -/
theorem body_occurs (r : Request) (owner : V2.Metadata.BodyOwner)
    (raw nested : List RawStmt) (path : List (Nat × V2.BodyEdge)) (index : Nat)
    (statement : RawStmt) (out : RawExpr)
    (hr : V2.Metadata.body r owner = some raw) (hn : V2.bodyAt raw path = some nested)
    (hs : nested[index]? = some statement)
    (ho : ∃ carrier ∈ ExpressionRoots.direct statement, ExpressionRoots.Occurs out carrier) :
    ∃ root operands, bodyExpression r owner path index root operands = some out := by
  obtain ⟨root, _, carrier, hc, operands, _, hp⟩ :=
    (ExpressionRoots.direct_occurrence_coverage statement out).mp ho
  exact ⟨root, operands, (bodyExpression_eq_some _ _ _ _ _ _ _).mpr
    ⟨raw, nested, statement, carrier, hr, hn, hs, hc, hp⟩⟩

/-- An initializer's nested call operand is read under its retained owner. -/
example (r : Request) (owner : V2.Metadata.ExpressionOwner) (callee : String) (argument : RawExpr)
    (h : V2.Metadata.expression r owner = some (.call callee [argument])) :
    ∃ operands, expression r owner operands = some argument := by
  apply (expression_occurs r owner argument).mp
  exact ⟨_, h, .part (by simp [RawExpr.parts]) .here⟩

/-- Nested metadata loops include typed-send destinations omitted by exprs. -/
example (r : Request) (owner : V2.Metadata.BodyOwner) (t : RawTy)
    (destination receiver amount : RawExpr) (full : Bool)
    (h : V2.Metadata.body r owner = some
      [.whileLoop {} (.bool true) [.send (some t) destination receiver amount full]]) :
    ∃ root operands, bodyExpression r owner [(0, .whileBody)] 0 root operands =
      some destination := by
  apply body_occurs _ _ _ _ _ _ _ _ h rfl rfl
  exact ⟨destination, by simp [ExpressionRoots.direct], .here⟩

end MetadataExpressions

namespace UncheckedControl

/-- The actual raw rewrite is separate from changing the ambient reader flag. -/
def expression : RawExpr := .binop .addW (.name "x") (.num 1)
def statement : RawStmt := .assign (.name "x") expression

def parts : SProg contract :=
  [.of (ECtx.toNCtx RawAddKernel.locals) (.assignLocal .here
    (.binop .addW rfl rfl (.simple (.local .here)) (.simple (.lit 1 (by decide)))))]

theorem rewrite_bump : uncheckStmts [RawAddKernel.statement] = .ok [statement] := by
  simp only [RawAddKernel.statement, RawAddKernel.expression, uncheckStmts.eq_def, RawStmt.mapExprsM]
  rfl

private theorem hoisted (hk : Solidity.Goals.elabKernelTotal)
    (sc : ElabScope) (n : Nat) (memo : CallMemo) :
    hoistAssign contract (.name "x") expression sc (RawAddKernel.locals, n) memo =
      .ok ((([], statement), (RawAddKernel.locals, n)), memo) := by
  have hn : hoist contract (.name "x") = pure ([], .name "x") := by
    rw [show hoist contract = hoistWith contract (elabRec contract ()) from
      (hk.1 contract).1.2.2.2.2.2]
    exact Sim.hoist_name contract _ "x"
  have hv : hoist contract (.num 1) = pure ([], .num 1) := by
    rw [show hoist contract = hoistWith contract (elabRec contract ()) from
      (hk.1 contract).1.2.2.2.2.2]
    exact Sim.hoist_num contract _ 1
  have ht : hoistTopWith contract (hoist contract) expression = pure ([], expression) := by
    have ht' : hoistTopWith contract (hoist contract) expression =
        hoistBinopWith contract (hoist contract) .addW (.name "x") (.num 1) := by
      funext sc st memo
      rfl
    rw [ht']
    unfold hoistBinopWith hoistPairWith
    simp only [contract, hn, hv]
    funext sc st memo
    conv => lhs; whnf
    simp only [powerDataNeeded, captureBefore, hasNarrow, checkedNarrow?,
      RawExpr.hasIncDec, RawExpr.hasIdxLen, RawExpr.hasCast, RawExpr.any,
      List.any_cons, List.any_nil, Option.isSome_none, pure_bind,
      Bool.and_false, Bool.or_false, Bool.false_or, Bool.false_and, Bool.false_eq_true, if_false]
    rfl
  unfold hoistAssign hoistAssignWith
  run_tac do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let type ← Lean.Meta.deltaExpand (← goal.getType)
      (fun name => name.toString.endsWith ".hoistAssignPartsWith")
    let type ← Lean.Meta.deltaExpand type
      (fun name => name.toString.endsWith ".hoistAssignPartsWith.shape")
    Lean.Elab.Tactic.replaceMainGoal [← goal.replaceTargetDefEq type]
  simp only [ht, pure_bind, hn, RawExpr.hasIncDec, RawExpr.any,
    Bool.false_eq_true, if_false, if_true, Bool.or_false, List.nil_append, List.append_nil]
  dsimp only [Bind.bind, Pure.pure, nctx, get, getThe, liftM, MonadLift.monadLift, MonadLiftT.monadLift,
    MonadStateOf.get, ReaderT.bind, StateT.bind, bind, ReaderT.pure, StateT.pure,
    pure, StateT.get, Except.bind, Except.pure]
  rw [synth.eq_def]
  rfl

private theorem elaborated_top (hk : Solidity.Goals.elabKernelTotal) (u top : Bool)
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
        (.binop .addW (.name "x") (.num 1)) sc (RawAddKernel.locals, n) memo =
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
        (.binop .addW (.name "x") (.num 1))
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
        (.binop .addW (.name "x") (.num 1)) = .ok
        (.binop .addW rfl rfl (.simple (.local .here)) (.simple (.lit 1 (by decide)))) := by
      simp only [check, RawExpr.constRat?, checkVia, synth.eq_def]
      rfl
    simp only [checkIn, hv]
    rfl


private theorem branch (hk : Solidity.Goals.elabKernelTotal) (u : Bool)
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

/-- The explicit raw region runs the production rewrite and then the actual
branch. Locals, counter and memo are retained under the existing kernel premise. -/
theorem region (hk : Solidity.Goals.elabKernelTotal) (n : Nat) (memo : CallMemo) :
    elabStmtP contract (.unchecked [RawAddKernel.statement]) { funs := [] }
      (RawAddKernel.locals, n) memo = .ok ((parts, (RawAddKernel.locals, n)), memo) := by
  rw [show elabStmtP contract = elabStmtPWith contract (elabRec contract ()) from
    (hk.1 contract).1.2.2.1]
  conv => lhs; whnf
  simp only [RawStmt.mapExprsM]
  conv => lhs; whnf
  rw [(hk.1 contract).1.2.2.2.1]
  rw [Sim.stmt1_unchecked, rewrite_bump]
  have hb : (elabRec contract ()).elabBranch = elabBranch contract :=
    (hk.1 contract).2.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [hb]
  dsimp only [ElabM.lift, StateT.lift, Bind.bind, Pure.pure, ReaderT.bind, StateT.bind,
    bind, ReaderT.pure, StateT.pure, pure, Except.bind, Except.pure,
    withReader, withTheReader, MonadWithReaderOf.withReader]
  rw [branch hk]
  rfl

def program : Prog contract Runtime.frame Runtime.frame :=
  .cons (.assignLocal .here
    (.binop .addW rfl rfl (.simple (.local .here)) (.simple (.lit 1 (by decide))))) .nil

theorem placed : SProg.chain [.user "x"] Runtime.frame parts =
    .ok ⟨Runtime.frame, program⟩ := rfl

/-- Exact ordinary production pipeline for explicit unchecked syntax. No
frontend-origin, decoder-success or annotation-interface premise is added. -/
theorem pipeline (hk : Solidity.Goals.elabKernelTotal) :
    let raw := [.unchecked [V2.Fixed.RawModes.bump]]
    let r := V2.Fixed.RawModes.request false none raw
    r.pipeline ⟨raw, r.input.before⟩ r.input.before parts ⟨Runtime.frame, program⟩ := by
  refine ⟨?_, ?_, placed⟩
  · simp only [Request.success, SuccessfulProductionRun, V2.Fixed.RawModes.request, lowerLoops,
      lowerList.eq_def, lowerStmt.eq_def, V2.Fixed.RawModes.bump]
    rfl
  · change elabStmtsP contract [.unchecked [RawAddKernel.statement]] { funs := [] }
      (RawAddKernel.locals, 1) {} = .ok ((parts, (RawAddKernel.locals, 1)), {})
    rw [show elabStmtsP contract [.unchecked [RawAddKernel.statement]] = (do
      let P ← elabStmtP contract (.unchecked [RawAddKernel.statement])
      let Q ← elabStmtsP contract []
      pure (P ++ Q)) from (hk.1 contract).1.2.1 _ []]
    rw [elabStmtsP_nil]
    dsimp only [Bind.bind, ReaderT.bind, StateT.bind, Except.bind]
    rw [region hk]
    rfl

/-- At the identical maximum-uint initial state, actual placement wraps to zero
and preserves every other state field. This is an intrinsic execution equation. -/
theorem wraps : Prog.run Runtime.maximum program =
    .ok ⟨{ Runtime.maximum with env := (uintOfNat 0, ()) }, List.prefix_refl _⟩ := rfl

/-- Ambient uncheckedness alone still reverts; explicit unchecked syntax wraps.
The comparison uses exact production pipelines and the same initial state. -/
example (hk : Solidity.Goals.elabKernelTotal) :
    (let r := V2.Fixed.RawModes.request true none [V2.Fixed.RawModes.bump];
      r.pipeline ⟨[V2.Fixed.RawModes.bump], r.input.before⟩ r.input.before
        RawAddKernel.parts ⟨Runtime.frame, Runtime.ordinary⟩) ∧
    (let raw := [.unchecked [V2.Fixed.RawModes.bump]];
      let r := V2.Fixed.RawModes.request false none raw;
      r.pipeline ⟨raw, r.input.before⟩ r.input.before parts ⟨Runtime.frame, program⟩) ∧
    Prog.run Runtime.maximum Runtime.ordinary ≠ Prog.run Runtime.maximum program := by
  refine ⟨Runtime.ordinary_pipeline hk true none, pipeline hk, ?_⟩
  rw [Runtime.ordinary_reverts, wraps]
  intro h
  cases h

end UncheckedControl

namespace FrozenFrames

open SuccessfulExpr.Capture

private theorem scalar (original : LocalTy) (ty : Source.STy)
    (decoded : Decode.localTy original = some ty) : ScalarBinding original ty := by
  unfold Decode.localTy at decoded
  split at decoded
  next p =>
    cases decoded
    cases p with
    | bool => exact .ofKind .boolean [] rfl
    | uint => exact .ofKind (.integer Source.IntTy.u256) [] rfl
    | int => exact .ofKind (.integer { Source.IntTy.u256 with signed := true }) [] rfl
  next => cases decoded

/-- Frozen primitive-frame successes construct the retained correspondence;
it is not an extra input premise. This asserts nothing about new marker branches. -/
theorem retained (original : ECtx) (L : List (String × Source.STy))
    (decoded : Decode.locals original = some L) : RetainedContext original L := by
  induction original generalizing L with
  | nil => cases decoded; exact .nil
  | cons entry rest ih =>
    rcases entry with ⟨name, ty⟩
    simp only [Decode.locals, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at decoded
    obtain ⟨source, hs, tail, ht, out⟩ := decoded
    cases out
    exact .cons name (.existing (.scalar (scalar ty source hs))) (ih tail ht)

/-- The actual selected table and its preserved located reading share the
constructed correspondence, including order and shadowing. No Source choice
is made beyond the already frozen successful reading. -/
theorem located (refs : FunctionTypeDecode.Refs) (E : Source.Env) (scope : Option String)
    (i : V2.ReferenceLocation.Packet.Input) (owner : V2.LocalOwner)
    (original : ECtx) (L : List (String × Source.STy))
    (table : V2.localTable i.base.request owner = some original)
    (decoded : Decode.locals original = some L) :
    V2.LocatedFrames.locals refs E scope i owner = some L ∧ RetainedContext original L := by
  refine ⟨V2.LocatedFrames.locals_frozen refs E scope i owner L ?_, retained original L decoded⟩
  exact V2.MarkedFrames.locals_frozen refs E scope i.base owner L
    (V2.FrameReading.locals_frozen refs E scope i.base owner original L table decoded)

/-- Repeated names keep both original slots; correspondence does not collapse them. -/
example (refs : FunctionTypeDecode.Refs) (E : Source.Env) (scope : Option String)
    (i : V2.ReferenceLocation.Packet.Input) (owner : V2.LocalOwner)
    (table : V2.localTable i.base.request owner =
      some [("x", .val .bool), ("x", .val .uint)]) :
    V2.LocatedFrames.locals refs E scope i owner =
      some [("x", .bool), ("x", .int Source.IntTy.u256)] ∧
    RetainedContext [("x", .val .bool), ("x", .val .uint)]
      [("x", .bool), ("x", .int Source.IntTy.u256)] :=
  located refs E scope i owner _ _ table rfl

end FrozenFrames

namespace OriginalTypeProjection

open FunctionTypeDecode V2

mutual
/-- Project the independent original tree into the existing mutability packet.
Only explicit internal-keyword spelling is discarded; this is not a Source choice. -/
def project : Part Ann → Part V2.Mutability
  | .elem e => .elem e
  | .named n => .named n
  | .located b l => .located b l
  | .fn ext a ps rs => .fn ext a.mutability (projectParts ps) (projectParts rs)
def projectParts : Parts Ann → Parts V2.Mutability
  | .nil => .nil
  | .cons t ts => .cons (project t) (projectParts ts)
end

mutual
theorem erase (t : Part Ann) : (project t).erase = t.erase := by
  cases t with
  | elem e => rfl
  | named n => rfl
  | located b l => rfl
  | fn ext a ps rs => simp [project, Part.erase, eraseParts ps, eraseParts rs]
theorem eraseParts (ts : Parts Ann) : (projectParts ts).erase = ts.erase := by
  cases ts with
  | nil => rfl
  | cons t ts => simp [projectParts, Parts.erase, erase t, eraseParts ts]
end

mutual
theorem stream (t : Part Ann) :
    partAnnotations (project t) = (partAnnotations t).map Ann.mutability := by
  cases t with
  | elem e => rfl
  | named n => rfl
  | located b l => rfl
  | fn ext a ps rs => simp [project, partAnnotations, streamParts ps, streamParts rs]
theorem streamParts (ts : Parts Ann) :
    partsAnnotations (projectParts ts) = (partsAnnotations ts).map Ann.mutability := by
  cases ts with
  | nil => rfl
  | cons t ts => simp [projectParts, partsAnnotations, stream t, streamParts ts]
end

mutual
/-- All nested original semantic types survive projection and canonical spelling. -/
theorem sty (ρ : RefTys) (t : Part Ann) :
    (TypeReading.annotate (project t)).sty ρ = t.sty ρ := by
  cases t with
  | elem e => rfl
  | named n => rfl
  | located b l => rfl
  | fn ext a ps rs => simp [project, TypeReading.annotate, Part.sty, stys ρ ps, stys ρ rs]
theorem stys (ρ : RefTys) (ts : Parts Ann) :
    (TypeReading.annotateParts (projectParts ts)).stys ρ = ts.stys ρ := by
  cases ts with
  | nil => rfl
  | cons t ts => simp [projectParts, TypeReading.annotateParts, Parts.stys, sty ρ t, stys ρ ts]
end

theorem location (t : Part Ann) :
    (TypeReading.annotate (project t)).loc = t.loc := by cases t <;> rfl

/-- Exact recovery from an independently projected stream and the actual retained
marker. The parsing equation is a component law, not a Request admission filter. -/
theorem readAnnotated_iff (text : String) (original : Part Ann) :
    readAnnotated text ((partAnnotations original).map Ann.mutability) = some (project original) ↔
      readSig text = some original.erase := by
  rw [readAnnotated_eq_some, erase, stream]
  simp

/-- Independent type-tree attachment at an actual Request occurrence. No decoder
output occurs in this relation; whole-program association and coverage remain open. -/
def Projected (i : Input WithMetadata.Occurrence) (site : WithMetadata.Occurrence)
    (original : Part Ann) : Prop := ∃ e,
  i.entries.filter (fun e => decide (e.site = site)) = [e] ∧
  WithMetadata.marker i.request site = some e.retainedText ∧
  readSig e.retainedText = some original.erase ∧
  e.annotations = (partAnnotations original).map Ann.mutability

theorem readAt_iff (i : Input WithMetadata.Occurrence) (site : WithMetadata.Occurrence)
    (original : Part Ann) :
    WithMetadata.readAt i site = some (project original) ↔ Projected i site original := by
  constructor
  · intro h
    obtain ⟨e, he, hm, hs, ha⟩ := (WithMetadata.readAt_eq_some i site _).mp h
    exact ⟨e, he, hm, by simpa only [erase] using hs, by simpa only [stream] using ha.symm⟩
  · rintro ⟨e, he, hm, hs, ha⟩
    apply (WithMetadata.readAt_eq_some i site _).mpr
    exact ⟨e, he, hm, by simpa only [erase] using hs, by simpa only [stream] using ha.symm⟩

/-- The selected packet spelling denotes the independently supplied original type.
Reference typing/spelling hypotheses are the existing component interfaces; this
neither manufactures a Source program nor asserts full successful-domain coverage. -/
theorem read_original_type {E : Source.Env} {scope : Option String} {refs : Refs} {ρ : RefTys}
    (typed : RefsTyped E scope refs ρ) (i : Input WithMetadata.Occurrence)
    (site : WithMetadata.Occurrence) (original : Part Ann) (spelling : Source.Syn .typeName)
    (τ : Source.STy) (hp : Projected i site original)
    (hs : (TypeReading.annotate (project original)).typeName refs = some spelling)
    (ht : original.sty ρ = some τ) :
    TypeReading.read refs i site = some (project original, spelling) ∧
      spelling.tys E scope (original.loc.getD .memory) = some [τ] := by
  have hr := (TypeReading.read_eq_some refs i site (project original) spelling).mpr
    ⟨(readAt_iff i site original).mpr hp, hs⟩
  refine ⟨hr, ?_⟩
  simpa only [location] using TypeReading.read_tys typed i site (project original) spelling τ hr
    (by simpa only [sty] using ht)

/-- Semantic preservation does not assert recovery of explicit keyword spelling. -/
example : TypeReading.annotate (project (.fn false ⟨some .pure, true⟩ .nil .nil)) ≠
    Part.fn false ⟨some .pure, true⟩ .nil .nil := by decide

private def independentNested : Part Ann :=
  .fn false ⟨some .view, true⟩ (.cons (.fn true ⟨some .pure, false⟩ .nil .nil) .nil)
    (.cons (.fn false ⟨some .payable, true⟩ .nil .nil) .nil)

private def independentRequest : Request :=
  { FunctionMutability.request .pure with
    contract := { vars := [], widths := [("#" ++ independentNested.spell, 0)] } }

/-- Actual metadata packet extraction retains different nested parameter/return
mutabilities on a successful empty Request. This checks a type component, not
whole-Source association or frontend provenance of the supplied original tree. -/
example {E : Source.Env} {scope : Option String} {refs : Refs} {ρ : RefTys}
    (typed : RefsTyped E scope refs ρ) :
    let original := independentNested
    let site : WithMetadata.Occurrence := .inr (.widths (.contract .root) 0 "")
    let i : Input WithMetadata.Occurrence := ⟨independentRequest,
      [⟨site, original.spell, (partAnnotations original).map Ann.mutability⟩]⟩
    i.request.Succeeds ∧ ∃ spelling,
      TypeReading.read refs i site = some (project original, spelling) ∧
      spelling.tys E scope .memory = some
        [.fn false [.fn true [] [] (some .pure)] [.fn false [] [] (some .payable)]
          (some .view)] := by
  dsimp only
  refine ⟨⟨_, _, _, _, AnnotationInputProposal.empty_caller_pipeline independentRequest rfl rfl⟩, ?_⟩
  have recovered := (readAnnotated_iff independentNested.spell independentNested).mpr
    (FunctionTypeRoundTrip.readSig_roundtrip (by decide : independentNested.Canon))
  let site : WithMetadata.Occurrence := .inr (.widths (.contract .root) 0 "")
  let entry : Entry WithMetadata.Occurrence :=
    ⟨site, independentNested.spell, (partAnnotations independentNested).map Ann.mutability⟩
  let i : Input WithMetadata.Occurrence := ⟨independentRequest, [entry]⟩
  have attached := (attachment_exact entry (project independentNested)).mp recovered
  have hp : Projected i site independentNested := (readAt_iff i site _).mp
    ((WithMetadata.readAt_eq_some i site _).mpr ⟨entry, ?_, ?_, attached⟩)
  · exact ⟨_, read_original_type typed i site independentNested _ _ hp rfl rfl⟩
  · simp [i, entry, site]
  · simp only [i, entry, site, WithMetadata.marker, Metadata.marker, Metadata.widths,
      Metadata.contract, independentRequest, Option.bind_eq_bind, Option.bind_some,
      Option.map_some, List.getElem?_cons_zero]
    exact FunctionTypeRoundTrip.fnRow?_marker ""
      (FunctionTypeParserLaws.fnTy?_fnTyStr _ _ false) 0 []

end OriginalTypeProjection

namespace SourceLocationProjection
open V2 ReferenceLocation

/-- Location annotations come from the independent Source frame, preserving indices
across primitive slots with no location. This does not assert frame association. -/
def locations (base : V2.Input WithMetadata.Occurrence)
    (a : LoopExhaustionReference.Program) : List Packet.Entry :=
  a.before.zipIdx.filterMap fun (ty, index) =>
    ty.loc?.map fun loc => ⟨FrameReading.owner base.request, index, loc⟩

def input (base : V2.Input WithMetadata.Occurrence)
    (a : LoopExhaustionReference.Program) : Packet.Input := ⟨base, locations base a⟩

/-- Exact independent Source-slot provenance for arbitrary frame lengths. -/
theorem mem_locations (base : V2.Input WithMetadata.Occurrence)
    (a : LoopExhaustionReference.Program) (e : Packet.Entry) :
    e ∈ locations base a ↔ e.owner = FrameReading.owner base.request ∧
      ∃ ty, a.before[e.index]? = some ty ∧ ty.loc? = some e.location := by
  constructor
  · intro h
    obtain ⟨⟨ty, index⟩, hi, he⟩ := List.mem_filterMap.mp h
    obtain ⟨loc, hl, he⟩ := Option.map_eq_some_iff.mp he
    cases he
    exact ⟨rfl, ty, List.mk_mem_zipIdx_iff_getElem?.mp hi, hl⟩
  · rintro ⟨ho, ty, hi, hl⟩
    apply List.mem_filterMap.mpr
    refine ⟨(ty, e.index), List.mk_mem_zipIdx_iff_getElem?.mpr hi, ?_⟩
    simp only [hl, Option.map_some, Option.some.injEq]
    cases e
    cases ho
    rfl

/-- A consumed location came from this Source frame, not decoder output. -/
theorem read_source (base : V2.Input WithMetadata.Occurrence)
    (a : LoopExhaustionReference.Program) (owner : LocalOwner)
    (index : Nat) (loc : Source.DataLoc)
    (h : Packet.read (input base a) owner index = some loc) :
    ∃ ty, a.before[index]? = some ty ∧ ty.loc? = some loc := by
  obtain ⟨L, name, original, e, ht, hi, hs, hf, he⟩ :=
    (Packet.read_eq_some _ _ _ _).mp h
  have hm : e ∈ Packet.selected (input base a) owner index := by rw [hs]; simp
  have source := (mem_locations base a e).mp (List.mem_filter.mp hm).1
  obtain ⟨ho, hx⟩ := Packet.selected_site _ _ _ _ hs
  obtain ⟨ty, hi, hl⟩ := source.2
  exact ⟨ty, hx ▸ hi, he ▸ hl⟩

theorem project_request (base : V2.Input WithMetadata.Occurrence)
    (a : LoopExhaustionReference.Program) :
    Packet.project (input base a) = base.request := rfl

/-- The same successful Request admits the independently selected calldata frame;
this control does not assert whole-program association or reader completeness. -/
example (E : Source.Env) :
    let i := input (ReferenceLocation.input .memory) (ReferenceLocation.annotated E .calldata)
    (Packet.project i).Succeeds ∧ Packet.read i .caller 0 = some .calldata ∧
      ∃ ty, (ReferenceLocation.annotated E .calldata).before[0]? = some ty ∧
        ty.loc? = some .calldata := by
  refine ⟨?_, rfl, read_source (ReferenceLocation.input .memory) _ .caller 0 .calldata rfl⟩
  rw [project_request]
  exact ReferenceLocation.succeeds .memory

end SourceLocationProjection

/-- Value casts wrap, but literal casts retain Source's representability check.
This is a conversion control, not staged execution or Request provenance. -/
theorem explicit_cast_boundary (D : Source.Layout) :
    let t : Source.IntTy := ⟨false, 8, by decide⟩
    Source.convExplicitVal (.int t) (Source.intWrap (D := D) Source.IntTy.u256 256) =
      .ok (Source.intWrap t 0) ∧
    Source.constExplicit (D := D) (Source.Q.ofInt 256) (.int t) =
      .error (.stuck "constant explicit integer") := by constructor <;> rfl

end Solidity.Correctness.Lowering.Total.Decode.FullDomain.Overflow
