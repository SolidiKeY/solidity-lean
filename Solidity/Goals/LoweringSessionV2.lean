import Solidity.Goals.LoweringDiagramV3
import Solidity.Correctness.Lowering.Total.Spells
import Solidity.Source.Elaborate
import Solidity.Goals.ElabKernelTotalV2
import Solidity.Correctness.Lowering.Sim.Match.DiagramV4

/-!
# The session-level lift, v2 (additive)

`SessionLift` refuses every ready compilation for every diagram: it takes `F`
independently of `P.fixed`, so the sessions deploy at different addresses
(`Sim/SessionLiftV4/AddressRefusal.lean`), and a funded request to an address
without an instance shows `revert []` in `Source.runTx` but `success []` in
`IntrinsicSession.request`. `SessionLiftV2` takes `F := P.fixed` and only
environments whose requests address the deployed instance after it was created
(`SessionEnv.ToDeployed`); everything else is v1's, which is unchanged.
`loweringBySimulationV4` is `loweringBySimulationV3` with `SessionLiftV2`.
Not examined: agreement on external calls (the intrinsic frames read the empty
ABI `IntrinsicSession.wire`).

The additive v3 statements follow in this module, with v2 unchanged:
`SessionLiftV3` and `loweringBySimulationV5`, and `sessionLiftV3DiagramV4`;
then v4: `BodiesBoundV3`, `SessionLiftV4`, `loweringBySimulationV6` and
`sessionLiftV4DiagramV4`.
-/

namespace Solidity.Goals

namespace Shrink.Lowering

open Solidity.Roadmap (Event Outcome SessionEnv Action)
open Solidity.Roadmap.G49Final (Behaviour PassCorrect)
open Solidity.Semantics.IntrinsicSession (Start spec runOf)
open Solidity.Correctness.Lowering.Sim.Session (SourceState sourceMachine)

/-- Every request of the environment targets the instance its deployment
creates under the parameters `F`, and is issued only after a history showing
that deployment succeed. -/
def SessionEnv.ToDeployed (F : Roadmap.Fixed) (e : SessionEnv) : Prop :=
  ∀ h i q, e.requests h i = some (.request q) →
    q.target = F.createAddress e.deployer e.deployNonce ∧
      ∃ d, Event.deploy e.deployer e.deployValue e.deployArgs (.success d)
        (some (F.createAddress e.deployer e.deployNonce)) ∈ h

/-- The lowered world's behaviour in environments addressing the deployed instance. -/
noncomputable def targetBehaviourV2 (F : Roadmap.Fixed) (x : Start) : Behaviour :=
  { targetBehaviour F x with Allowed := fun e => e.Allowed ∧ SessionEnv.ToDeployed F e }

/-- The Source program's behaviour in environments addressing the deployed instance. -/
noncomputable def sourceBehaviourV2 (D : Diagram) (F : Roadmap.Fixed) {E : Source.Env}
    (P : Source.SrcProg E) (x : Start) : Behaviour :=
  { sourceBehaviour D F P x with Allowed := fun e => e.Allowed ∧ SessionEnv.ToDeployed F e }

/-- `Agrees` in environments addressing the deployed instance. -/
def AgreesV2 (D : Diagram) (F : Roadmap.Fixed) {E : Source.Env} (P : Source.SrcProg E)
    (x : Start) : Prop :=
  ∀ (e : SessionEnv) (n k i : Nat) (s : Source.St E) (last : Outcome), e.Allowed →
    SessionEnv.ToDeployed F e →
    (Behaviour.ofLang (spec F).lang ((spec F).ofWorld x)).Ready e (transport D n) →
    (sourceMachine P e).Reachable (SourceState.run n k i s last) →
      s.events <+: ((spec F).lang.sem x e (transport D n)).events ∧
      ∀ w, (runOf F x e (transport D n)).worlds[i]? = some w →
        ∀ a, w.accounts (Solidity.Lowering.V08.EnvironmentProjection.liftAddress
          (P.fixed.createAddress e.deployer e.deployNonce)) = some a →
          D.globRel s (boundaryState a)

/-- `Lift` at the Source program's own parameters, in environments addressing
the deployed instance. -/
def LiftV2 (D : Diagram) {E : Source.Env} (P : Source.SrcProg E) (c : Compilation) : Prop :=
  (∃ pc : PassCorrect (sourceBehaviourV2 D P.fixed P (loweredWorld c))
      (targetBehaviourV2 P.fixed (loweredWorld c)),
    pc.envAbs = envAbs ∧ ∀ e n, pc.need e n = transport D n) ∧
  AgreesV2 D P.fixed P (loweredWorld c)

variable [FreshNames]

/-- **The session-level lift, v2**: `SessionLift` at the Source program's own
parameters, in environments addressing the deployed instance. -/
def SessionLiftV2 (D : Diagram) : Prop :=
  ∀ (E : Source.Env) (P : Source.SrcProg E), InFragment P →
    ∃ c : Compilation, c.Names P ∧ c.Accepted ∧ BodiesBound D P c ∧ LiftV2 D P c

end Shrink.Lowering

open Solidity.Goal

/-- `loweringBySimulationV3` with the v2 session lift. -/
@[goal Solidity.Correctness.Lowering.Sim.lowering_producer_v4 "ls3v4-lowering-compose" ←
    intrinsicSessionSemantics intrinsicStorageAccounting]
def loweringBySimulationV4 : Prop :=
  letI : FreshNames := Shrink.Lowering.productionNames
  Shrink.Lowering.CallerBound ∧
    ∃ D : Shrink.Lowering.Diagram,
      D.SimulatesV2 ∧ D.FrameTotal ∧ D.TotalV2 ∧ Shrink.Lowering.SessionLiftV2 D

end Solidity.Goals

/-!
## The session-level lift, v3: programs with a raw origin (additive)

`SessionLiftV2` asks a raw compilation for every Source program of the
fragment, but `InFragment` binds raw functions to Source functions by name
only and a Source program carries no raw syntax, so no witness is known for any
program with a function. `SessionLiftV3` takes the program with its raw
compilation: a Source program that `Source.elaborate` builds from a unit and a
compilation whose contract the unit spells (`Origin`). The compilation is the
witness; nothing is existential.

* **`Origin`** (the fragment of this version): the unit is pragmas and one
  contract, `P.main`, with no base. Its parts are, in order, the compilation's
  state variables as `Decode.stateVars` spells them (primitive, internal, no
  initializer), at most one constructor and then functions, all without parameters,
  returns or modifiers, with distinct raw names. Every body is spelled by the
  raw declaration's body under `Decode.tables1` (`Spells.ItemsT`). The
  deployment passes no arguments, and the entry of every calldata is the
  function the Source dispatch picks (`Glob.pickFn`), with no arguments, empty
  return data and its payability, and none where the Source dispatch picks
  none. The deployment program and every selected entry elaborate
  (`Compilation.ctorProg`, `Compilation.entry`).
* **`LiftV3`** is `LiftV2` with agreement at the deployed instance: the boundary
  state carries the instance's address and funds (`boundaryAt`). `AgreesV2`
  reads them from `State.init`, so it compares with Source address zero
  (`Sim/Session/Binding/Agreement.lean`, `globRel_boundaryState`), not with
  the deployed instance.

Widening `Origin` (parameters, returns, modifiers, reference storage,
initializers) is later work; v1 and v2 are unchanged.
-/

namespace Solidity.Goals

namespace Shrink.Lowering

open Solidity.Roadmap (Event Outcome SessionEnv)
open Solidity.Roadmap.G49Final (Behaviour PassCorrect)
open Solidity.Semantics.IntrinsicSession (Start spec runOf)
open Solidity.Correctness.Lowering.Sim.Session (SourceState sourceMachine)
open Solidity.Correctness.Lowering.Total

/-- The items of a Source syntax list. -/
inductive Items {c : Source.Cat} : Source.Syn (.list c) → List (Source.Syn c) → Prop where
  | nil : Items .nil []
  | cons {x xs l} : Items xs l → Items (.cons x xs) (x :: l)

/-- The top-level items are pragmas and the one contract `main`, not abstract
and with no base, whose parts are `parts`. -/
inductive MainContract (main : String) (parts : Source.Syn (.list (.part false))) :
    List (Source.Syn .top) → Prop where
  | pragma {w rest} : MainContract main parts rest → MainContract main parts (.pragma w :: rest)
  | contract {rest} : (∀ t ∈ rest, ∃ w, t = .pragma w) →
      MainContract main parts (.contract false main .none .nil parts :: rest)

/-- A raw declaration without parameters, returns or modifiers whose body spells `items`. -/
def Spelled (fd : FunDecl) (payable : Bool) (items : Source.Syn (.list (.item .body))) : Prop :=
  fd.params = [] ∧ fd.rets = [] ∧ fd.mods = [] ∧ fd.payable = payable ∧
    Spells.ItemsT Decode.tables1 .body fd.body items

/-- The constructor part, spelled by the contract's raw constructor. -/
inductive CtorSpelled (C : Contract) : Source.Syn (.part false) → Prop where
  | mk {payable vis items fd} : C.ctor = some fd → Spelled fd payable items →
      CtorSpelled C (.constructor .nil .nil payable vis (.block items))

/-- A function part, spelled by the raw function of its name. -/
inductive FunSpelled (C : Contract) : Source.Syn (.part false) → Prop where
  | mk {f vis mu virt ov items fd} : (f, fd) ∈ C.funs →
      Spelled fd (mu == some Source.Mutability.payable) items →
      FunSpelled C (.function (.ident f) .nil vis mu .nil virt ov .nil (.some (.block items)))

/-- The entry the Source dispatch selects for a calldata, with no arguments,
empty return data and the function's payability. -/
def entryOf {E : Source.Env} (P : Source.SrcProg E) (C : Contract) (env : SessionEnv)
    (F : Source.Fr) (input : Roadmap.Bytes) : Option (Stub C) :=
  match ((P.glob env).pickFn F input : Option Source.Decl), input.isEmpty with
  | some d, false => some ⟨d.name, [], fun _ _ => .ok [], d.fnMut == some Source.Mutability.payable⟩
  | _, _ => none

/-- **The raw origin**: the unit spells the compilation's contract, its
deployment and its entries, in the fragment described above. -/
structure Origin {E : Source.Env} (P : Source.SrcProg E) (u : Source.Syn .unit)
    (c : Compilation) : Prop where
  plain : c.C.transientRoots = [] ∧ c.C.enums = [] ∧ c.C.widths = [] ∧ c.C.inits = [] ∧
    (c.C.funs.map Prod.fst).Nodup
  spelled : ∃ tops ts parts vars vs ctors fns, u = .unit tops ∧ Items tops ts ∧
    MainContract P.main parts ts ∧ Decode.stateVars c.C.vars = some vars ∧ Items vars vs ∧
    Items parts (vs ++ ctors ++ fns) ∧
    (ctors = [] ∧ c.C.ctor = none ∨ ∃ p, ctors = [p] ∧ CtorSpelled c.C p) ∧
    ∀ p ∈ fns, FunSpelled c.C p
  ctorArgs : ∀ bytes, c.ctorArgs bytes = some []
  entries : ∀ env (F : Source.Fr) input, F.contract = P.main → c.entries input = entryOf P c.C env F input
  deploys : ∀ bytes, (c.ctorProg bytes).isSome
  enters : ∀ bytes, (c.entries bytes).isSome → (c.entry bytes).isSome

/-- The frame state of a boundary instance at its address, with its funds. -/
def boundaryAt {K : Type} {contracts : K → Contract} (w : ContractWorld.World contracts)
    (self : ContractWorld.Address) (a : ContractWorld.Account contracts) : State (contracts a.1) [] :=
  { boundaryState a with selfBalance := w.funds self, tx := { selfAddress := self.1 } }

/-- `AgreesV2` at the deployed instance's address and funds. -/
def AgreesV3 (D : Diagram) (F : Roadmap.Fixed) {E : Source.Env} (P : Source.SrcProg E)
    (x : Start) : Prop :=
  ∀ (e : SessionEnv) (n k i : Nat) (s : Source.St E) (last : Outcome), e.Allowed →
    SessionEnv.ToDeployed F e →
    (Behaviour.ofLang (spec F).lang ((spec F).ofWorld x)).Ready e (transport D n) →
    (sourceMachine P e).Reachable (SourceState.run n k i s last) →
      s.events <+: ((spec F).lang.sem x e (transport D n)).events ∧
      ∀ w, (runOf F x e (transport D n)).worlds[i]? = some w →
        ∀ a, w.accounts (Solidity.Lowering.V08.EnvironmentProjection.liftAddress
          (P.fixed.createAddress e.deployer e.deployNonce)) = some a →
          D.globRel s (boundaryAt w (Solidity.Lowering.V08.EnvironmentProjection.liftAddress
            (P.fixed.createAddress e.deployer e.deployNonce)) a)

/-- `LiftV2` with agreement at the deployed instance. -/
def LiftV3 (D : Diagram) {E : Source.Env} (P : Source.SrcProg E) (c : Compilation) : Prop :=
  (∃ pc : PassCorrect (sourceBehaviourV2 D P.fixed P (loweredWorld c))
      (targetBehaviourV2 P.fixed (loweredWorld c)),
    pc.envAbs = envAbs ∧ ∀ e n, pc.need e n = transport D n) ∧
  AgreesV3 D P.fixed P (loweredWorld c)

/-- The Source program of an elaboration, at parameters `fixed` and main contract `main`. -/
def srcProgOf (el : Source.Elaborated) (fixed : Roadmap.Fixed) (main : String) :
    Source.SrcProg el.res.env :=
  ⟨el.prog, el.res.pipeline, fixed, main⟩

variable [FreshNames]

/-- **The session-level lift, v3**: every Source program elaborated (by
`Source.elaborate`, no links) from a unit that spells an accepted compilation
in the fragment of `Origin` is refined by that compilation's lowered world,
with its bodies bound by `D`. -/
def SessionLiftV3 (D : Diagram) : Prop :=
  ∀ (u : Source.Syn .unit) (pipeline : Roadmap.Pipeline) (el : Source.Elaborated)
    (fixed : Roadmap.Fixed) (main : String) (c : Compilation),
    Source.elaborate (Source.resolveUnit { pipeline } u) = some el →
    Origin (srcProgOf el fixed main) u c → c.Names (srcProgOf el fixed main) → c.Accepted →
      BodiesBound D (srcProgOf el fixed main) c ∧ LiftV3 D (srcProgOf el fixed main) c

end Shrink.Lowering

open Solidity.Goal

/-- `loweringBySimulationV3` with the v3 session lift. -/
@[goal Solidity.Correctness.Lowering.Sim.lowering_producer_v5 "ls3v5-lowering-compose" ←
    intrinsicSessionSemantics intrinsicStorageAccounting]
def loweringBySimulationV5 : Prop :=
  letI : FreshNames := Shrink.Lowering.productionNames
  Shrink.Lowering.CallerBound ∧
    ∃ D : Shrink.Lowering.Diagram,
      D.SimulatesV2 ∧ D.FrameTotal ∧ D.TotalV2 ∧ Shrink.Lowering.SessionLiftV3 D

end Solidity.Goals

/-!
## The v3 session lift at `diagramV4`, with elaboration proved (option (c) gap)

A proof of `SessionLiftV3 diagramV4` may take, as named hypotheses, facts
that the `partial` elaborator (`topBlock`, `elabStmtP`) succeeds on the
fragment's programs. This goal is that lift with no such hypothesis, so it
depends on the elaborator kernel being total (`elabKernelTotalV2`).

The per-program premises `Origin.deploys` and `Origin.enters` stay in the
statement. They do not follow from the spelling alone: raw elaboration refuses
a call to a function declared later (`Syntax/Elab/Arms.lean`), and Source
accepts it.
-/

namespace Solidity.Goals

open Solidity.Goal

/-- **The v3 session lift at `diagramV4`**, under production names, proved
without a named hypothesis about the elaborator: the facts such a hypothesis
would state must come from the elaborator kernel's totality, so the goal waits
on `elabKernelTotalV2`. -/
@[goal Solidity.Correctness.Lowering.Sim.sessionLiftV3_diagramV4 "ls3v5-session-lift-elab-total" ←
    elabKernelTotalV2]
def sessionLiftV3DiagramV4 : Prop :=
  letI : FreshNames := Shrink.Lowering.productionNames
  Shrink.Lowering.SessionLiftV3 Correctness.Lowering.Sim.diagramV4

end Solidity.Goals

/-!
## The session-level lift, v4: a binding over ordinary, context-aligned runs (additive)

`BodiesBound` quantifies over every production run at a function's site, and
`Production` leaves the run's output context `u.Γ` and fresh names free: an
empty body elaborates in every context (`SProg.chain`), while every
association of `diagramV4` asks them to be the request's
(`AssociationV2.AssocV2`). Runs at constructor-flagged sites are also
quantified, though the ordinary callee binding excludes them
(`CalleeAt.ordinaryEntry`). `BodiesBoundV3` binds only runs at an ordinary
site (`ctor = false`) whose output context and names are the request's.
This narrows the binding: runs at constructor-flagged sites, and runs whose
context or names differ from the request's, are no longer bound to a Source
body. `SessionLiftV4` is `SessionLiftV3` with `BodiesBoundV3`, so
`SessionLiftV3` implies it (`sessionLiftV4_of`); v3 is unchanged.
-/

namespace Solidity.Goals

namespace Shrink.Lowering

/-- A function's site outside the constructor. -/
def Site.Ordinary : Site → Prop
  | .loop => False
  | .callee _ _ ctor _ _ _ _ | .recursive _ _ ctor _ _ _ _ _ _ => ctor = false

variable [FreshNames]

/-- **The binding, v3**: `BodiesBound` over runs at ordinary sites whose output
context and fresh names are the request's. -/
def BodiesBoundV3 (D : Diagram) {E : Source.Env} (P : Source.SrcProg E) (c : Compilation) : Prop :=
  ∀ d rb, SrcFun P d rb →
    ∀ raw returnSlots scope before site (u : Emitted), u.C = c.C → site.Calls c.C d.name →
      site.Ordinary →
      u.Γ = (Correctness.Lowering.Sim.request
        (Body.ofResolved rb raw returnSlots scope before site) u).context.ctx →
      u.output.names = (Correctness.Lowering.Sim.request
        (Body.ofResolved rb raw returnSlots scope before site) u).context.names →
      Production (Body.ofResolved rb raw returnSlots scope before site) u → Accepted u →
        ∃ m, D.Assoc (Body.ofResolved rb raw returnSlots scope before site) u m

/-- `BodiesBoundV3` is `BodiesBound` over fewer runs. -/
theorem bodiesBoundV3_of {D : Diagram} {E : Source.Env} {P : Source.SrcProg E} {c : Compilation}
    (h : BodiesBound D P c) : BodiesBoundV3 D P c :=
  fun d rb src _ _ _ _ _ _ hC calls _ _ _ prod acc => h d rb src _ _ _ _ _ _ hC calls prod acc

/-- **The session-level lift, v4**: `SessionLiftV3` with `BodiesBoundV3`. -/
def SessionLiftV4 (D : Diagram) : Prop :=
  ∀ (u : Source.Syn .unit) (pipeline : Roadmap.Pipeline) (el : Source.Elaborated)
    (fixed : Roadmap.Fixed) (main : String) (c : Compilation),
    Source.elaborate (Source.resolveUnit { pipeline } u) = some el →
    Origin (srcProgOf el fixed main) u c → c.Names (srcProgOf el fixed main) → c.Accepted →
      BodiesBoundV3 D (srcProgOf el fixed main) c ∧ LiftV3 D (srcProgOf el fixed main) c

/-- The v3 lift implies the v4 lift. -/
theorem sessionLiftV4_of (D : Diagram) (h : SessionLiftV3 D) : SessionLiftV4 D :=
  fun u pipeline el fixed main c he o n a =>
    let r := h u pipeline el fixed main c he o n a
    ⟨bodiesBoundV3_of r.1, r.2⟩

end Shrink.Lowering

open Solidity.Goal

/-- `loweringBySimulationV5` with the v4 session lift. -/
@[goal Solidity.Correctness.Lowering.Sim.lowering_producer_v6 "ls3v6-lowering-compose" ←
    intrinsicSessionSemantics intrinsicStorageAccounting]
def loweringBySimulationV6 : Prop :=
  letI : FreshNames := Shrink.Lowering.productionNames
  Shrink.Lowering.CallerBound ∧
    ∃ D : Shrink.Lowering.Diagram,
      D.SimulatesV2 ∧ D.FrameTotal ∧ D.TotalV2 ∧ Shrink.Lowering.SessionLiftV4 D

/-- **The v4 session lift at `diagramV4`**, under production names, proved
without a named hypothesis about the elaborator: the facts such a hypothesis
would state must come from the elaborator kernel's totality, so the goal waits
on `elabKernelTotalV2`. -/
@[goal Solidity.Correctness.Lowering.Sim.sessionLiftV4_diagramV4 "ls3v6-session-lift-elab-total" ←
    elabKernelTotalV2]
def sessionLiftV4DiagramV4 : Prop :=
  letI : FreshNames := Shrink.Lowering.productionNames
  Shrink.Lowering.SessionLiftV4 Correctness.Lowering.Sim.diagramV4

end Solidity.Goals
