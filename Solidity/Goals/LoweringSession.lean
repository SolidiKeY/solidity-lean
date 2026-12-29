import Solidity.Goals.LoweringDiagram
import Solidity.Correctness.IntrinsicSession.Spec
import Solidity.Correctness.Lowering.Sim.Session.Source
import Solidity.Syntax.Elab.ProgramSeed

/-!
# The session-level lift of the lowering diagram

`SessionLift D` lifts the diagram `D` (`Goals/LoweringDiagram.lean`) from function
bodies to the actual Source session semantics (`Source.sourceLangEvents`) and the
concrete intrinsic one (`Semantics.IntrinsicSession.spec F`, every `F : Roadmap.Fixed`).

* **Two premises are read into the behaviours** (`sourceBehaviour`,
  `targetBehaviour`). Against `Behaviour.ofLang` read verbatim the refinement is
  false for every diagram: the source's `Forward` is `True`, while `need_ok` asks
  the target `Forward`/`Guard` (fewer than `hashBound` distinct preimages, and
  the hash premise under `F.evm.keccak`, refuted by a `Fixed` with a colliding
  `keccak`); and target bounds with resource failures revert frames where the
  Source session (no resource model) succeeds. So the source's `Forward` is the
  target's readiness at the transported bound (`RefinesUnder`'s `FS`/`GS`), and
  admissible target bounds are those without resource failure. Observations,
  environments and every other field are `Behaviour.ofLang`'s.
* **No resolver links raw syntax to Source declarations** at the base, so the
  raw compilation is existential per Source program (bound by function names),
  and so are its entry stubs (the calldata decoding as raw argument expressions,
  the return-data reader): no production ABI dispatcher over raw contracts
  exists. The bodies those entries run are the actual production runs
  `BodiesBound` constrains.
* Function bodies are bound by name within the main contract; overloads and
  inherited functions share a name and are not told apart.
* `Lift`'s `G49Final.PassCorrect` has a backward clause covering every guarded
  target prefix without resource failure, in an allowed environment; it is a field, not
  discharged by determinism.
-/

namespace Solidity.Goals.Shrink

namespace Lowering

open Solidity.Roadmap (Event Outcome SessionEnv Bytes)
open Solidity.Roadmap.G49Final (Behaviour PassCorrect)
open Solidity.Semantics.IntrinsicSession (Start spec runOf)
open Solidity.Goals.IntrinsicSession (Code)
open Solidity.Correctness.Lowering.Sim.Session (SourceState sourceMachine)

variable [FreshNames]

/-- The production top-level elaboration of a block from no locals: the body of
`elabProgS` (Syntax/Splice.lean), which this core module does not import. -/
def topBlock (C : Contract) (ss : List RawStmt) : Except String (Blk C []) := do
  let k := callBinderSeed C (RawStmt.maxIdxs ss + 1)
  let ss ← freshenBlocks (C.vars.map (·.1)) [] ss
  let P ← (elabStmtsP C ss).runFrom' { funs := C.funs } ([], k)
  SProg.chain [] [] P

/-- One entry; `args` is the calldata decoding, as raw argument expressions. -/
structure Stub (C : Contract) where
  fn : String
  args : List RawExpr
  result : (Γ : Ctx) → State C Γ → TRes Bytes
  payable : Bool

/-- A raw compilation: the contract, the constructor arguments of a deployment,
and the entry each calldata selects. -/
structure Compilation where
  C : Contract
  ctorArgs : Bytes → Option (List RawExpr)
  entries : Bytes → Option (Stub C)

/-- A deployment's program, as `ctorProgS` builds it: nothing for a contract
with no constructor, no initializer and no arguments, else `constructor(args);`. -/
def Compilation.ctorProg (c : Compilation) (bytes : Bytes) : Option (Prog c.C [] []) :=
  (c.ctorArgs bytes).bind fun args =>
    if c.C.ctor.isNone && c.C.inits.isEmpty && args.isEmpty then some .nil
    else match topBlock c.C [.call (.name "constructor") args] with
      | .ok ⟨[], P⟩ => some P
      | _ => none

def Compilation.entry (c : Compilation) (bytes : Bytes) :
    Option (ContractWorld.Entry c.C Bytes) :=
  (c.entries bytes).bind fun s =>
    match topBlock c.C [.call (.name s.fn) s.args] with
    | .ok ⟨Γ, P⟩ => some ⟨Γ, P, s.result Γ, s.payable⟩
    | .error _ => none

/-- t0's accepted fragment on every deployment and entry program. -/
def Compilation.Accepted (c : Compilation) : Prop :=
  (∀ bytes P, c.ctorProg bytes = some P →
    Solidity.Backend.AbiWorld.PublicCompilerTotal.ProgOk [] P) ∧
  ∀ bytes en, c.entry bytes = some en →
    Solidity.Backend.AbiWorld.PublicCompilerTotal.ProgOk [] en.body

def SrcFun {E : Source.Env} (P : Source.SrcProg E) (d : Source.Decl) (rb : Source.RBody E) : Prop :=
  P.prog.body d = some rb ∧ d.kind = .function ∧ d.scope = some P.main

def Compilation.Names {E : Source.Env} (c : Compilation) (P : Source.SrcProg E) : Prop :=
  (∀ d rb, SrcFun P d rb → ∃ fd, (d.name, fd) ∈ c.C.funs) ∧
  ∀ f fd, (f, fd) ∈ c.C.funs → ∃ d rb, SrcFun P d rb ∧ d.name = f

/-- Some compilation has the program's function names and is accepted. Acceptance is asked only of
the constructor and entry programs that compilation selects. -/
def InFragment {E : Source.Env} (P : Source.SrcProg E) : Prop :=
  ∃ c : Compilation, c.Names P ∧ c.Accepted

def loweredCode (c : Compilation) : Code where
  contracts := [c.C]
  main := 0
  roles := fun _ => .contractCode
  ctor := fun k bytes => match k with
    | ⟨0, _⟩ => c.ctorProg bytes
  entry := fun k bytes => match k with
    | ⟨0, _⟩ => c.entry bytes

def loweredWorld (c : Compilation) : Start := ⟨loweredCode c, .fresh⟩

def Body.ofResolved {E : Source.Env} (rb : Source.RBody E) (raw : List RawStmt)
    (returnSlots : Option (List String)) (scope : ElabScope)
    (before : Solidity.Correctness.Lowering.Checker.Snapshot) (site : Site) : Body where
  E := E
  returns := rb.rs
  modifier := rb.inModifier
  control := .body
  ctx := rb.locals
  input := ⟨raw, .block rb.items, returnSlots, scope, before⟩
  site := site

/-- The site inlines (or frames) the raw function `f` of `C`. -/
def Site.Calls (C : Contract) (f : String) : Site → Prop
  | .loop => False
  | .callee fd _ _ _ _ _ _ | .recursive fd _ _ _ _ _ _ _ _ => (f, fd) ∈ C.funs

/-- **The binding**: for each resolved Source function `d` of the main contract (`SrcFun`), `D`
associates its resolved body with every accepted production run of the compilation's contract
(`u.C = c.C`) at a site that calls `d.name`: raw code and Source body are linked by that name
only. That each compiled function has such a `d` is `Compilation.Names`, not this. -/
def BodiesBound (D : Diagram) {E : Source.Env} (P : Source.SrcProg E) (c : Compilation) : Prop :=
  ∀ d rb, SrcFun P d rb →
    ∀ raw returnSlots scope before site (u : Emitted), u.C = c.C → site.Calls c.C d.name →
      Production (Body.ofResolved rb raw returnSlots scope before site) u → Accepted u →
        ∃ m, D.Assoc (Body.ofResolved rb raw returnSlots scope before site) u m

def envAbs : SessionEnv → SessionEnv := id

omit [FreshNames] in
theorem envAbs_sound (F : Roadmap.Fixed) {E : Source.Env} (e : SessionEnv) :
    (spec F).lang.Allowed e → (Source.sourceLangEvents E).Allowed (envAbs e) := id

omit [FreshNames] in
theorem envAbs_onto (F : Roadmap.Fixed) {E : Source.Env} (e : SessionEnv) :
    (Source.sourceLangEvents E).Allowed e → ∃ e', (spec F).lang.Allowed e' ∧ envAbs e' = e :=
  fun h => ⟨e, h, rfl⟩

/-- **The resource transport**: the source horizon `n` needs the target bound of
horizon `D.fuel n`, without resource failure. -/
def transport (D : Diagram) (n : Nat) : Semantics.IntrinsicSession.Bound := { horizon := D.fuel n }

noncomputable def targetBehaviour (F : Roadmap.Fixed) (x : Start) : Behaviour :=
  { Behaviour.ofLang (spec F).lang ((spec F).ofWorld x) with
    Admissible := Semantics.IntrinsicSession.Bound.NoFail }

/-- The source program's behaviour: `Behaviour.ofLang` of the Source session,
read at horizons whose transported target bound is ready (no resource failure,
fewer than `hashBound` preimages, the hash premise). -/
noncomputable def sourceBehaviour (D : Diagram) (F : Roadmap.Fixed) {E : Source.Env}
    (P : Source.SrcProg E) (x : Start) : Behaviour :=
  { Behaviour.ofLang (Source.sourceLangEvents E) P with
    Forward := fun e n => (Behaviour.ofLang (spec F).lang ((spec F).ofWorld x)).Ready e (transport D n) }

def boundaryState {K : Type} {contracts : K → Contract} (a : ContractWorld.Account contracts) :
    State (contracts a.1) [] :=
  { State.init (contracts a.1) with storage := a.2 }

/-- **Agreement at the boundaries** of the Source session, in allowed environments and at ready
target bounds: the events are a prefix of the target's at each, and where the target lists a world
of that index that holds the deployed account, `D.globRel` relates the source state to
`boundaryState`, the initial state with that account's storage. -/
def Agrees (D : Diagram) (F : Roadmap.Fixed) {E : Source.Env} (P : Source.SrcProg E)
    (x : Start) : Prop :=
  ∀ (e : SessionEnv) (n k i : Nat) (s : Source.St E) (last : Outcome), e.Allowed →
    (Behaviour.ofLang (spec F).lang ((spec F).ofWorld x)).Ready e (transport D n) →
    (sourceMachine P e).Reachable (SourceState.run n k i s last) →
      s.events <+: ((spec F).lang.sem x e (transport D n)).events ∧
      ∀ w, (runOf F x e (transport D n)).worlds[i]? = some w →
        ∀ a, w.accounts (Solidity.Lowering.V08.EnvironmentProjection.liftAddress
          (P.fixed.createAddress e.deployer e.deployNonce)) = some a →
          D.globRel s (boundaryState a)

/-- **The lift of `D` for one Source program and its compilation**. -/
def Lift (D : Diagram) (F : Roadmap.Fixed) {E : Source.Env} (P : Source.SrcProg E)
    (c : Compilation) : Prop :=
  (∃ pc : PassCorrect (sourceBehaviour D F P (loweredWorld c)) (targetBehaviour F (loweredWorld c)),
    pc.envAbs = envAbs ∧ ∀ e n, pc.need e n = transport D n) ∧
  Agrees D F P (loweredWorld c)

/-- **The session-level lift of the diagram**, for every Source program with `InFragment`. -/
def SessionLift (D : Diagram) : Prop :=
  ∀ (F : Roadmap.Fixed) (E : Source.Env) (P : Source.SrcProg E), InFragment P →
    ∃ c : Compilation, c.Names P ∧ c.Accepted ∧ BodiesBound D P c ∧ Lift D F P c

end Lowering

end Solidity.Goals.Shrink
