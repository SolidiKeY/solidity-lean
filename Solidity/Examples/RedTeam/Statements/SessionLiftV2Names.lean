import Solidity.Goals.LoweringSessionV2
import Solidity.Correctness.Lowering.Sim.SessionLiftV4.HashFree
import Solidity.Examples.RedTeam.Statements.InFragmentNames

/-! # `SessionLiftV2` is false for every diagram, and `SessionLiftV3` holds vacuously

**Claim.** `Shrink.Lowering.SessionLiftV2 D`, a conjunct of `loweringBySimulationV4`, asks for
every Source program of the fragment a compilation whose lowered session refines the Source one.

**Culprit.** `ContractWorld.World.create` refuses a creation before the constructor body when
the deployer cannot pay the deployment value, or is the created address (`RefusedCreation`).
`Source.deploy` checks neither, and `SessionEnv.Allowed` with `SessionEnv.ToDeployed` excludes
neither.

**Witness.** `contract Pay { constructor() payable {} }` deployed with value 1 by an account
without funds, at every `Fixed`: Source succeeds (`pay_events`). Every compilation shows a revert
and hashes nothing, so every compilation is ready there (`lowered_refused`): none escapes by never
being ready, and no fact about the raw elaborator is needed. Hence `pay_not_liftV2`,
`not_sessionLiftV2` and `not_loweringBySimulationV4`.

**The program is not an elaborator output.** `pay` is a hand-written `SrcProg` over the resolved
unit, with the elaborator's constructor (`pay_ctor`) and an empty `body` table. `SessionLiftV2`
quantifies over such programs. An elaborated program is never `InFragment`: `Source.progOf`
answers declarations the unit does not contain and `SrcFun` does not ask membership, so its
functions have every name and no compilation satisfies `Names` (`not_names_elaborated`).

**`SessionLiftV3`.** `Origin` does not exclude the mismatch: it holds of the elaborated
`contract Empty {}` with an accepted compilation (`empty_origin`, `emptyCompilation_accepted`),
and `LiftV3` fails there when the deployer is the created address (`empty_not_liftV3`, at
parameters with a constant hash). `Names` hides it: that premise fails for every elaborated
program, so `SessionLiftV3 D` and `SessionLiftV4 D` hold for every `D` without any content
(`sessionLiftV3_vacuous`, `sessionLiftV4_vacuous`). Whether `Origin` admits `Pay` is not proved
here: its deployment program goes through the opaque raw elaborator.

**Suggested fix.** Restrict the environments to funded deployments by another account than the
created one, and make `SrcFun` ask that the declaration is one of the unit's. Both change goal
statements, which stay as they are here. -/

namespace Solidity.Examples.RedTeam.Statements.SessionLiftV2Names

open Solidity.Roadmap (Event SessionEnv Fixed Address Word)
open Solidity.Roadmap.G49Final (Behaviour PassCorrect)
open Solidity.Semantics.IntrinsicSession (spec runOf Bound deploy run go initial deployContext)
open Solidity.ContractWorld (World Context Role)
open Solidity.Lowering.V08.EnvironmentProjection (liftWord liftAddress lower_lift_address)
open Solidity.Correctness.Lowering.Sim.SessionLiftV4
open Solidity.Goals.Shrink.Lowering

/-! ## The raw side: a creation refused before its constructor -/

/-- The raw creation is refused before the constructor body: the deployer cannot
pay the deployment value, or is the created address itself. -/
def RefusedCreation (F : Fixed) (e : SessionEnv) : Prop :=
  (e.balance e.deployer).val < e.deployValue.val ∨
    F.createAddress e.deployer e.deployNonce = e.deployer

section Creation

variable {K : Type} [DecidableEq K] {contracts : K → Contract}

omit [DecidableEq K] in
/-- Such a creation observes a plain revert and no preimage, at every fuel. -/
theorem create_refused (n : Nat) (w : World contracts) (k : K) (self : ContractWorld.Address)
    (ctor : Prog (contracts k) [] []) (ctx : Context)
    (refused : ctx.value.1 > (w.funds ctx.sender).1 ∨ self = ctx.sender) :
    Semantics.IntrinsicStorage.Frame.create n w k self ctor ctx = ⟨.error .revert, {}⟩ := by
  unfold Semantics.IntrinsicStorage.Frame.create
  split
  · rfl
  · split
    · rfl
    · rename_i open_
      rcases refused with poor | same
      · have enter : ∀ st payable, w.enter (k := k) self ctx st payable = .error .revert := by
          intro st payable
          simp only [World.enter, poor, if_true]
        rw [enter]
        rfl
      · exact absurd (by simp only [same, decide_true, Bool.or_true, Bool.true_or]) open_

omit [DecidableEq K] in
/-- So the actual creation reverts. -/
theorem world_create_refused (w : World contracts) (k : K) (self : ContractWorld.Address)
    (ctor : Prog (contracts k) [] []) (ctx : Context)
    (refused : ctx.value.1 > (w.funds ctx.sender).1 ∨ self = ctx.sender) :
    w.create k self ctor ctx = .error .revert := by
  have approx := Semantics.IntrinsicStorage.Frame.create_approx 0 w k self ctor ctx
  rw [create_refused 0 w k self ctor ctx refused] at approx
  exact (approx.eq nofun).symm

end Creation

section Session

variable {contracts : List Contract} {main : Nat} {roles : Fin contracts.length → Role}
  {ctor : (k : Fin contracts.length) → Roadmap.Bytes → Option (Prog contracts[k] [] [])}
  {F : Fixed} {wire : Semantics.IntrinsicSession.Wire} {r : Bound} {e : SessionEnv}

/-- A refused deployment shows a revert without an address, whatever constructor
the code resolves, and its frames hash nothing. -/
theorem deploy_refused (refused : RefusedCreation F e) (noFail : r.NoFail) :
    (deploy main roles ctor F wire r e).stops = false ∧
    (deploy main roles ctor F wire r e).events = [deployEvent e (.revert []) none] ∧
    ∀ f ∈ (deploy main roles ctor F wire r e).frames, f.inputs = {} := by
  have refused' : (deployContext wire e).value.1 >
        (((initial roles e).resetTransient).funds (deployContext wire e).sender).1 ∨
      liftAddress (F.createAddress e.deployer e.deployNonce) = (deployContext wire e).sender := by
    refine refused.imp (fun poor => ?_) (fun same => congrArg liftAddress same)
    show ((e.balance (Solidity.Lowering.V08.EnvironmentProjection.lowerAddress
      (liftAddress e.deployer))).val : Int) < (e.deployValue.val : Int)
    rw [lower_lift_address]
    exact Int.ofNat_lt.2 poor
  unfold deploy
  dsimp only
  split
  · split
    · exact ⟨rfl, rfl, fun _ mem => absurd mem List.not_mem_nil⟩
    · rename_i body _
      simp only [noFail.1, Bool.false_eq_true, if_false, World.transact,
        world_create_refused _ _ _ body _ refused', ContractWorld.catchable, if_true]
      refine ⟨trivial, rfl, fun f mem => ?_⟩
      rw [List.mem_singleton.1 mem]
      unfold Semantics.IntrinsicSession.Frame.inputs
      split
      · simp only [Semantics.IntrinsicSession.Frame.inputsAt, create_refused _ _ _ _ _ _ refused']
      · rfl
  · exact ⟨rfl, rfl, fun _ mem => absurd mem List.not_mem_nil⟩

end Session

/-- After a refused deployment, a session without requests is ready at every
bound without resource failure and shows the reverted deployment only. -/
theorem lowered_refused (F : Fixed) (c : Compilation) (e : SessionEnv) (r : Bound)
    (idle : ∀ h i, e.requests h i = none) (refused : RefusedCreation F e) (noFail : r.NoFail) :
    (Behaviour.ofLang (spec F).lang ((spec F).ofWorld (loweredWorld c))).Ready e r ∧
      ((spec F).lang.sem (loweredWorld c) e r).events = [deployEvent e (.revert []) none] := by
  obtain ⟨stops, events, frames⟩ := deploy_refused (main := (loweredCode c).main)
    (roles := (loweredCode c).roles) (ctor := (loweredCode c).ctor)
    (wire := Semantics.IntrinsicSession.wire) refused noFail
  have rest : ∀ (k : Nat) (h : List Event) w,
      (go (loweredCode c).entry F Semantics.IntrinsicSession.wire r e h 0 w k).frames = [] ∧
      (go (loweredCode c).entry F Semantics.IntrinsicSession.wire r e h 0 w k).pfx.events = h := by
    intro k h w
    cases k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k => rw [Semantics.IntrinsicSession.go_idle (idle h 0)]; exact ⟨rfl, rfl⟩
  have eq := Semantics.IntrinsicSession.run_fresh (entry := (loweredCode c).entry) stops
  refine ⟨ready_of_hashed_nil F _ e r noFail ?_, ?_⟩
  · show [] ++ (run (loweredCode c).main (loweredCode c).roles (loweredCode c).ctor
      (loweredCode c).entry F Semantics.IntrinsicSession.wire .fresh e r).frames.flatMap _ = []
    rw [eq]
    simp only [Semantics.IntrinsicSession.Run.after, (rest _ _ _).1, List.append_nil, List.nil_append]
    exact List.flatMap_eq_nil_iff.2 fun f mem => by rw [frames f mem]; rfl
  · show (run (loweredCode c).main (loweredCode c).roles (loweredCode c).ctor
      (loweredCode c).entry F Semantics.IntrinsicSession.wire .fresh e r).pfx.events = _
    rw [eq]
    exact (rest _ _ _).2.trans events

/-! ## Every compilation is refused -/

/-- The session refinement that `LiftV2` and `LiftV3` share. -/
def Refines (D : Diagram) {E : Source.Env} (P : Source.SrcProg E) (c : Compilation) : Prop :=
  ∃ pc : PassCorrect (sourceBehaviourV2 D P.fixed P (loweredWorld c))
      (targetBehaviourV2 P.fixed (loweredWorld c)),
    pc.envAbs = envAbs ∧ ∀ e n, pc.need e n = transport D n

/-- **No compilation refines a Source deployment that succeeds where the raw
creation is refused**: no name, acceptance, binding or readiness premise. -/
theorem not_refines (D : Diagram) {E : Source.Env} (P : Source.SrcProg E) (c : Compilation)
    (e : SessionEnv) (n : Nat) (allowed : e.Allowed) (idle : ∀ h i, e.requests h i = none)
    (refused : RefusedCreation P.fixed e) {o : Roadmap.Bytes} {a : Address} {rest : List Event}
    (deploys : ((Source.sourceLangEvents E).sem P e n).events =
      deployEvent e (.success o) (some a) :: rest) : ¬ Refines D P c := by
  rintro ⟨pc, abs, need⟩
  obtain ⟨ready, events⟩ := lowered_refused P.fixed c e (transport D n) idle refused
    (transport_noFail D n)
  have deployed : SessionEnv.ToDeployed P.fixed e := fun h i q some_ => by
    rw [idle] at some_; cases some_
  have sourceReady : (sourceBehaviourV2 D P.fixed P (loweredWorld c)).Ready (pc.envAbs e) n := by
    rw [abs]
    exact ⟨trivial, ready, trivial⟩
  have pre := (pc.need_ok e n ⟨allowed, deployed⟩ sourceReady).2.1
  rw [abs, need] at pre
  change ((Source.sourceLangEvents E).sem P e n).events <+:
    ((spec P.fixed).lang.sem (loweredWorld c) e (transport D n)).events at pre
  rw [deploys, events] at pre
  have hd := (List.cons_prefix_cons.1 pre).1
  simp only [deployEvent, Event.deploy.injEq] at hd
  exact nomatch hd.2.2.2.1

/-! ## The environment -/

/-- A deployment by `who` with `value`, no funds anywhere and no request. -/
def idleEnv (who : Address) (value : Word) : SessionEnv where
  deployer := who
  deployNonce := ⟨0, by decide⟩
  deployValue := value
  deployArgs := []
  balance := fun _ => ⟨0, by decide⟩
  hasCode := fun _ _ => false
  requests := fun _ _ => none
  callee := fun _ => .answer (.success [])

theorem idleEnv_allowed (who : Address) (value : Word) : (idleEnv who value).Allowed :=
  ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

theorem idleEnv_toDeployed (F : Fixed) (who : Address) (value : Word) :
    SessionEnv.ToDeployed F (idleEnv who value) := fun _ _ _ h => nomatch h

/-- Parameters whose hash is constantly 5, so every creation has address 5. -/
def constFixed : Fixed where
  evm := { keccak := fun _ => 5, keccak_lt := fun _ => by decide,
           precompile := fun _ _ => none, precompileGas := fun _ _ => 0 }
  ledger := fun balance _ a => balance a
  regionLen := 1
  rootSlots := 1

/-! ## Witness 1: an unfunded payable deployment -/

/-- `contract Pay { constructor() payable {} }`. -/
def unitPay : Source.Syn .unit :=
  .unit (.cons (.contract false "Pay" .none .nil
    (.cons (.constructor .nil .nil true none (.block .nil)) .nil)) .nil)

/-- Its resolution. -/
def payResolution : Source.Resolution := Source.resolveUnit { pipeline := .legacy } unitPay

/-- The program of `Pay`: its empty constructor, no function, base or variable. -/
def payProgram : Source.Program payResolution.env where
  body _ := none
  consts _ := none
  inits _ := []
  ctor c := if c = "Pay" then some ⟨[], [], false, [], [], .nil, []⟩ else none
  ctorLocals _ := []
  baseArgs _ := []
  contracts := ["Pay"]

/-- `Pay` at any fixed parameters. -/
def pay (F : Fixed) : Source.SrcProg payResolution.env := ⟨payProgram, .legacy, F, "Pay"⟩

/-- The constructor is the one the Source elaborator builds. -/
theorem pay_ctor : (Source.progOf payResolution.env).ctor "Pay" = payProgram.ctor "Pay" := by
  let d : Source.Decl := ⟨.constructor, "", some "Pay", false,
    .constructor .nil .nil true none (.block .nil)⟩
  have invs : d.modInvs.invList = [] := by
    rw [show d.modInvs = .nil from rfl, Source.Syn.invList]
  show (Source.elabBody payResolution.env d).map Subtype.val = _
  unfold Source.elabBody
  split
  · rename_i h; exact nomatch h
  · rename_i f frame
    cases frame
    split
    · rename_i h; exact nomatch h
    · rename_i inferred
      cases inferred
      split
      · rename_i h; rw [invs] at h; exact nomatch h
      · rename_i ms derived _
        have none_ : ms = [] := List.eq_nil_iff_forall_not_mem.2 fun m mem => by
          obtain ⟨_, _, _, mem, _⟩ := derived m mem
          rw [invs] at mem
          exact absurd mem List.not_mem_nil
        subst none_
        rfl

/-- A deployment of value 1 by an account without funds. -/
def payEnv : SessionEnv := idleEnv ⟨5, by decide⟩ ⟨1, by decide⟩

/-- **The Source deployment succeeds**: it never reads the deployer's funds. -/
theorem pay_events (F : Fixed) :
    ((Source.sourceLangEvents payResolution.env).sem (pay F) payEnv (4 : Nat)).events =
      [deployEvent payEnv (.success [])
        (some (F.createAddress payEnv.deployer payEnv.deployNonce))] := rfl

theorem pay_refused (F : Fixed) : RefusedCreation F payEnv := .inl (by decide)

/-- `LiftV2` fails at `Pay` for every diagram and every compilation. -/
theorem pay_not_liftV2 (D : Diagram) (F : Fixed) (c : Compilation) : ¬ LiftV2 D (pay F) c :=
  fun lift => not_refines D (pay F) c payEnv 4 (idleEnv_allowed _ _) (fun _ _ => rfl)
    (pay_refused F) (pay_events F) lift.1

section Goals

variable [FreshNames]

/-- `Pay` is in the fragment: the raw contract without functions has its names. -/
theorem pay_inFragment (F : Fixed) : InFragment (pay F) :=
  (InFragmentNames.inFragment_iff_names _).2 ⟨silent { vars := [] },
    fun _ _ fn => (nomatch fn.1), fun _ _ mem => (nomatch mem)⟩

/-- **`SessionLiftV2` is false for every diagram.** -/
theorem not_sessionLiftV2 (D : Diagram) : ¬ SessionLiftV2 D := fun lift =>
  let ⟨c, _, _, _, refines⟩ := lift _ (pay constFixed) (pay_inFragment constFixed)
  pay_not_liftV2 D constFixed c refines

end Goals

/-- **The goal `loweringBySimulationV4` is false.** -/
theorem not_loweringBySimulationV4 : ¬ Solidity.Goals.loweringBySimulationV4 :=
  fun ⟨_, D, _, _, _, lift⟩ =>
    letI : FreshNames := productionNames
    not_sessionLiftV2 D lift

/-! ## Witness 2: a deployer at the created address, inside `Origin` -/

/-- `contract Empty {}`. -/
def unitEmpty : Source.Syn .unit :=
  .unit (.cons (.contract false "Empty" .none .nil .nil) .nil)

/-- Its resolution. -/
def emptyResolution : Source.Resolution := Source.resolveUnit { pipeline := .legacy } unitEmpty

/-- `Empty` passes no base constructor arguments. -/
theorem empty_baseArgs (c : String) : ∃ h, Source.elabBaseArgs emptyResolution.env c = some ⟨[], h⟩ := by
  have inherits : (emptyResolution.env.inheritOf c).inheritList = [] := by
    have nil_ : emptyResolution.env.inheritOf c = .nil := by
      unfold Source.Env.inheritOf
      split
      · rename_i d found
        obtain ⟨rfl⟩ := List.mem_singleton.1 (List.mem_of_find?_eq_some found)
        rfl
      · rfl
    rw [nil_, Source.Syn.inheritList]
  have none_ : ∃ h, Source.elabInherit emptyResolution.env c
      (emptyResolution.env.inheritOf c).inheritList = some ⟨[], h⟩ := by
    rw [inherits, Source.elabInherit]
    exact ⟨_, rfl⟩
  obtain ⟨_, none_⟩ := none_
  unfold Source.elabBaseArgs
  rw [none_]
  exact ⟨_, rfl⟩

/-- `Empty` as elaborated, where every creation has address 5. -/
def empty : Source.SrcProg emptyResolution.env :=
  ⟨Source.progOf emptyResolution.env, .legacy, constFixed, "Empty"⟩

/-- `empty` is what `SessionLiftV3` reads from the elaboration of the unit. -/
theorem empty_elaborated : ∃ el, Source.elaborate emptyResolution = some el ∧
    HEq (srcProgOf el constFixed "Empty") empty := by
  have ok : Source.elaborates emptyResolution.env = true := by
    show (true && ((Source.elabBaseArgs emptyResolution.env "Empty").isSome && true)) = true
    obtain ⟨_, eq⟩ := empty_baseArgs "Empty"
    rw [eq]
    rfl
  simp only [Source.elaborate, ok, if_true]
  exact ⟨_, rfl, HEq.rfl⟩

/-- A deployment by account 5. -/
def selfEnv : SessionEnv := idleEnv ⟨5, by decide⟩ ⟨0, by decide⟩

theorem empty_events : ((Source.sourceLangEvents emptyResolution.env).sem empty selfEnv (1 : Nat)).events =
    [deployEvent selfEnv (.success []) (some ⟨5, by decide⟩)] := by
  have args : (Source.progOf emptyResolution.env).baseArgs = fun _ => [] := funext fun c => by
    obtain ⟨_, eq⟩ := empty_baseArgs c
    show ((Source.elabBaseArgs emptyResolution.env c).map Subtype.val).getD [] = []
    rw [eq]; rfl
  have prog : Source.progOf emptyResolution.env =
      { Source.progOf emptyResolution.env with baseArgs := fun _ => [] } :=
    congrArg (fun b => { Source.progOf emptyResolution.env with baseArgs := b }) args
  unfold empty
  rw [prog]
  rfl

/-- `LiftV3` fails at `Empty` for every diagram and every compilation. -/
theorem empty_not_liftV3 (D : Diagram) (c : Compilation) : ¬ LiftV3 D empty c :=
  fun lift => not_refines D empty c selfEnv 1 (idleEnv_allowed _ _) (fun _ _ => rfl)
    (.inr rfl) empty_events lift.1

section Origin

/-- The compilation `unitEmpty` spells: deployed without arguments, no entry. -/
def emptyCompilation : Compilation := ⟨{ vars := [] }, fun _ => some [], fun _ => none⟩

/-- **`Origin` does not exclude the mismatch**: it holds of `Empty`. -/
theorem empty_origin : Origin empty unitEmpty emptyCompilation where
  plain := ⟨rfl, rfl, rfl, rfl, .nil⟩
  spelled := ⟨_, _, .nil, .nil, [], [], [], rfl, .cons .nil, .contract nofun, rfl, .nil, .nil,
    .inl ⟨rfl, rfl⟩, nofun⟩
  ctorArgs _ := rfl
  entries env F input main := by
    have none_ : (empty.glob env).pickFn F input = none := by
      simp only [Source.Glob.pickFn, main]; rfl
    simp only [entryOf, none_]
    rfl
  deploys _ := rfl
  enters _ h := nomatch h

theorem emptyCompilation_accepted [FreshNames] : emptyCompilation.Accepted :=
  ⟨fun _ _ h => by cases h; exact .nil, fun _ _ h => nomatch h⟩

end Origin

/-! ## `Names` excludes every elaborated program -/

/-- An empty function named `f`, in the scope of `main`. -/
def stray (main f : String) : Source.Decl :=
  ⟨.function, f, some main, false,
    .function (.ident f) .nil none none .nil false none .nil (.some (.block .nil))⟩

/-- Some length exceeds that of every name of a list. -/
theorem exists_fresh : ∀ names : List String, ∃ n, ∀ s ∈ names, s.length < n
  | [] => ⟨0, nofun⟩
  | s :: rest =>
    let ⟨n, h⟩ := exists_fresh rest
    ⟨s.length + 1 + n, fun t mem => by
      rcases List.mem_cons.1 mem with rfl | mem
      · omega
      · have := h t mem; omega⟩

/-- The Source elaborator gives a stray function a body in every unit. -/
theorem stray_body (E : Source.Env) (main f : String) :
    (Source.elabBody E (stray main f)).isSome = true := by
  have invs : (stray main f).modInvs.invList = [] := by
    rw [show (stray main f).modInvs = .nil from rfl, Source.Syn.invList]
  unfold Source.elabBody
  split
  · rename_i h; exact nomatch h
  · rename_i frame
    cases frame
    split
    · rename_i h; exact nomatch h
    · split
      · rename_i h; rw [invs] at h; exact nomatch h
      · rfl

/-- **No compilation has the names of an elaborated program**: the elaborated
`body` table answers declarations the unit does not contain, so `SrcFun` holds
of functions of every name. -/
theorem not_names_elaborated {r : Source.Resolution} {el : Source.Elaborated}
    (elaborated : Source.elaborate r = some el) (F : Fixed) (main : String) (c : Compilation) :
    ¬ c.Names (srcProgOf el F main) := by
  intro names
  obtain ⟨n, bound⟩ := exists_fresh (c.C.funs.map (·.1))
  have body : ∃ rb, el.prog.body (stray main ⟨List.replicate n 'a'⟩) = some rb := by
    unfold Source.elaborate at elaborated
    split at elaborated
    · cases elaborated
      show ∃ rb, (Source.elabBody r.env _).map Subtype.val = some rb
      obtain ⟨b, eq⟩ := Option.isSome_iff_exists.1 (stray_body r.env main ⟨List.replicate n 'a'⟩)
      exact ⟨b.1, by rw [eq]; rfl⟩
    · cases elaborated
  obtain ⟨rb, body⟩ := body
  obtain ⟨fd, mem⟩ := names.1 _ rb ⟨body, rfl, rfl⟩
  have short := bound _ (List.mem_map_of_mem mem)
  simp only [stray, String.length, List.length_replicate, Nat.lt_irrefl] at short

section Vacuous

variable [FreshNames]

/-- **`SessionLiftV3` holds vacuously, for every diagram**: its premise `Names`
is about an elaborated program. -/
theorem sessionLiftV3_vacuous (D : Diagram) : SessionLiftV3 D :=
  fun _ _ _ F main c elaborated _ names _ => absurd names (not_names_elaborated elaborated F main c)

/-- So does `SessionLiftV4`. -/
theorem sessionLiftV4_vacuous (D : Diagram) : SessionLiftV4 D :=
  sessionLiftV4_of D (sessionLiftV3_vacuous D)

end Vacuous

open Lean Elab Command in
run_elab do
  for target in [``not_refines, ``pay_events, ``pay_ctor, ``pay_not_liftV2,
      ``not_sessionLiftV2, ``not_loweringBySimulationV4, ``empty_elaborated, ``empty_events, ``empty_not_liftV3,
      ``empty_origin, ``emptyCompilation_accepted, ``not_names_elaborated,
      ``sessionLiftV3_vacuous, ``sessionLiftV4_vacuous] do
    let dependencies ← collectAxioms target
    unless dependencies.all (fun name =>
        [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.Examples.RedTeam.Statements.SessionLiftV2Names
