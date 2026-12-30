import Solidity.Goals.LoweringSim
import Solidity.Goals.LoweringDiagramV2
import Solidity.Correctness.Lowering.Sim.SessionLiftV4.HashFree

/-! # `SessionLift` holds for no diagram

**Claim.** `Shrink.Lowering.SessionLift D` is false for every diagram `D` under the production
fresh-name policy (`sessionLift_refuted`), so the goals `loweringBySimulation` and
`loweringBySimulationV2`, which have it as a conjunct, are false
(`loweringBySimulation_refuted`, `loweringBySimulationV2_refuted`). `loweringBySimulationV3`
(`Solidity/Goals/LoweringDiagramV3.lean`) has the same conjunct; no corollary is stated for it.

**Culprit.** `SessionLift` (`Solidity/Goals/LoweringSession.lean`) quantifies the target
parameters `F` independently of the Source program's own `P.fixed`.

**Witness.** The empty contract `contract C {}` (`program`), with no function and no
constructor, is in the fragment by the silent compilation (`program_inFragment`). Its Source
session deploys at address 2 (`source_deploys`). The target parameters `target` create at
address 1, which is the deployer. `World.create` refuses to create at its sender before it runs
the constructor program, and `env` issues no request, so in `env` the lowered session of *every*
compilation hashes nothing (`hashed_nil_at_deployer`) and is ready at every bound without resource
failure (`ready_at_deployer`), the transported bound included (`transport_noFail`): no choice of
compilation escapes `lift_refused_address` by violating the hash premise. No property of the
compilation's names, acceptance or body binding is used (`lift_refuted`).

**Limits.** The refusals reused here, hence these theorems, are stated at the production
fresh-name policy (the default instance, equal to the goals' `productionNames`). `program` is
written by hand in resolved form, not produced by `Source.elaborate`. The hash of both parameter
sets is constant (`constantHash`), which `SessionLift` allows since it asks nothing of `F`.
Nothing is shown for a statement that fixes `F := P.fixed` (`SessionLiftV2` and later) or asks
`F` for the real hash. -/

namespace Solidity.Examples.RedTeam.Statements.SessionLiftAddress

open Solidity.Roadmap (Fixed SessionEnv)
open Solidity.Roadmap.G49Final (Behaviour)
open Solidity.Semantics.IntrinsicSession (spec runOf Bound deploy Frame catalog)
open Solidity.Lowering.V08.EnvironmentProjection (liftAddress)
open Solidity.Correctness.Lowering.Sim.SessionLiftV4
open Solidity.Goals.Shrink.Lowering

/-! ## The Source program, the environment and the target parameters -/

/-- Fixed parameters whose hash is the constant `n`. Their creations are all at address
`n % 2 ^ 160`, which is `n` when `n < 2 ^ 160` (`constantHash_createAddress`). -/
def constantHash (n : Nat) (small : n < 2 ^ 256) : Fixed where
  evm := { keccak := fun _ => n, keccak_lt := fun _ => small,
           precompile := fun _ _ => none, precompileGas := fun _ _ => 0 }
  ledger := fun balance _ a => balance a
  regionLen := 1
  rootSlots := 1

/-- `contract C {}`. -/
def unit : Source.Syn .unit := .unit (.cons (.contract false "C" .none .nil .nil) .nil)

/-- The resolved program of `contract C {}`, written by hand, deploying at address 2. -/
def program : Source.SrcProg unit.env where
  prog :=
    { body := fun _ => none, consts := fun _ => none, inits := fun _ => [], ctor := fun _ => none,
      ctorLocals := fun _ => [], baseArgs := fun _ => [], contracts := ["C"] }
  pipeline := .legacy
  fixed := constantHash 2 (by decide)
  main := "C"

/-- Address 1 deploys without value; no request follows. -/
def env : SessionEnv where
  deployer := ⟨1, by decide⟩
  deployNonce := 0
  deployValue := 0
  deployArgs := []
  balance := fun _ => 0
  hasCode := fun _ _ => false
  requests := fun _ _ => none
  callee := fun _ => .answer (.success [])

/-- Target parameters creating at the deployer of `env`. -/
def target : Fixed := constantHash 1 (by decide)

theorem env_allowed : env.Allowed := ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

theorem constantHash_createAddress (n : Nat) (small : n < 2 ^ 256) (address : n < 2 ^ 160)
    (sender : Roadmap.Address) (nonce : Fin (2 ^ 64)) :
    (constantHash n small).createAddress sender nonce = ⟨n, address⟩ :=
  Fin.ext (Nat.mod_eq_of_lt address)

theorem target_at_deployer : target.createAddress env.deployer env.deployNonce = env.deployer :=
  constantHash_createAddress 1 _ (by decide) _ _

theorem program_address : program.fixed.createAddress env.deployer env.deployNonce =
    ⟨2, by decide⟩ :=
  constantHash_createAddress 2 _ (by decide) _ _

theorem target_differs : target.createAddress env.deployer env.deployNonce ≠
    program.fixed.createAddress env.deployer env.deployNonce := by
  intro same
  have values : (1 : Nat) = 2 :=
    congrArg Fin.val ((target_at_deployer.symm.trans same).trans program_address)
  cases values

/-- The program is in the fragment by the silent compilation of the empty raw contract. -/
theorem program_inFragment : InFragment program :=
  ⟨silent { vars := [] },
    ⟨fun _ _ h => (nomatch h.1), fun _ _ h => (nomatch h)⟩,
    silent_accepted _⟩

/-- The Source deployment succeeds at the program's own address, at horizon 0. -/
theorem source_deploys :
    ((Source.sourceLangEvents unit.env).sem program env (0 : Nat)).events =
      [deployEvent env (.success [])
        (some (program.fixed.createAddress env.deployer env.deployNonce))] := by
  show (Source.sessionFromEvents program env
    (program.fixed.createAddress env.deployer env.deployNonce) 0).events = _
  rw [program_address]
  rfl

/-! ## Every compilation is ready -/

section Create

variable {K : Type} [DecidableEq K] {contracts : K → Contract}

/-- A creation at its sender's address hashes nothing: it reverts before its program runs. -/
theorem create_inputs_nil (w : ContractWorld.World contracts) (k : K)
    (self : ContractWorld.Address) (body : Prog (contracts k) [] []) (ctx : ContractWorld.Context)
    (same : self = ctx.sender) :
    (⟨w, .create k self body, ctx⟩ : Frame contracts).inputs = {} := by
  have nothing : ∀ n, (⟨w, .create k self body, ctx⟩ : Frame contracts).inputsAt n = {} := by
    intro n
    simp only [Frame.inputsAt, Semantics.IntrinsicStorage.Frame.create, same, decide_true,
      Bool.or_true, Bool.true_or, if_true]
    split <;> rfl
  unfold Frame.inputs
  split
  · exact nothing _
  · rfl

end Create

/-- A lowered session deploying at its deployer, with no request, hashes nothing. -/
theorem hashed_nil_at_deployer (F : Fixed) (c : Compilation) (e : SessionEnv) (r : Bound)
    (same : F.createAddress e.deployer e.deployNonce = e.deployer)
    (idle : ∀ h i, e.requests h i = none) :
    Semantics.IntrinsicSession.hashed F (loweredWorld c) e r = [] := by
  have go_nil : ∀ k h n w, (Semantics.IntrinsicSession.go (loweredCode c).entry F
      Semantics.IntrinsicSession.wire r e h n w k).frames = [] := by
    intro k h n w
    cases k <;> simp only [Semantics.IntrinsicSession.go, idle]
  have deploy_nil : ∀ f ∈ (deploy (loweredCode c).main (loweredCode c).roles (loweredCode c).ctor F
      Semantics.IntrinsicSession.wire r e).frames, f.inputs = {} := by
    unfold deploy
    dsimp only
    repeat' split
    all_goals intro f mem
    all_goals first
      | exact absurd mem List.not_mem_nil
      | (rw [List.mem_singleton.1 mem]
         exact create_inputs_nil _ _ _ _ _ (congrArg liftAddress same))
  have frames : (runOf F (loweredWorld c) e r).frames =
      (deploy (loweredCode c).main (loweredCode c).roles (loweredCode c).ctor F
        Semantics.IntrinsicSession.wire r e).frames := by
    show (Semantics.IntrinsicSession.run _ _ _ _ F _ .fresh e r).frames = _
    simp only [Semantics.IntrinsicSession.run]
    split
    · rfl
    · exact (congrArg _ (go_nil _ _ _ _)).trans (List.append_nil _)
  simp only [Semantics.IntrinsicSession.hashed, frames]
  refine List.append_eq_nil_iff.2 ⟨rfl, List.flatMap_eq_nil_iff.2 fun f mem => ?_⟩
  rw [deploy_nil f mem]
  rfl

/-- **Every compilation is ready**, at every bound without resource failure, once the target
parameters create at the deployer and no request follows. -/
theorem ready_at_deployer (F : Fixed) (c : Compilation) (e : SessionEnv) (r : Bound)
    (noFail : r.NoFail) (same : F.createAddress e.deployer e.deployNonce = e.deployer)
    (idle : ∀ h i, e.requests h i = none) :
    (Behaviour.ofLang (spec F).lang ((spec F).ofWorld (loweredWorld c))).Ready e r :=
  ready_of_hashed_nil F _ e r noFail (hashed_nil_at_deployer F c e r same idle)

/-! ## The refutations -/

/-- `Lift` fails at `program` and `target` for every diagram and every compilation. -/
theorem lift_refuted (D : Diagram) (c : Compilation) : ¬ Lift D target program c :=
  lift_refused_address D target program c env (0 : Nat) env_allowed
    (ready_at_deployer target c env _ (transport_noFail D 0) target_at_deployer fun _ _ => rfl)
    target_differs source_deploys

/-- **`SessionLift` holds for no diagram**, under the production fresh-name policy. -/
theorem sessionLift_refuted (D : Diagram) : ¬ SessionLift D := fun lift =>
  let ⟨c, _, _, _, lifted⟩ := lift target unit.env program program_inFragment
  lift_refuted D c lifted

/-- The v1 lowering goal is false. -/
theorem loweringBySimulation_refuted : ¬ Solidity.Goals.loweringBySimulation :=
  fun ⟨_, D, _, _, lift⟩ => sessionLift_refuted D lift

/-- The v2 lowering goal is false. -/
theorem loweringBySimulationV2_refuted : ¬ Solidity.Goals.loweringBySimulationV2 :=
  fun ⟨_, D, _, _, _, lift⟩ => sessionLift_refuted D lift

/-- info: 'Solidity.Examples.RedTeam.Statements.SessionLiftAddress.sessionLift_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sessionLift_refuted
/-- info: 'Solidity.Examples.RedTeam.Statements.SessionLiftAddress.loweringBySimulation_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms loweringBySimulation_refuted
/-- info: 'Solidity.Examples.RedTeam.Statements.SessionLiftAddress.loweringBySimulationV2_refuted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms loweringBySimulationV2_refuted

end Solidity.Examples.RedTeam.Statements.SessionLiftAddress
