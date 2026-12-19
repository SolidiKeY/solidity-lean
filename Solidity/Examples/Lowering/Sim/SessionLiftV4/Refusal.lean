import Solidity.Correctness.Lowering.Sim.SessionLiftV4.HashFree
import Solidity.Source.SessionExamples

/-! The refusals of `SessionLiftV4` on the `spin` contract of
`Solidity.Source.SessionExamples`: its Source deployment succeeds at
`toyFixed`'s address (checked by `#guard`, compiled code), which is the premise
both refusals read. -/
namespace Solidity.Examples.Lowering.Sim.SessionLiftV4

open Solidity.Source Solidity.Source.SessionExamples
open Solidity.Correctness.Lowering.Sim
open Solidity.Correctness.Lowering.Sim.SessionLiftV4
open Solidity.Goals.Shrink.Lowering
open Solidity.Roadmap (SessionEnv Event)

/-- `envSpin` without requests: the session ends after the deployment. -/
def envIdle : SessionEnv := { envSpin with requests := fun _ _ => none }

/-- Whether the Source session at horizon `n` leads with a successful
deployment at the program's own address. -/
def deploysAtOwn (env : SessionEnv) (n : Nat) : Option Bool :=
  elabSpin.map fun el =>
    match (sessionAtEvents (progSpin el) env n).events with
    | .deploy d v a (.success _) (some at_) :: _ =>
      d == env.deployer && v == env.deployValue && a == env.deployArgs &&
        at_ == (progSpin el).fixed.createAddress env.deployer env.deployNonce
    | _ => false

#guard deploysAtOwn envIdle 30 == some true
#guard deploysAtOwn envSpin 30 == some true

/-- The silent compilation of any contract is refused by `diagramV4` on `spin`. -/
example (el : Elaborated) (F : Roadmap.Fixed) (C : Contract) (e : SessionEnv) (n : Nat)
    (allowed : e.Allowed) {d : Roadmap.Bytes} {rest : List Event}
    (deploys : ((sourceLangEvents el.res.env).sem (progSpin el) e n).events =
      deployEvent e (.success d) (some ((progSpin el).fixed.createAddress e.deployer e.deployNonce)) ::
        rest) :
    ¬ Lift diagramV4 F (progSpin el) (silent C) :=
  lift_refused_silent diagramV4 F (progSpin el) C e n allowed deploys

/-- With target parameters whose deployment address differs from `toyFixed`'s,
every ready compilation is refused by `diagramV4` on `spin`. -/
example (el : Elaborated) (F : Roadmap.Fixed) (c : Compilation) (e : SessionEnv) (n : Nat)
    (allowed : e.Allowed)
    (ready : (Roadmap.G49Final.Behaviour.ofLang (Semantics.IntrinsicSession.spec F).lang
      ((Semantics.IntrinsicSession.spec F).ofWorld (loweredWorld c))).Ready e (transport diagramV4 n))
    (differ : F.createAddress e.deployer e.deployNonce ≠ (progSpin el).fixed.createAddress e.deployer e.deployNonce)
    {d : Roadmap.Bytes} {rest : List Event}
    (deploys : ((sourceLangEvents el.res.env).sem (progSpin el) e n).events =
      deployEvent e (.success d) (some ((progSpin el).fixed.createAddress e.deployer e.deployNonce)) :: rest) :
    ¬ Lift diagramV4 F (progSpin el) c :=
  lift_refused_address diagramV4 F (progSpin el) c e n allowed ready differ deploys

/-- Any name-matching compilation puts `spin` in the fragment through its
silent compilation, so `SessionLift` reaches `spin`. -/
example [FreshNames] (el : Elaborated) (c : Compilation) (names : c.Names (progSpin el)) :
    InFragment (progSpin el) :=
  ⟨silent c.C, silent_names names, silent_accepted c.C⟩

/-- `sessionLift_hashes` applies to `spin`: its witness under `SessionLift
diagramV4` is a lifting compilation (whose hash obligations it also states). -/
example (lift : letI : FreshNames := productionNames; SessionLift diagramV4)
    (el : Elaborated) (F : Roadmap.Fixed)
    (fragment : letI : FreshNames := productionNames; InFragment (progSpin el)) :
    letI : FreshNames := productionNames
    ∃ c : Compilation, Lift diagramV4 F (progSpin el) c := by
  obtain ⟨c, -, -, -, lifted, -⟩ := sessionLift_hashes lift F _ (progSpin el) fragment
  exact ⟨c, lifted⟩

end Solidity.Examples.Lowering.Sim.SessionLiftV4
