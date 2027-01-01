import Solidity.Correctness.Panic.Session

/-!
# Checks: the panic-carrying step and session

One contract with a word `x`, deployed with `x = 7`. In the world the deployment left, a request
that writes `x` and overflows shows the 36 literal bytes of `Panic(0x11)` and changes nothing, and
a request that adds 1 to `x` returns 8. An entry whose return decoder halts with the codeless
`THalt.panic` shows no event and stops the session. The same requests then run as whole sessions.

Limits (H12616). The bodies here are intrinsic programs, not compiled source. With the present
compilation, the overflow of a type narrower than 256 bits, a failed enum conversion and the text
of a revert still differ from the source. The step shows what the runner halts with; it does
not repair the compilation.
-/

namespace Solidity.Correctness.Panic.Session.Checks

open Solidity.Roadmap
open Solidity.Semantics.IntrinsicSession (StepOut)
open Solidity.Goals.IntrinsicSession (Code)

/-! ## One contract -/

/-- `contract C { uint256 x; }`. -/
def C : Contract := { vars := [("x", .prim .uint)] }

def x : Loc C [] (.prim .uint) := .root "x" rfl
abbrev lit (n : Int) (h : PrimTy.uint.inRange n = true) : Val C [] .uint := .simple (.lit n h)

/-- `x = 7;` -/
def ctor : Prog C [] [] := .cons (.assign x (.val (lit 7 (by decide)))) .nil

/-- `x = 5; x = type(uint256).max + 1;` -/
def overflow : Prog C [] [] :=
  .cons (.assign x (.val (lit 5 (by decide)))) (.cons (.assign x (.val (.binop .add rfl rfl
    (lit (2 ^ 256 - 1) (by decide +kernel)) (lit 1 (by decide))))) .nil)

/-- `x = x + 1;` -/
def increment : Prog C [] [] :=
  .cons (.assign x (.val (.binop .add rfl rfl (.read x) (lit 1 (by decide))))) .nil

/-- The word `x` as return data. -/
def result (σ : State C []) : TRes Bytes :=
  ((Val.read x).evalT σ).map fun v => Semantics.wordBytes v.val.toNat

/-- The code: the input selects the entry. Input 2 has a decoder without a panic code. -/
def code : Code where
  contracts := [C]
  main := 0
  roles _ := .contractCode
  ctor k _ := match k with | ⟨0, _⟩ => some ctor
  entry k input := match k with
    | ⟨0, _⟩ => match input with
      | [0] => some ⟨[], overflow, result, false⟩
      | [1] => some ⟨[], increment, result, false⟩
      | [2] => some ⟨[], increment, fun _ => .error .panic, false⟩
      | _ => none

/-- Fixed parameters with a constant hash, so that every created address is `self`. -/
def F : Fixed where
  evm := { Evm.withKeccak with keccak := fun _ => 5, keccak_lt := fun _ => by decide }
  ledger bal _ a := bal a
  regionLen := 1
  rootSlots := 1

def self : Address := ⟨5, by decide +kernel⟩
def user : Address := ⟨2, by decide +kernel⟩

/-- `user` deploys and then sends one request for each input. -/
def env (inputs : List Bytes) : SessionEnv where
  deployer := user
  deployNonce := 0
  deployValue := 0
  deployArgs := []
  balance _ := 0
  hasCode _ _ := false
  requests _ n := inputs[n]?.map fun input => .request ⟨user, self, 0, 0, input⟩
  callee _ := .answer (.success [])

example (inputs : List Bytes) : (env inputs).Allowed :=
  ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl⟩

/-- `Panic(uint256)` with code 0x11: the selector, 31 zero bytes and the code. -/
def panic11 : Bytes :=
  [0x4e, 0x48, 0x7b, 0x71, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x11]

/-- `x` as stored at `self`. -/
def stored (w : ContractWorld.World code.catalog) : Option Int :=
  (w.storage? (k := ⟨0, by decide⟩)
    ⟨Lowering.V08.EnvironmentProjection.liftAddress self⟩).bind fun st =>
      ((Val.read x).evalT { State.init C with storage := st }).toOption.map (·.val)

/-- The deployment and the event of a request. -/
def deployed : Event := .deploy user 0 [] (.success []) (some self)
def sent (input : Bytes) (out : Outcome) : Event := .tx user self 0 0 input out

/-! ## Its steps -/

/-- The deployment. -/
noncomputable def first : StepOut code.catalog := deploy F code (.upto 3) (env [])

/-- The request with `input` in the world the deployment left. -/
noncomputable def after (input : Bytes) : StepOut code.catalog :=
  step F code (.upto 3) (env [input]) [deployed] 0 first.world (.request ⟨user, self, 0, 0, input⟩)

/-- The deployment shows its event and leaves `x = 7`. -/
example : first.events = [deployed] ∧ first.stops = false ∧ stored first.world = some 7 := by
  decide +kernel

/-- **The overflow shows its 36 bytes** and changes nothing, though the body wrote 5 first. -/
example : panic11.length = 36 ∧ (after [0]).events = [sent [0] (.revert panic11)] ∧
    (after [0]).stops = false ∧ stored (after [0]).world = some 7 := by
  decide +kernel

/-- A success returns 8 and stores it. -/
example : (after [1]).events = [sent [1] (.success (List.replicate 31 0 ++ [8]))] ∧
    stored (after [1]).world = some 8 := by
  decide +kernel

/-- **A result without a panic code is not shown**: the session stops, its frame recorded. -/
example : (after [2]).events = [] ∧ (after [2]).stops = true ∧ stored (after [2]).world = some 7 ∧
    (after [2]).frames.length = 1 := by
  decide +kernel

/-! ## Whole sessions -/

/-- The session that deploys and then sends `inputs`, observed past its last request. -/
noncomputable def session (inputs : List Bytes) : Semantics.IntrinsicSession.Run code.contracts :=
  runOf F (.initial code) (env inputs) (.upto (inputs.length + 1))

/-- **One session**: the deployment, the overflow with its 36 bytes, and a later success that
returns 8 because the failed request left `x = 7`. -/
example : (session [[0], [1]]).pfx.events =
      [deployed, sent [0] (.revert panic11), sent [1] (.success (List.replicate 31 0 ++ [8]))] ∧
    (session [[0], [1]]).pfx.final = some (.success (List.replicate 31 0 ++ [8])) ∧
    (session [[0], [1]]).worlds.map stored = [some 7, some 7, some 8] ∧
    (session [[0], [1]]).frames.length = 3 := by
  decide +kernel

/-- **A result without a panic code ends the session** with no final observation: the later request
is not run, and the frame that halted is the last one recorded. -/
example : (session [[2], [1]]).pfx.events = [deployed] ∧
    (session [[2], [1]]).pfx.final = none ∧
    (session [[2], [1]]).worlds.map stored = [some 7] ∧
    (session [[2], [1]]).frames.length = 2 := by
  decide +kernel

/-! ## The shared laws are the current ones -/

/-- Every field of `SharedLaws` is the field of that name of the current law. -/
example {F : Fixed} {I : IntrinsicSpec} {V : Goals.IntrinsicSession.View I}
    (current : Goals.IntrinsicSession.Laws F I V) : SharedLaws F I V := { current with }

/-! ## The axioms of the laws of a step and of the session -/

section Axioms

/-- info: 'Solidity.Correctness.Panic.Session.outcomeOf_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms outcomeOf_none

/-- info: 'Solidity.Correctness.Panic.Session.step_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms step_bound

/-- info: 'Solidity.Correctness.Panic.Session.deploy_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms deploy_bound

/-- info: 'Solidity.Correctness.Panic.Session.step_silent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms step_silent

/-- info: 'Solidity.Correctness.Panic.Session.step_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms step_call

/-- info: 'Solidity.Correctness.Panic.Session.step_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms step_fails

/-- info: 'Solidity.Correctness.Panic.Session.deploy_shows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms deploy_shows

/-- info: 'Solidity.Correctness.Panic.Session.deploy_create' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms deploy_create

/-- info: 'Solidity.Correctness.Panic.Session.deploy_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms deploy_fails

/-- info: 'Solidity.Correctness.Panic.Session.view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms view

/-- info: 'Solidity.Correctness.Panic.Session.runOf_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms runOf_good

/-- info: 'Solidity.Correctness.Panic.Session.iterate_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms iterate_current

end Axioms

end Solidity.Correctness.Panic.Session.Checks
