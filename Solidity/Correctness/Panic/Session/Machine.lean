import Solidity.Correctness.Panic.Session.Iterate
import Solidity.Correctness.Panic.Session.Step

/-!
# The panic-carrying session

The counterpart of `Semantics.IntrinsicSession.spec` and `view` whose requests and deployment are
the panic-carrying ones of `Session/Step.lean`, iterated by `Session/Iterate.lean`. Session starts,
environments, bounds, typed worlds and stored keys are the current ones.

An uncovered result (a return decoder that halts with the codeless `THalt.panic`) has no outcome
bytes. As with exhaustion and divergence, the session then stops: no event, no further world, no
final observation, and the frame is recorded.

**Preimages are a parameter.** `P code f` stands for what the frame `f` hashes when its body runs
with the panic-carrying runner. The current `Frame.inputs` replays the current interpreter, and
`P` is not instantiated here. No theorem below assumes anything of it, so none can detect a
wrong `P`.
-/

namespace Solidity.Correctness.Panic.Session

open Solidity.Roadmap
open Solidity.Semantics.IntrinsicSession (Bound Bound.upto Start Frame Run catalog)
open Solidity.Semantics.IntrinsicStorage (Inputs)
open Solidity.Goals.IntrinsicSession (Code TypedWorld View Good)

/-- What an executed frame hashes: its slots, and all its preimages. -/
abbrev Preimages := (code : Code) → Frame (catalog code.contracts) → Inputs

variable (P : Preimages) (F : Fixed)

/-- The session of `x` through `k` actions, whose frames fail as the bound `r` says. -/
noncomputable def reach (x : Start) (r : Bound) (e : SessionEnv) (k : Nat) :
    Reached x.code.contracts :=
  iterate e (step F x.code r e) (deploy F x.code r e) x.world k

/-- **The run of a session start**, through the bound's horizon. -/
noncomputable def runOf (x : Start) (e : SessionEnv) (r : Bound) : Run x.code.contracts :=
  (reach F x r e r.horizon).run

/-- The keys the resumed world stores, then the chosen preimages of every executed frame. -/
noncomputable def preimages (get : Inputs → List Bytes) (x : Start) (e : SessionEnv) (r : Bound) :
    List Bytes :=
  x.stored ++ (runOf F x e r).frames.flatMap fun f => get (P x.code f)

variable {F} {x : Start} {e : SessionEnv} {r r' : Bound}

/-- The horizon apart, a session reads the bound's failures only. -/
theorem reach_bound (dep : r.deployFails = r'.deployFails) (same : r.fails = r'.fails) :
    reach F x r e = reach F x r' e := by
  funext k
  rw [reach, reach, step_bound same, deploy_bound dep]

/-- **A larger bound extends the run** in its prefix, worlds and frames. -/
theorem runOf_mono (le : r ≤ r') : (runOf F x e r).Le (runOf F x e r') := by
  rw [runOf, runOf, reach_bound le.2.1 le.2.2]
  exact iterate_mono le.1

variable (F)

/-- **The language of panic-carrying sessions**: the counterpart of `IntrinsicSession.lang`. -/
noncomputable def lang : Lang Event Outcome where
  Prog := Start
  Env := SessionEnv
  Res := Bound
  resLE := inferInstance
  Allowed := SessionEnv.Allowed
  Admissible := Bound.Admissible
  sem x e r := (runOf F x e r).pfx
  consistent _ _ _ _ le := (runOf_mono le).1
  Forward x e r := r.NoFail ∧ distinctCount (preimages P F Inputs.hashed x e r) < hashBound
  Guard x e r :=
    HashPremise F (preimages P F Inputs.hashed x e r) (preimages P F Inputs.slots x e r)

/-- **The panic-carrying session**: the counterpart of `IntrinsicSession.spec`. -/
noncomputable def spec : IntrinsicSpec where
  World := Start
  lang := lang P F
  ofWorld x := x
  worlds x e r := (runOf F x e r).worlds.map fun w => ⟨x.code, .boundary w⟩
  fixed := F
  session e := e
  ofSession e := e
  session_of _ := rfl
  of_session _ := rfl
  allowed_iff _ := Iff.rfl
  NoFail := Bound.NoFail
  hashed := preimages P F Inputs.hashed
  slotHashed := preimages P F Inputs.slots
  forward_iff _ _ _ := Iff.rfl
  guard_iff _ _ _ := Iff.rfl

/-- The session of `x` in `e` stands at the typed world `t` after `n` completed actions and exactly
the history `h`, no frame failing for lack of resources. -/
def Boundary (x : Start) (e : SessionEnv) (h : List Event) (n : Nat) (t : TypedWorld) : Prop :=
  ∃ w, t = ⟨x.code, w⟩ ∧
    At e (step F x.code (.upto 0) e) (deploy F x.code (.upto 0) e) x.world h n w

/-- **The view of the panic-carrying session**: the current typed worlds, starts and stored keys,
and the boundaries of the new run. -/
noncomputable def view : View (spec P F) where
  typed := Start.typed
  initial := Start.initial
  resume := Start.resume
  stored t := Semantics.IntrinsicStorage.stored t.world
  Boundary := Boundary F

variable {P F}

/-- A bound without resource failure runs the session of `Boundary` through its horizon. -/
theorem runOf_good (good : Good (spec P F) r) :
    runOf F x e r = (reach F x (.upto 0) e r.horizon).run := by
  rw [runOf, reach_bound (r' := .upto 0) good.2.1 (funext good.2.2)]

end Solidity.Correctness.Panic.Session
