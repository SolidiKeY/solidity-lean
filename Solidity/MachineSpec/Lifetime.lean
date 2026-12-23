import Solidity.MachineSpec.Basic
import Solidity.Calculus.Spec
import Solidity.Semantics.Lifetime

/-!
# A machine over a contract's lifetime

What the goal `Solidity.Goals.machineSpecs` says of a deployed contract: the
state a world is in, the obligations owed, and when a `Lifetime.System` is the
contract's interface.
-/

namespace Solidity.MachineSpec

open Lifetime

variable {C : Contract} {D A : Type}

/-- The clause `e` as a closed formula, compiled as an `invariant` is. -/
def stateFml (C : Contract) (e : SpecExpr) : Except String (Fml C []) := do
  let φ ← e.fml C { storage := .storage, ensures := false, locals := [], result := none }
  φ []

/-- The clause `e` holds in the world `s`. -/
def Sat (s : World C) (e : SpecExpr) : Prop :=
  ∃ φ, stateFml C e = .ok φ ∧ holds s.observe φ

/-- The world `s` is in the state `S`: `VAR == E.S`. -/
def Machine.At (m : Machine) (s : World C) (S : Name) : Prop :=
  Sat s (.binop .eqB m.here (m.state S))

/-- A clause that reads only what a world keeps between transactions: no
transaction field and no transient variable. -/
def Persistent (C : Contract) (e : SpecExpr) : Prop :=
  (∀ x ∈ e.names, x ∉ C.transientRoots) ∧
    e.any (fun | .field (.name b) k => if (EnvKey.ofParts b k).isSome then some true else none
               | _ => none) = false

/-- The generated obligation of `f` exists and is valid; a function marked `skip` has none. -/
def Proved (C : Contract) (f : Name) : Prop :=
  ∃ φ, specObligation C f = .ok φ ∧ Fml.Valid φ

/-- The parameters of `f`, what its obligation assumes besides the invariants
(the value ranges, `msg.value`, also below `2^128` where a payable body reads
it, and the `requires`), and the call it runs. -/
def entry (C : Contract) (f : Name) : Except String ((Γ : NCtx) × Fml C Γ.ctx × Blk C Γ.ctx) := do
  let (facts, stated, _, call, _) ← specPieces C f
  let Γ ← specParams C f
  -- a deployment assumes no invariant, a call states them first
  let requires := if f == "constructor" then stated else stated.drop C.inv.length
  pure ⟨Γ, ← NRead.conj (facts ++ requires) Γ,
    ← SProg.chain Γ.names Γ.ctx call⟩

/-- `f(args);` from `start` ends in the world `t`, for arguments that meet what
`f`'s obligation assumes; `before` is `start` before the payment is booked. -/
def Runs (f : Name) (before start : State C []) (t : World C) : Prop :=
  ∃ Γ pre Γ' P, entry C f = .ok ⟨Γ, pre, Γ', P⟩ ∧
    ∃ (H : HTy) (heap : Heap H) (args : TEnv C H Γ.ctx),
      holds { before with H, heap, env := args } pre ∧
        ∃ o, P.run { start with H, heap, env := args } = .ok o ∧ World.ofState o.st = t

/-- `M` is the interface of `C`: its actions call exactly the functions
`external`, and each successful call or deployment is a run of the function's
body from arguments that meet its `requires`. That the actions cover every
argument and caller of interest is the model's choice, not a premise. -/
structure Interface (M : System C D A) (external : List Name) (fn : A → Name) : Prop where
  lists : ∀ f, f ∈ external ↔ ∃ a, fn a = f
  calls : ∀ s a tx σ t, Lifetime.Reachable M s → s.accepts tx → M.allowCall s a tx →
    s.enter tx = .ok σ → M.run s a tx = .ok t → Runs (fn a) { s.observe with tx } σ t
  deploys : ∀ d tx σ, M.allowDeploy d tx → C.deployT (M.deploy d) tx = .ok σ →
    Runs "constructor" (State.deploy C tx) (State.deploy C tx) (World.ofState σ)

/-- From `s` to `t` along one of `f`'s transitions, or in the same state when
`f` has none. -/
def Machine.Moves (m : Machine) (f : Name) (s t : World C) : Prop :=
  (∃ l ∈ m.linesOf f, ∃ S ∈ l.sources, m.At s S ∧ m.At t l.target) ∨
    m.linesOf f = [] ∧ ∃ S, m.At s S ∧ m.At t S

end Solidity.MachineSpec
