import Solidity.Solkey.Taclets.Loops
import Solidity.Tools.Counterexample
import Solidity.Taclets.Remaining.ComposedCallReceiver.Cut

/-!
# An obligation with its loop unwound, and the walk's `false` leaves

`unwound% f` is the obligation `f` with its one loop invariant read as `LoopAnn.auto`, the
annotation of a loop without a specification, which `whileUnwind` unwinds.  A run ignores
the annotation (`Stmt.run_loop`), so `f` and `unwound% f` hold in the same states by `Iff.rfl`.

`falseLeaves n f` are the leaves of the walk of `⊢ f` whose goal is `false`: where a rule
closed a statement to `false` (`Premise.done false`).
-/

namespace Solidity.Taclets.Remaining.LoopsModifiers

open Solidity Lean Meta Elab ComposedCallReceiver

/-- `unwound% f`: the obligation `f`, its one `LoopAnn.inv` replaced by `LoopAnn.auto`; an
error where `f` has another number of them. -/
elab "unwound% " f:ident : term => do
  let e ← mkConstWithFreshMVarLevels (← realizeGlobalConstNoOverload f)
  let e ← withTransparency .all (reduce e (skipTypes := false) (skipProofs := true))
  let count ← IO.mkRef (0 : Nat)
  let e ← Meta.transform e (pre := fun t => do
    if t.isAppOfArity ``LoopAnn.inv 6 then
      count.modify (· + 1)
      return .done (mkApp2 (mkConst ``LoopAnn.auto) (t.getArg! 0) (t.getArg! 1))
    return .continue)
  unless (← count.get) == 1 do throwError "unwound%: another number of loop invariants than one"
  return e

/-- The leaves of the walk of `⊢ φ` whose goal is `false`, each as a formula. -/
def falseLeaves {C : Contract} (steps : Nat) (φ : Fml C []) : List (Fml C []) :=
  ((leaves steps φ).getD []).filterMap fun l => match l.2.2 with
    | .ff => some (l.2.1.wrap .ff)
    | _ => none

/-- The default storage's state, where `sol_refute` starts. -/
def σ0 : State Solkey.Taclets.Loops [] :=
  ({ st := Storage.init Solkey.Taclets.Loops, args := [] } : Tools.Cand _).tstate _

/-- The argument `n = k`. -/
def nIs (k : Int) : List (Var × Semantics.CallValue) :=
  [(Var.ofName "n", .uint (PrimTy.ofIntD .uint k))]

/-- The walk of `⊢ φ` has one `false` leaf, and it is not valid: its context holds at a state. -/
def Stuck (φ : Fml Solkey.Taclets.Loops []) : Prop :=
  ∃ ψ, falseLeaves 512 φ = [ψ] ∧ ¬ Fml.Valid ψ

/-- `Stuck` from the arguments `vals` at which the leaf fails. -/
theorem Stuck.at {φ : Fml Solkey.Taclets.Loops []} (vals : List (Var × Semantics.CallValue))
    (h : falseLeaves 512 φ = [(falseLeaves 512 φ).headD .tt])
    (hf : Fml.eval3Peel (fun p => [p.dflt]) vals σ0 ((falseLeaves 512 φ).headD .tt) = .ff) :
    Stuck φ :=
  ⟨_, h, Fml.not_valid_of_eval3Peel vals σ0 hf⟩

end Solidity.Taclets.Remaining.LoopsModifiers
