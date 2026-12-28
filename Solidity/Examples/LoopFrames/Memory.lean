import Solidity.Calculus.LoopFrames.Tactic
import Solidity.Calculus.LoopFrames.Witness
import Solidity.Calculus.Recursion
import Solidity.Calculus.Closers
import Solidity.Calculus.Surface
import Solidity.Tools.Inspect

/-!
# A loop over a memory array keeps the objects beside it

The root rule has no frame for a body that writes memory (`Prog.frame`).
With `xs[*]` in the frame, `while (i < n) { xs[i] = 0; i = i + 1; }` keeps
`p.balance`, a member of another object.  An element of a second array
`ys` is not kept: `ys` may be `xs`.
-/

namespace Solidity.Examples.LoopFrames.Memory

open Solidity Solidity.LoopFrames

local instance : InContract := ⟨Ledgers⟩

open scoped Scoped

/-- The root rule gives nothing for a body that writes memory. -/
example : memBody.frame.isNone = true := by decide

/-- The locals of `MemΓ`, innermost first. -/
def names : List Var := [.user "p", .user "ys", .user "xs", .user "i", .user "n"]

/-- `uint n; uint i; uint[] memory xs; uint[] memory ys; Account memory p; p.balance = 1;` -/
def setUp : Prog Ledgers [] MemΓ :=
  .cons (.declLocal .uint (.user "n") none) <| .cons (.declLocal .uint (.user "i") none) <|
  .cons (.declMem (.array (.prim .uint)) (.user "xs") none rfl rfl) <|
  .cons (.declMem (.array (.prim .uint)) (.user "ys") none rfl rfl) <|
  .cons (.declMem (.struct "Account") (.user "p") none rfl rfl) <|
  .cons (.assignMem (.field (.var .here rfl) "balance" rfl) (.val (num 1))) .nil

/-- The fact kept below holds in a state a program reaches. -/
example : ∃ σ : State Ledgers MemΓ, memberFact.evalT σ = .ok true := by
  have h : (match Prog.run (State.init Ledgers) setUp with
      | .ok o => isOk (memberFact.evalT o.st) true
      | .error _ => false) = true := by decide +kernel
  cases hr : Prog.run (State.init Ledgers) setUp with
  | error => rw [hr] at h; cases h
  | ok o => rw [hr] at h; exact ⟨o.st, isOk_eq h⟩

/-- **`p.balance == 1` goes past the loop over `xs`**, the invariant silent about
it: the turn is shown by the strategy in every state where the fact holds. -/
theorem fillKeepsMember (σ : State Ledgers MemΓ) (h : memberFact.evalT σ = .ok true) :
    holds σ cdlIn![uint n, uint i, uint[] memory xs, uint[] memory ys, Account memory p]{ [
      /// @custom:key invariant 0 <= i
      while (i < n) { xs[i] = 0; i = i + 1; }; ] p.balance == 1 } := by
  refine loopFrameBox 1 _ (invFml
      (.binop .le rfl rfl (num 0) (loc memI)) []) memCond (B := none) (by intro _ h; cases h) memBody
    (F := xsF) rfl .nil .nil _ σ
    ⟨?_, holds_anon_of_valid (K := memberFact) rfl h (holds_allCtx MemΓ names ?_)⟩
  rotate_left
  · sol_symex
    sol_close
  · exact holds_allCtx MemΓ names (by sol_symex; sol_close) σ

/-- The same as a closed goal, by `core_loop_frame_mem`: the fact is asked for
as one that evaluates (`factNow`), `p` being possibly unset. -/
theorem fillKeepsMemberClosed :
    ⊨ᶠ (.all (.user "n") .uint (.all (.user "i") .uint
      (.bind .box (.user "xs") (.mem (.array (.prim .uint)))
        (.bind .box (.user "ys") (.mem (.array (.prim .uint)))
          (.bind .box (.user "p") (.mem (.struct "Account")) (.imp (factNow 1 memberFact)
            cdlIn![uint n, uint i, uint[] memory xs, uint[] memory ys, Account memory p]{ [
              /// @custom:key invariant 0 <= i
              while (i < n) { xs[i] = 0; i = i + 1; }; ] p.balance == 1 }))))) :
      Fml Ledgers []) := by
  core_loop_frame_mem xsF memberFact names
  · intro σ n i xs ys p h
    exact ⟨h, holds_allCtx MemΓ names (by sol_symex; sol_close) _⟩
  · sol_symex
    sol_close

/-- The loop is the goal's. -/
example : cdlIn![uint n, uint i, uint[] memory xs, uint[] memory ys, Account memory p]{ [
      /// @custom:key invariant true
      while (i < n) { xs[i] = 0; i = i + 1; }; ] true } =
    .modal .box (.cons (plainLoop memCond memBody) .nil) .nil .tt := by rfl

/-! ## Controls -/

/-- `ys[0] == 1` is not kept: `ys` may be `xs`. -/
example : elementFact.kept xsF memBody.locals = false := by decide

/-- A frame of `ys` does not cover a write to `xs`. -/
example : memBody.admits ysF = false := by decide

/-- A frame of storage alone does not cover a write to memory. -/
example : memBody.admits {} = false := by decide

end Solidity.Examples.LoopFrames.Memory
