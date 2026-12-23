import Solidity.Calculus.CallFrames.Stmts
import Solidity.Calculus.WalkSyntax

/-!
# One statement, framed

Statements over `uint i, uint v`, run where the function is entered: each
keeps every location outside the set the check accepts it for.
-/

namespace Solidity.Examples.CallFrames.Steps

open Solidity.CallFrames

/-- A total, a log and its archive. -/
def Book : Contract := contract!{
  uint total;
  uint[] log;
  uint[][] archive;
}

/-- `uint i, uint v`, the innermost first. -/
abbrev Params : Ctx := [.val .uint, .val .uint]

/-- `v`. -/
def v : Val Book Params .uint := .simple (.local .here)

/-- `log`, as an expression. -/
def log {Γ : Ctx} : SPath Book Γ (.array (.prim .uint)) := .loc (.root "log" rfl)

/-- `total`, as a target. -/
def total : OpLoc Book Params .uint := .root "total" rfl

/-- `assignable total;`. -/
def totalOnly : LocSet Book Params := [⟨_, .root "total" rfl⟩]

/-- `assignable log;`. -/
def logOnly : LocSet Book Params := [⟨_, .root "log" rfl⟩]

/-- The statement `s`, entered with the parameters, keeps what is outside `A`. -/
def Keeps (A : LocSet Book Params) {Γ : Ctx} (s : Stmt Book Params Γ) : Prop :=
  ∀ (σ : State Book Params) (o : Out Book σ.H Γ), Stmt.run σ s = .ok o →
    Kept (LocSet.shapes σ A) σ o.st

/-- `v = total++;` writes `total`. -/
theorem assignIncDec_keeps : Keeps totalOnly (.assignIncDec .here .postInc rfl total rfl) :=
  fun σ _ h => (assignIncDec_sound (R := none) ⟨rfl, rfl⟩ (.self σ) _ _ total rfl h).1

/-- `v = log.push();` writes `log`, its length too. -/
theorem assignLocalPush_keeps : Keeps logOnly (.assignLocalPush .here log) :=
  fun σ _ h => (assignLocalPush_sound (R := none) ⟨rfl, rfl⟩ (.self σ) _ log rfl h).1

/-- `log.push() += v;`. -/
theorem pushOpAssign_keeps : Keeps logOnly (.pushOpAssign .add rfl rfl log v) :=
  fun σ _ h => (pushOpAssign_sound (R := none) ⟨rfl, rfl⟩ (.self σ) _ log v rfl h).1

/-- `log.push()++;`. -/
theorem pushIncDec_keeps : Keeps logOnly (.pushIncDec .postInc rfl log) :=
  fun σ _ h => (pushIncDec_sound (R := none) ⟨rfl, rfl⟩ (.self σ) _ log rfl h).1

/-- `uint x = v;` writes nothing. -/
theorem declLocal_keeps (x : Var) : Keeps [] (.declLocal .uint x (some v)) :=
  fun σ _ h => (declLocal_sound (A := []) (R := none) ⟨rfl, rfl⟩ (.self σ) _ x _ rfl h).1

/-- `uint[] storage p = archive.push();` writes `archive`. -/
theorem declStorage_keeps (x : Var) : Keeps [⟨_, .root "archive" rfl⟩]
    (.declStorage (.array (.prim .uint)) x (some (.push (.loc (.root "archive" rfl)) rfl))) :=
  fun σ _ h => (declStorage_sound (A := LocSet.syms [⟨_, .root "archive" rfl⟩]) (R := none)
    ⟨rfl, rfl⟩ (.self σ) _ x _ rfl h).1

end Solidity.Examples.CallFrames.Steps
