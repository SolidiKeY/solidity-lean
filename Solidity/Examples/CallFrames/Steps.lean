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

/-- The statement `s`, entered with the parameters `ps`, keeps what is outside `A`. -/
def Keeps {ps Γ : Ctx} (A : LocSet Book ps) (s : Stmt Book ps Γ) : Prop :=
  ∀ (σ : State Book ps) (o : Out Book σ.H Γ), Stmt.run σ s = .ok o →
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
theorem declStorage_keeps (x : Var) : Keeps (ps := Params) [⟨_, .root "archive" rfl⟩]
    (.declStorage (.array (.prim .uint)) x (some (.push (.loc (.root "archive" rfl)) rfl))) :=
  fun σ _ h => (declStorage_sound (A := LocSet.syms [⟨_, .root "archive" rfl⟩]) (R := none)
    ⟨rfl, rfl⟩ (.self σ) _ x _ rfl h).1

/-- `p = archive[1];` over `uint[] storage p` writes nothing. -/
theorem rebind_keeps : Keeps (ps := [.alias (.array (.prim .uint))]) [] (.rebind .here
    (.path (.loc (.index (.arr .dyn) (.loc (.root "archive" rfl)) (.simple (.lit 1 rfl)))))) :=
  fun σ _ h => (rebind_sound (A := []) (R := none) ⟨rfl, rfl⟩ (.self σ) _ _ rfl h).1

/-- `total += w;` writes `total`, in any function. -/
theorem addTotal {ps Γ : Ctx} {σ₀ : State Book ps} {σ : State Book Γ} {α : AbsEnv Book ps Γ}
    (hs : Sync σ₀ σ) (ha : Agree σ₀ Γ α σ.env) (w : Val Book Γ .uint) {o : Out Book σ.H Γ}
    (h : Stmt.run σ (.opAssign .add rfl rfl (.root "total" rfl) w) = .ok o) :
    Kept (LocSet.shapes σ₀ [⟨_, .root "total" rfl⟩]) σ o.st ∧ Agree σ₀ Γ α o.st.env := by
  change TRun.opAssign .add (.root "total" rfl) w σ = .ok o at h
  simp only [TRun.opAssign] at h
  obtain ⟨_, _, h⟩ := tbind_ok_inv h
  exact flowO_store hs ha .add (.root "total" rfl) rfl h

/-- The body `total += w;` of a function `add(uint w)`. -/
def addBody : Prog Book ([] ++ [.val .uint]) [.val .uint] :=
  .cons (.opAssign .add rfl rfl (.root "total" rfl) (.simple (.local .here))) .nil

/-- `add(v);` writes `total`. -/
theorem call_keeps (f : Name) (x : Var) :
    Keeps totalOnly (.call f (.snoc .nil .uint x v) .none addBody) := by
  intro σ o h
  refine (call_sound (A := totalOnly.syms) (β := (some (.local .here), ())) ⟨rfl, rfl⟩ (.self σ)
    (.snoc .nil .uint x v) .none addBody rfl (fun {τ o} hs ha hb => ?_) h).1
  change TRun.seq _ TRun.nil τ = .ok o at hb
  unfold TRun.seq at hb
  split at hb
  · rename_i ho
    cases hb
    exact addTotal hs ha _ ho
  · cases hb

end Solidity.Examples.CallFrames.Steps
