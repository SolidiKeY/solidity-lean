import Solidity.Correctness.Panic.SessionLaw

/-!
# Checks: the panic-carrying session law

One contract, one funded sender and one payable entry. Every body first writes `x = 7`, so
the failing ones also show the rollback. Panic data is compared with its 36 literal bytes.

Limits (H12616). The bodies here are intrinsic programs, not compiled source. With the
present compilation, the overflow of a type narrower than 256 bits, a failed enum conversion
and the text of a revert still differ from the source. The law shows what the runner
halts with; it does not repair the compilation.
-/

namespace Solidity.Examples.Panic.SessionLaw

open Solidity.Correctness.Panic.SessionLaw
open Solidity.ContractWorld (World Handle Entry Context Address)
open Solidity.Roadmap (Bytes Outcome)

/-- `contract C { uint256 x; }`. -/
def C : Contract := { vars := [("x", .prim .uint)] }

def x : Loc C [] (.prim .uint) := .root "x" rfl
abbrev lit (n : Int) (h : PrimTy.uint.inRange n = true) : Val C [] .uint := .simple (.lit n h)

/-- `x = 7;`, a write every failing body below makes first. -/
def write : Stmt C [] [] := .assign x (.val (lit 7 (by decide)))

/-- `x = 7; x = type(uint256).max + 1;` -/
def overflow : Prog C [] [] :=
  .cons write (.cons (.assign x (.val (.binop .add rfl rfl
    (lit (2 ^ 256 - 1) (by decide +kernel)) (lit 1 (by decide))))) .nil)

/-- `x = 7; assert(false);` -/
def failedAssert : Prog C [] [] := .cons write (.cons (.assert (.simple (.bool false))) .nil)

/-- `x = 7; revert();` -/
def reverts : Prog C [] [] := .cons write (.cons .revert .nil)

/-- `x = 7;` -/
def succeeds : Prog C [] [] := .cons write .nil

def self : Address := ⟨⟨1, by decide⟩, by decide +kernel⟩
def user : Address := ⟨⟨2, by decide⟩, by decide +kernel⟩
def target : Handle () := ⟨self⟩

/-- `C` at `self`, and `user` holding 100. -/
def world : World fun _ : Unit => C where
  accounts a := if a = self then some ⟨(), Storage.init C⟩ else none
  funds a := if a = user then ⟨100, by decide⟩ else ⟨0, by decide⟩

/-- `user` sends 3 with the call. -/
def ctx : Context := { sender := user, mode := .ordinary ⟨3, by decide⟩ }

/-- A payable entry returning the byte 42. -/
def entry (body : Prog C [] []) : Entry C Bytes := ⟨[], body, fun _ => .ok [42], true⟩

def run (body : Prog C [] []) : World (fun _ : Unit => C) × FrameResult Bytes :=
  transact world fun w => call w target (entry body) ctx

/-- `Panic(uint256)`: the selector, 31 zero bytes and the code. -/
def panicBytes (code : UInt8) : Bytes :=
  [0x4e, 0x48, 0x7b, 0x71, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, code]

/-- `x` as stored at `self`. -/
def stored (w : World fun _ : Unit => C) : Option Int :=
  (w.storage? target).bind fun st =>
    (Semantics.Panic.value { State.init C with storage := st } (.read x)).toOption.map (·.val)

/-- What a transaction leaves: `x`, and the balances of `self` and `user`. -/
def left (w : World fun _ : Unit => C) : Option Int × Int × Int :=
  (stored w, (w.funds self).val, (w.funds user).val)

example : left world = (some 0, 0, 100) := by decide +kernel

/-! ## Transactions -/

/-- A checked overflow: `Panic(0x11)`, and the write is rolled back. -/
example : Matches (run overflow).2 (.revert (panicBytes 0x11)) ∧
    left (run overflow).1 = (some 0, 0, 100) := by decide +kernel

/-- A failed assertion: `Panic(0x01)`. -/
example : Matches (run failedAssert).2 (.revert (panicBytes 0x01)) ∧
    left (run failedAssert).1 = (some 0, 0, 100) := by decide +kernel

/-- A plain revert has no data. -/
example : Matches (run reverts).2 (.revert []) ∧
    left (run reverts).1 = (some 0, 0, 100) := by decide +kernel

/-- A success returns its data and commits storage and funds. -/
example : Matches (run succeeds).2 (.success [42]) ∧
    left (run succeeds).1 = (some 7, 3, 97) := by decide +kernel

/-- The panic bytes are the encoder's, and the overflow has no other outcome: in particular
not the empty revert. -/
example : panicBytes 0x11 = Semantics.encodePanic 0x11 ∧ (panicBytes 0x11).length = 36 ∧
    ¬ Matches (run overflow).2 (.revert []) := by decide +kernel

/-- An exhausted body has no outcome. -/
example : ¬ ∃ out, Matches (run (.cons .assumeFalse .nil)).2 out := by
  rw [exists_matches]
  decide +kernel

/-- The transaction of an entry whose return decoder halts with the codeless `THalt.panic`. -/
def uncoded : FrameResult Bytes :=
  (transact world fun w => call w target ⟨[], succeeds, fun _ => .error .panic, true⟩ ctx).2

/-- It completed, but is outside the fragment and has no outcome. -/
example : completed uncoded = true ∧ ¬ ∃ out, Matches uncoded out := by
  rw [exists_matches]
  decide +kernel

/-- An overflow in the return decoder, not in the body, shows the empty revert: the decoder
runs in the current semantics, which keeps no code. -/
example : Matches (transact world fun w => call w target ⟨[], succeeds, fun σ =>
      ((Val.binop .add rfl rfl (lit (2 ^ 256 - 1) (by decide +kernel)) (lit 1 (by decide)) :
        Val C [] .uint).evalT σ).map fun _ => [42], true⟩ ctx).2 (.revert []) := by
  decide +kernel

/-! ## Creations -/

def fresh : Address := ⟨⟨3, by decide⟩, by decide +kernel⟩

/-- `user` deploys `C` at `fresh` with the constructor `ctor` and no value. -/
def deploy (ctor : Prog C [] []) : World (fun _ : Unit => C) × FrameResult (Handle ()) :=
  transact world fun w => create w () fresh ctor { sender := user }

/-- An overflow in the constructor: `Panic(0x11)`, no address, nothing installed. -/
example : MatchesCreation (deploy overflow).2 (.revert (panicBytes 0x11)) none ∧
    ((deploy overflow).1.accounts fresh).isNone = true := by decide +kernel

/-- A successful creation shows its address and installs the constructor's storage. -/
example : MatchesCreation (deploy succeeds).2 (.success []) (some ⟨3, by decide +kernel⟩) ∧
    ((deploy succeeds).1.accounts fresh).isSome = true := by decide +kernel

end Solidity.Examples.Panic.SessionLaw
