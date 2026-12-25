import Solidity.Backend.CompilerEndpoint
import Solidity.Backend.Payments.EntrySuccess
import Solidity.Calculus.Closers
import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.Surface
import Solidity.Hash.CompilerCorrect
import Solidity.Syntax.Splice

/-!
# Compiler hunt: storage offsets that pass `2^256`

## 1. An entry of a large mapping value is the word of another variable (`Wrap`)

**Claim.** `Solidity/Evm/Machine.lean:33`: two storage slots are equal only when they are the same
term, "the assumption solc makes". So a program accepted by `Compiler.compile` leaves in `c` what
the typed run leaves there, and `⟨ c = 5; m[0][K] = 7; ⟩ c == 5` is derivable.

**Culprit.** `Solidity/Evm/Machine.lean:106` (`Slot.add`) adds an offset without reducing it modulo
`2^256` ("unbounded", `:35`), and `inFrag` bounds the length of a fixed array and the offset of a
member, not the base plus the offset. This is no hash collision: `keccak256(0,0) + K = 2^256 + 1`.

**Outside source.** solc 0.8.38 accepts the contract, with the warning that the array type "covers a
large part of storage and thus makes collisions likely". Its code (legacy and via-IR,
optimizer off), run on `@ethereumjs/evm` (Osaka), reverts at `require(c == 5)`; without the `require`, slot 1 holds 7.

**Witness.** `accepted`, `symbolic_run`, `typed_run` and `calculus` are the model's answer;
`one_word`, `numeric_revert` and `numeric_store` are the EVM's, from the repository's own numeric
machine and Keccak. `compiler_endpoint_correct` stays true: it speaks of the symbolic machine.
`compiler_correct_collisionFree` is not refuted, by an argument not proved here: a region bound
of at most `K` fails its `Ready`, a larger one makes the regions meet and fails its hash premise.
The missing wrap-around is already recorded for the machine (R34 in
`docs/feature-work/roadmap-g04-restrictions.md`, `slot_add_wrap_mismatch` in
`Bridge/SolidityBridge/ExternalEvm/Obstructions.lean`); new here are an accepted program and a
derivable sequent that are false on the EVM.

**Suggested fix.** Refuse in `inFrag` a contract with a type that solc warns about (`2^64` slots or
more), and list the assumption for the calculus in `docs/solc-alignment.md`.

## 2. A contract larger than storage is compiled (`Oversized`)

**Claim.** `Solidity/Evm/Layout.lean:7`: the layout is "what solc does", so an accepted contract is
one that solc lays out.

**Culprit.** `inFrag` checks `offsetIn` of a member and the length of a fixed array against `W`, not
`rootSlot` nor the size of the contract. **Outside source.** solc 0.8.38 rejects the contract:
"Contract requires too much storage."

**Witness.** `d` is given the slot `2^256`, which no EVM word names; its word is that of `c`, and
the numeric machine reverts where the symbolic one succeeds. **Suggested fix.** Refuse a contract
of `W` slots or more, as solc does.

## 3. The static check skips the frame on the core branch (`Frame`)

**Claim.** `Solidity/Backend/CompilerEndpoint.lean:30`: `staticRefused` checks "the array bound `L`
against `Lmax`, the locals and the reserved frame on every branch".

**Culprit.** `Solidity/Backend/Passes/WholeProgram/Refusal.lean:39`: the `core` arm checks `L` only.
The check is sound, since the core `Input` does not read `frame` either: the text is wrong, not the
theorem. `Refusal.lean:88` already excepts `core`, `referenceArrays` and `fixedMemory` from the
reserved frame, but says that their `Input` bounds the locals, which the core one does not.

**Witness.** A program that reserves one cell passes with `frame = 0`, and the fresh world is an
accepted input there. **Suggested fix.** Correct both docstrings: `core` checks `L`
alone, `referenceArrays` and `fixedMemory` no reserved frame.
-/

namespace Solidity.HuntBackendCompiler

open Solidity.Evm Solidity.Goals.HashContract

/-- What a successful symbolic run leaves in two slots. -/
def held (s t : Slot) : Evm.Out → Option (Nat × Nat)
  | .ok m _ => some (m.store s, m.store t)
  | _ => none

/-- The numeric machine's parameters, with the repository's Keccak-256. -/
def F : Roadmap.Fixed := ⟨Roadmap.Evm.withKeccak, fun bal _ a => bal a, 1, 2⟩

def world : Machine := Machine.init (fun _ => 0) (wmod 0)

/-- The numeric machine after at most `n` steps from the fresh world. -/
noncomputable def numeric (n : Nat) (code : List Instr) : Cursor Numeric :=
  Hash.CompilerCorrect.producer.numeric F n code (project F (fun _ => wmod 0) world)

def reverted : Cursor Numeric → Bool
  | .halted .revert => true
  | _ => false

/-- The word a successful numeric run leaves at `a`. -/
def left (a : Nat) : Cursor Numeric → Option Nat
  | .halted (.ok m _) => some (m.store (wmod a)).val
  | _ => none

/-- A symbolic run that succeeds comes from a typed run that succeeds. -/
theorem typed_of_run {C : Contract} {Γ : Ctx} {P : Prog C [] Γ} {s t : Slot} {p : Nat × Nat}
    (hP : (inFragP (Frag.init []) P).isSome = true) (hL : Prog.pushes P < Lmax)
    (h : held s t (run (compileProg 0 P) world) = some p) :
    ∃ o, Prog.run (freshT C 0 W_pos (wmod 0)) P = .ok o := by
  obtain ⟨_, hF⟩ := Option.isSome_iff_exists.mp hP
  rcases compile_storage hF hL 0 W_pos (fun _ => 0) (wmod 0) rfl with
    ⟨o, _, ho, _⟩ | ⟨_, hr⟩ | ⟨_, hr, _⟩ | ⟨_, hr | ⟨_, hr⟩⟩
  · exact ⟨o, ho⟩
  all_goals
    rw [world, hr] at h
    cases h

namespace Wrap

def C : Contract := contract!{
  mapping(uint =>
    uint[115792089237316195423570985008687907853269984665640564039457584007913129639935]) m;
  uint c; }

/-- `c = 5; m[0][K] = 7;` -/
def Q := (sol[C]{
  c = 5;
  m[0][37453343090079225298870253283504062431675071153813376750865614837522423455820] = 7; } :
  Prog C [] _)

/-- `Q`, then `require(c == 5);` -/
def P := (sol[C]{
  c = 5;
  m[0][37453343090079225298870253283504062431675071153813376750865614837522423455820] = 7;
  require(c == 5); } : Prog C [] _)

/-- The slot of `c`, and that of `m[0][K]`. -/
def cSlot : Slot := .root 1
def entry : Slot := .hash (wmod 0) (.root 0)
  37453343090079225298870253283504062431675071153813376750865614837522423455820

theorem accepted : (Compiler.compile 0 (Frag.init []) P).isSome = true := by decide +kernel

/-- Actual: the compiled code succeeds, with `5` in `c` and `7` in the entry. -/
theorem symbolic_run : held cSlot entry (run (compileProg 0 P) world) = some (5, 7) := by
  decide +kernel

/-- Actual: the typed run succeeds too. -/
theorem typed_run : ∃ o, Prog.run (freshT C 0 W_pos (wmod 0)) P = .ok o :=
  typed_of_run (by decide +kernel) (by decide +kernel) symbolic_run

local instance : InContract := ⟨C⟩
open scoped Scoped in
/-- Actual: the calculus derives that `c` keeps its value, from every state. -/
theorem calculus : ⊢ dl!{ ⟨ c = 5;
    m[0][37453343090079225298870253283504062431675071153813376750865614837522423455820] = 7; ⟩
    c == 5 } := by sol_prove

/-- Expected: both slots are the storage word `1`. -/
theorem one_word : cSlot ≠ entry ∧ address F cSlot = wmod 1 ∧ address F entry = wmod 1 := by
  decide +kernel

/-- Expected: with word addresses the same code reverts at the `require`, as solc's does. -/
theorem numeric_revert : reverted (numeric 40 (compileProg 0 P)) = true := by decide +kernel

/-- Expected: without the `require` it leaves `7` in `c`. -/
theorem numeric_store : left 1 (numeric 40 (compileProg 0 Q)) = some 7 := by decide +kernel

end Wrap

namespace Oversized

/-- solc 0.8.38: "Contract requires too much storage." -/
def C : Contract := contract!{
  uint c;
  uint[115792089237316195423570985008687907853269984665640564039457584007913129639935] a;
  uint d; }

def P := (sol[C]{ c = 1; d = 2; require(c == 1); } : Prog C [] _)

theorem accepted : (Compiler.compile 0 (Frag.init []) P).isSome = true := by decide +kernel

/-- Actual: `d` is at slot `2^256`; its word is the slot of `c`. -/
theorem slot_past_storage :
    rootSlot C "d" = .root W ∧ address F (.root W) = address F (rootSlot C "c") := by
  decide +kernel

theorem symbolic_run :
    held (rootSlot C "c") (rootSlot C "d") (run (compileProg 0 P) world) = some (1, 2) := by
  decide +kernel

theorem numeric_revert : reverted (numeric 40 (compileProg 0 P)) = true := by decide +kernel

end Oversized

namespace Frame

def C : Contract := contract!{ uint c; }

def P := (sol[C]{ uint x = 1; c = x; } : Prog C [] _)

/-- Actual: the program reserves one cell, the check passes with `frame = 0`, and the fresh world
is an accepted input there. -/
theorem not_refused : ∃ r : Compiler.Compilation 0 (Frag.init []) P,
    Compiler.compile 0 (Frag.init []) P = some r ∧ r.requiredFrame = 1 ∧
    Backend.Passes.WholeProgram.staticRefused r 1 0 = false ∧
    r.Input 1 0 (fun _ => wmod 0) (freshT C 0 W_pos (wmod 0)) world := by
  have hF : (inFragP (Frag.init []) P).isSome = true := by decide +kernel
  obtain ⟨out, hP⟩ := Option.isSome_iff_exists.mp hF
  have hf : Memory.frameNeedProg P = 1 := by decide +kernel
  have hs : decide (Lmax < 1 + Evm.Prog.pushes P) = false := by decide +kernel
  exact ⟨.core out hP, Compiler.compile_core_some hP, hf, hs,
    Sim.init C 0 W_pos (fun _ => 0) (wmod 0) rfl, by decide +kernel⟩

end Frame

open Lean Elab Command in
run_elab do
  for target in [``Wrap.accepted, ``Wrap.symbolic_run, ``Wrap.typed_run, ``Wrap.calculus,
      ``Wrap.one_word, ``Wrap.numeric_revert, ``Wrap.numeric_store, ``Oversized.accepted,
      ``Oversized.slot_past_storage, ``Oversized.symbolic_run, ``Oversized.numeric_revert,
      ``Frame.not_refused] do
    let dependencies ← collectAxioms target
    unless dependencies.all (fun name =>
        [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.HuntBackendCompiler
