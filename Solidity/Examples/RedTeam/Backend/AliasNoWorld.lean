import Solidity.Backend.CompilerTotal

/-! # `compilerTotal` with an entry storage alias: the check passes at every bound, no world is accepted

**Claim.** `Solidity/Goals/Total.lean` (module docstring): every `ProgOk []` program compiles and
"the result passes the production static refusal check for every array bound `L ≤ Lmax` and every
frame, so success cannot come from refusing every input".

**Culprit.** `Solidity/Goals/Total.lean:19` compiles from `Frag.init Gamma` for an arbitrary entry
context `Gamma`. `Frag.init` (`Solidity/Evm/Compile.lean:77`) flags every storage alias `.ok`, and
`SimL.aliases` (`Solidity/Evm/Sim.lean:204`) then asks `PathSlot C true` of each: a path through
no array index.

**Witness.** In the contract `uint[][] rows;` with the entry context `uint[] storage row` (the
parameter of `f(rows[i])`), every alias of that type goes through an index. So for every
`ProgOk []` program, every `L ≤ Lmax` and every frame the conclusion of `compilerTotal` holds
while no base map, state and machine is an `Input`. This is not the `L = 0` case of
`Examples/RedTeam/Statements/BackendTotalZeroBound.lean`: here `L` is arbitrary.

**Suggested fix.** Restrict `compilerTotal` to entry contexts with no storage alias, or quantify
over `Kinds`/`Matches K F` (which `compile_core` already supports) instead of `Frag.init`, and add
the conjunct `∃ base σ m, r.Input L frame base σ m`; otherwise drop "cannot come from refusing
every input" from the docstring. -/

namespace Solidity.Examples.RedTeam.Backend.AliasNoWorld

open Solidity Solidity.Evm Solidity.Backend Solidity.Backend.AbiWorld.PublicCompilerTotal

/-- `uint[][] rows;` -/
def C : Contract := { vars := [("rows", .ref (.array (.ref (.array (.prim .uint)))))] }

/-- One entry local: `uint[] storage row`. -/
abbrev Γ : Ctx := [.alias (.array (.prim .uint))]

/-- Every storage reference of type `uint[]` goes through an array index. -/
theorem no_free_path (r : SRef C (.ref (.array (.prim .uint)))) (s : Slot) :
    ¬ PathSlot C true r s := by
  obtain ⟨root, hroot, path⟩ := r
  intro h
  simp only [Contract.rootType, C, Semantics.lookupBy] at hroot
  split at hroot
  · cases hroot
    cases path with
    | «at» i p => cases h
  · cases hroot

/-- The conclusion of `compilerTotal` at every `L ≤ Lmax` and frame, and every input refused. -/
theorem passes_yet_no_input {Δ : Ctx} (P : Prog C Γ Δ) (hP : ProgOk [] P) (b L frame : Nat)
    (hL : L ≤ Lmax) :
    ∃ r : Compiler.Compilation b (Frag.init Γ) P,
      Compiler.compile b (Frag.init Γ) P = some r ∧
      Passes.WholeProgram.staticRefused r L frame = false ∧
      ∀ (base : Nat → Fin W) (σ : State C Γ) (m : Machine), ¬ r.Input L frame base σ m := by
  obtain ⟨r, hr, hs⟩ := compiler_total C Γ Δ P hP b L frame hL
  obtain ⟨G, h, eq⟩ := compile_core b (Matches.init Γ) hP
  obtain rfl : Compiler.Compilation.core G h = r := Option.some.inj (eq.symm.trans hr)
  refine ⟨_, hr, hs, fun _ σ m hi => ?_⟩
  obtain ⟨r, s, _, _, hp⟩ := hi.1.aliases (R := .array (.prim .uint)) .here rfl
  exact no_free_path r s hp

/-- The premise is inhabited: the empty program. -/
example := passes_yet_no_input (Δ := Γ) .nil .nil 1 1 4096 (by decide)

/-- `uint n = row.length;`: a program that reads the alias. -/
def readLen : Prog C Γ (.val .uint :: Γ) :=
  .cons (.declLocal .uint (.user "n") (some (.len (.alias .here) rfl))) .nil

example := passes_yet_no_input readLen (.cons (.declSome _ _ (.len rfl (.alias _))) .nil)
  1 1 4096 (by decide)

-- Reject any dependency outside Lean's three standard logical axioms.
open Lean Elab Command in
run_elab do
  for target in [``passes_yet_no_input] do
    let dependencies ← collectAxioms target
    unless dependencies.all (fun name =>
        [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.Examples.RedTeam.Backend.AliasNoWorld
