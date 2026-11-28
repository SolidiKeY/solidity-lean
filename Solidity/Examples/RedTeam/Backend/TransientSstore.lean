import Solidity.Backend.CompilerTotal

/-! # A `transient` state variable is compiled to `SSTORE` and kept in the persistent store

**Claim.** `Solidity/Backend/CompilerEndpoint.lean` (module docstring): past the refusals "every
accepted world agrees exactly with `Evm.run r.code m`", and `Solidity/Goals/Total.lean` puts every
`ProgOk []` program in the accepted domain. The typed model distinguishes transient roots
(`Contract.transientRoots`, `Solidity/Syntax/Raw.lean:408`; the transaction entry resets them).

**Culprit.** `inFragP` and `compileProg` (`Solidity/Evm/Compile.lean:321`, `:481`) never read
`C.transientRoots`; `ReprStore` (`Solidity/Evm/Repr.lean:118`) lays every root, transient ones
included, in the machine's one word store, and `Machine` (`Solidity/Evm/Machine.lean`) has no
transient store.

**Witness.** For `uint transient t;` the statement `t = 7;` is `ProgOk []`, the checked entry
accepts it, the static check passes for every `L ≤ Lmax` and frame, the code is
`PUSH 7; PUSH slot 0; SSTORE` (the same list as for the persistent `uint t;`), and every accepted
world represents `t` at its storage slot of `m.store`. solc emits `TSTORE`: on the EVM the value
does not outlive the transaction and slot 0 of the persistent storage is untouched. No theorem is
false: the endpoint is exact about a machine that cannot tell the two stores apart.

**Suggested fix.** Refuse (R1) a program of a contract with `transientRoots ≠ []` (or one that
touches such a root) until transient state is compiled; or give `Machine` a transient store with
`TLOAD`/`TSTORE` and split `ReprStore`. At least state the limitation in `CompilerEndpoint.lean`
and `docs/solc-alignment.md`. -/

namespace Solidity.Examples.RedTeam.Backend.TransientSstore

open Solidity Solidity.Evm Solidity.Backend Solidity.Backend.AbiWorld.PublicCompilerTotal

/-- `uint transient t;` -/
def C : Contract := { vars := [("t", .prim .uint)], transientRoots := ["t"] }

/-- `uint t;` (persistent). -/
def D : Contract := { vars := [("t", .prim .uint)] }

/-- `t = 7;` in each contract. -/
def P : Prog C [] [] := .cons (.assign (.root "t" rfl) (.val (.simple (.lit 7 rfl)))) .nil
def Q : Prog D [] [] := .cons (.assign (.root "t" rfl) (.val (.simple (.lit 7 rfl)))) .nil

theorem P_ok : ProgOk [] P := .cons (.assign (.root "t" rfl) (.lit 7 rfl)) .nil

/-- The transient write is an `SSTORE`. -/
theorem code_sstore :
    Evm.compileProg 0 P = [.push (.val (wmod 7)), .push (.slot (.root 0)), .sstore] := rfl

/-- The same code as for the persistent variable. -/
theorem code_same : Evm.compileProg 0 P = Evm.compileProg 0 Q := rfl

/-- The endpoint accepts `P`, the static check passes at every `L ≤ Lmax` and frame, and every
accepted world keeps `t` in the machine's persistent word store, at `t`'s storage slot. -/
theorem accepted (L frame : Nat) (hL : L ≤ Lmax) :
    ∃ r : Compiler.Compilation 0 (Frag.init []) P,
      Compiler.compile 0 (Frag.init []) P = some r ∧
      Passes.WholeProgram.staticRefused r L frame = false ∧
      r.code = [.push (.val (wmod 7)), .push (.slot (.root 0)), .sstore] ∧
      ∀ (base : Nat → Fin W) (σ : State C []) (m : Machine), r.Input L frame base σ m →
        ReprAt m.store L (.prim .uint) (rootSlot C "t") (σ.storage.get (f := "t") rfl) := by
  obtain ⟨r, hr, hs⟩ := compiler_total C [] [] P P_ok 0 L frame hL
  obtain ⟨G, h, eq⟩ := compile_core 0 (Matches.init []) P_ok
  obtain rfl : Compiler.Compilation.core G h = r := Option.some.inj (eq.symm.trans hr)
  exact ⟨_, hr, hs, code_sstore, fun _ _ _ hi => hi.1.store "t" _ rfl⟩

-- Reject any dependency outside Lean's three standard logical axioms.
open Lean Elab Command in
run_elab do
  for target in [``accepted, ``code_same] do
    let dependencies ← collectAxioms target
    unless dependencies.all (fun name =>
        [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.Examples.RedTeam.Backend.TransientSstore
