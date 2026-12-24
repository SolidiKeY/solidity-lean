import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.DecideComplete
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers
import Solidity.Calculus.Recursion
import Solidity.Evm.Layout
import Solidity.Storage.HashedLayoutEvm
import Solidity.Storage.HashedKeccak

/-!
# The storage layout against solc 0.8.38: what broke

Each theorem states what the model does. What Solidity does is in the docstring; it was observed
with solc 0.8.38+commit.1835d247 (`storageLayout`, and bytecode of both pipelines, optimizer off
and on) run on an Osaka EVM.

**1. Huge arrays alias (`stride_wrap`, `root_covers_entry`).** solc accepts a contract whose
arrays reach around the `2^256` slots and only warns (7325, 3495). There, two different typed
places are one storage word. The typed storage keeps them apart, so `⊢` proves a program that
panics on the EVM.
*Culprit.* The typed storage model, through `Storage.find_save_frame`
(`Solidity/Calculus/TermLaws/Storage.lean`) at every type; neither `contract!` nor the calculus
bounds the slots a type takes. The compiler theorems are not refuted: `CompilerEndpoint` targets a
machine with symbolic slots, and the numeric `CompilerBridge` (`Solidity/Goals/Hash.lean`) assumes
bounded offsets (`Ready`, which excludes `stride_wrap`) and disjoint hash regions (`Premise`, which
excludes `root_covers_entry`). `⊢` and `Fml.Valid` state neither; `docs/solc-alignment.md`
("Allocation/length", "Hashes/precompiles") records the boundary in prose only.
*Suggested fix.* Refuse a contract with a type or root of more than a stated number of slots
(solc's own warning bound is a natural one), and record the remaining hash premise with
`Proves.sound`.

**2. `Evm.rootSlot` counts variables that solc gives no persistent slot (`constant_shifts`,
`immutable_shifts`, `transient_shifts`).** An external-layout mismatch, as in
`RedTeam/StorageLayout/BoolPacking.lean`; no theorem is false. `Solidity/Syntax/Contract.lean`
documents constants and immutables as roots and `Solidity/Evm/Transient.lean` the transient
numbering, but `Solidity/Evm/Layout.lean` says its layout is "what solc does".
*Culprit.* `Evm.rootSlot`: `offsetIn C.vars r` over all variables.
*Suggested fix.* Number the persistent variables alone, or state the exception in `Evm/Layout.lean`.
-/

namespace Solidity.Examples.RedTeam.Hunt.StorageLayout

open Solidity Solidity.Evm Solidity.Storage

/-! ## 1. Two typed places, one storage word -/

/-- `uint[2**255][] xs;`: solc accepts it with warning 7325. -/
def Stride : Contract := contract!{
  uint[57896044618658097711785492504343953926634992332820282019728792003956564819968][] xs;
}

section
local instance : InContract := ⟨Stride⟩
open scoped Scoped

/-- Derivable, and so valid: writing `xs[0][0]` leaves `xs[2][0]`. False on the EVM: `xs[2]` starts
`2 * 2^255 = 2^256` slots after `xs[0]`, on the same word, so `b` is `7` and the `assert` reverts
with `Panic(0x01)`. -/
theorem stride_wrap : ⊢ dl!{
    ⟨ delete xs; xs.push(); xs.push(); xs.push();
      xs[2][0] = 0; xs[0][0] = 7; uint b = xs[2][0]; assert(b == 0); ⟩ true } := by
  sol_auto

theorem stride_wrap_valid : Fml.Valid dl!{
    ⟨ delete xs; xs.push(); xs.push(); xs.push();
      xs[2][0] = 0; xs[0][0] = 7; uint b = xs[2][0]; assert(b == 0); ⟩ true } :=
  Proves.fmlValid stride_wrap
end

/-- The repository's own word layout agrees with the EVM: the slots of `xs[0][0]` and `xs[2][0]`
differ as symbolic slots and are one word, for every hash. -/
theorem stride_wrap_word (H : Pre → Nat) :
    let elem : Nat → Slot := fun i =>
      .data (rootSlot Stride "xs") (i * size (.ref (.fixed (.prim .uint) (2 ^ 255))))
    elem 0 ≠ elem 2 ∧ Loc.word (2 ^ 256) H (ofSlot (elem 0)) =
      Loc.word (2 ^ 256) H (ofSlot (elem 2)) := by
  have h := Loc.word_data_alias (2 ^ 256) H (.root 0) (by decide)
  exact ⟨fun e => h.1 (congrArg ofSlot e), h.2⟩

/-- `mapping(uint => uint) m; uint[2**256 - 2] big;`: solc accepts it with warnings 7325 and 3495. -/
def Cover : Contract := contract!{
  mapping(uint => uint) m;
  uint[115792089237316195423570985008687907853269984665640564039457584007913129639934] big;
}

section
local instance : InContract := ⟨Cover⟩
open scoped Scoped

/-- Derivable: writing `m[5]` leaves `big[k]`, `k = keccak256(5, 0) - 1`. False on the EVM: `big`
starts at slot `1`, so `big[k]` is the word of `m[5]`, and the `assert` reverts with `Panic(0x01)`.
The per-run hash premise (`docs/solidity-scope.md`, "Hash regions") excludes such a region; this
statement carries no premise. -/
theorem root_covers_entry : ⊢ dl!{
    ⟨ big[19511599891424801449367108142964227787403202039135897967463264740723690140169] = 0;
      m[5] = 7;
      uint b = big[19511599891424801449367108142964227787403202039135897967463264740723690140169];
      assert(b == 0); ⟩ true } := by
  sol_auto
end

-- The two places of `root_covers_entry` are one word of the repository's Keccak layout.
#guard Loc.word (2 ^ 256) keccakH (.hash 5 (ofSlot (rootSlot Cover "m")) 0) ==
  Loc.word (2 ^ 256) keccakH ((ofSlot (rootSlot Cover "big")).add
    19511599891424801449367108142964227787403202039135897967463264740723690140169)

/-! ## 2. Variables without a persistent slot -/

/-- solc's `storageLayout` puts `x` at slot `0`: a constant takes no slot. -/
theorem constant_shifts :
    rootSlot (contract!{ uint constant K = 7; uint x; }) "x" = .root 1 := by decide

/-- solc's `storageLayout` puts `x` at slot `0`: an immutable takes no slot. -/
theorem immutable_shifts :
    rootSlot (contract!{ uint immutable K = 7; uint x; }) "x" = .root 1 := by decide

/-- solc's `storageLayout` puts `x` at slot `0`: `t` is in `transientStorageLayout`. This
deviation is documented in `Solidity/Evm/Transient.lean`. -/
theorem transient_shifts :
    rootSlot (contract!{ uint transient t; uint x; }) "x" = .root 1 := by decide

open Lean Elab Command in
run_elab do
  for target in [``stride_wrap, ``stride_wrap_valid, ``stride_wrap_word, ``root_covers_entry,
      ``constant_shifts, ``immutable_shifts, ``transient_shifts] do
    let dependencies ← collectAxioms target
    unless dependencies.all (fun name =>
        [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.Examples.RedTeam.Hunt.StorageLayout
