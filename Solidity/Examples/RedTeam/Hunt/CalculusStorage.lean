import Solidity.Calculus.Close
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers
import Solidity.Storage.HashedKeccak

/-!
# Storage types so large that their regions overlap

**Claim.** The storage taclets keep the regions of distinct references apart: `save` at one
element of an array or mapping leaves every other element and every other root as it was.

**Culprit.** `Contract.vars_ok` (`Solidity/Syntax/Raw.lean:443`, `Ty.okDeep`) admits fixed arrays
of any length, and the storage is a tree (`SVal`, `Solidity/Semantics/Storage/Values.lean`), which
has no slots to wrap. solc 0.8.38 accepts `mapping(uint => uint[2**255])` and `uint[2**255][]` too,
with the warning that such a type "covers a large part of storage and thus makes collisions likely",
and places their data at `keccak256(…) + offset` modulo `2^256` (Solidity documentation, "Layout of
State Variables in Storage and Transient Storage"). The separation theorem of the hashed layout
(`Storage.located_word_inj`, `Solidity/Storage/HashedLayout.lean:316`) assumes `STy.Fits`, a bound on the
size of the roots and `RegionsDisjoint`. A formula of the calculus states no such premise: the
theorems below are sound for the tree and false for the slots. `docs/solc-alignment.md` keeps layout
premises explicit for the layout bridges and `docs/solidity-scope.md` ("Hash regions") for the
compiler; neither says that a proved formula needs one.

**Witness.** Compiled by solc 0.8.38 (legacy and viaIR, optimizer off and on) and run in
EthereumJS, `z = 5; hm[0][off] = 9; assert(z == 5);` fails with `Panic(0x01)`, `z` being `9`, and
three pushes on an empty `big` followed by `big[0][0] = 1; big[2][0] = 2;` leave `big[0][0] == 2`.
The theorems prove the opposite claims.

**Suggested fix.** Refuse a contract whose state variables fail `STy.Fits` at a small region bound
or whose total size passes a small root bound, or record the layout premise of a proved formula in
`docs/solc-alignment.md`.
-/

namespace Solidity.Examples.RedTeam.Hunt.CalculusStorage

/-- solc 0.8.38 puts `hm` at slot `0`, `z` at slot `1`. The length is `2^255`. -/
def Entries : Contract := contract!{
  mapping(uint => uint[57896044618658097711785492504343953926634992332820282019728792003956564819968]) hm;
  uint z;
}

/-- solc 0.8.38 puts `big` at slot `0`. The length of an element is `2^255`. -/
def Rows : Contract := contract!{
  uint[57896044618658097711785492504343953926634992332820282019728792003956564819968][] big;
}

section
local instance : InContract := ⟨Entries⟩
open scoped Scoped

/-- The calculus proves `z == 5` after the run, from every state. In the EVM `z` is `9`
(`entry_is_root`). -/
theorem root_kept : ⊨ᶠ dl!{
    ⟨ z = 5;
      hm[0][37453343090079225298870253283504062431675071153813376750865614837522423455820] = 9; ⟩
    z == 5 } := by
  sol_prove

/-- The calculus proves that the assertion does not fail, from every state. In the EVM it fails with
`Panic(0x01)`. -/
theorem assert_holds : ⊨ᶠ dl!{
    ⟨ z = 5;
      hm[0][37453343090079225298870253283504062431675071153813376750865614837522423455820] = 9;
      assert(z == 5); ⟩
    true } := by
  sol_prove

end

section
local instance : InContract := ⟨Rows⟩
open scoped Scoped

/-- From a well-typed storage with `big` empty, `big[0][0] == 1` after the run, if it completes.
In the EVM it completes and `big[0][0]` is `2` (`elements_overlap`). -/
theorem element_kept : ⊨ᶠ dl!{ wt(storage) → big.length == 0 →
    [ big.push(); big.push(); big.push(); big[0][0] = 1; big[2][0] = 2; ] big[0][0] == 1 } := by
  sol_prove

end

/-- The storage layouts of the two contracts. -/
def entries : Storage.STy := .strct [.map (.sarr .word (2 ^ 255)), .word]
@[inherit_doc entries]
def rows : Storage.STy := .strct [.darr (.sarr .word (2 ^ 255))]

/-- The slot of a path, with the EVM's hash and word size. -/
def slotOf (t : Storage.STy) (p : List Storage.Step) : Option Nat :=
  (t.locate (.root 0) p).map fun q => q.2.word (2 ^ 256) Storage.keccakH

/-- `hm[0][off]` and `z` are both slot `1`. -/
theorem entry_is_root :
    slotOf entries [.field 0, .key 0,
      .index 37453343090079225298870253283504062431675071153813376750865614837522423455820] = some 1 ∧
    slotOf entries [.field 1] = some 1 := by
  decide +kernel

/-- `big[0][0]` and `big[2][0]` are one slot. -/
theorem elements_overlap : ∃ s, slotOf rows [.field 0, .index 0, .index 0] = some s ∧
    slotOf rows [.field 0, .index 2, .index 0] = some s :=
  ⟨_, rfl, congrArg some
    (Storage.Loc.word_data_alias (2 ^ 256) Storage.keccakH (.root 0) (by decide)).2.symm⟩

/-- The layout's own condition refuses `Rows`, even with the whole address space as bound. -/
theorem rows_not_fit : ¬ rows.Fits (2 ^ 256) := by
  simp only [rows, Storage.STy.Fits, Storage.STy.FitsAll, Storage.STy.size, Storage.lmax]
  decide

/--
info: 'Solidity.Examples.RedTeam.Hunt.CalculusStorage.root_kept' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms root_kept

/--
info: 'Solidity.Examples.RedTeam.Hunt.CalculusStorage.assert_holds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms assert_holds

/--
info: 'Solidity.Examples.RedTeam.Hunt.CalculusStorage.element_kept' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms element_kept

/--
info: 'Solidity.Examples.RedTeam.Hunt.CalculusStorage.entry_is_root' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms entry_is_root

/--
info: 'Solidity.Examples.RedTeam.Hunt.CalculusStorage.elements_overlap' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms elements_overlap

/--
info: 'Solidity.Examples.RedTeam.Hunt.CalculusStorage.rows_not_fit' does not depend on any axioms
-/
#guard_msgs in
#print axioms rows_not_fit

end Solidity.Examples.RedTeam.Hunt.CalculusStorage
