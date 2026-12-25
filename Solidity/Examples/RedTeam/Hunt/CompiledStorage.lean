import Solidity.Evm.MemoryStorageCopyLaws
import Solidity.Examples.RedTeam.Hunt.BackendCompiler

/-!
# Compiled storage hunt: packed writes, `pop`, `push`, `delete` and copies

**Result.** One raw-storage difference, already stated in `Solidity/Evm/Repr.lean` (module header
and `pop_repr`) but absent from `docs/solc-alignment.md`: the accepted code of `pop`, and of
`delete` of a dynamic array, writes the length only (`popCode`, `leaves` in
`Solidity/Evm/Layout.lean`). The removed element keeps its word, where solc and the typed run
(its past-the-end cells) have `0`. `compiler_endpoint_correct` is not refuted: `ReprAt` relates the
live elements only. `StorageOps.TargetPrimitivePop.run_current`, another program for `pop`, does
clear the word. On the other points the runs below agree with solc on the values that Solidity
reads, or one of the two compilers refuses the program.

"solc" is 0.8.38+commit.1835d247, legacy and via-IR, optimizer off, run on `@ethereumjs/evm`
(Osaka), the storage words read back. That run is outside Lean; the theorems are about the
repository's compiler and machines.

1. *Field of a packed word.* solc masks the field in and keeps the neighbours. Here each field has
   its own word (packing is out of scope, `docs/semantic-gaps.md`; the layout mismatch is
   `RedTeam/StorageLayout/BoolPacking`), so a write cannot touch another: `Packed.neighbour`,
   `Packed.fields`.
2. *Dirty high bits.* solc cleans the value: `uint8(300)` stores `44`. So does the compiled cast:
   `Dirty.cast_cleans`. A typed `s = 300;`, which solc and the elaborator refuse
   (`RedTeam/Typing/NarrowRootWrite`), is accepted and stores `300`; the neighbour stays:
   `Dirty.wide_write`.
3. *`pop`.* solc clears the element and lowers the length. Here only the length changes:
   `Residue.pop_only_length` (every array), `Residue.pop_leaves`, `Residue.pop_leaves_word`
   (numeric machine) against `Residue.pop_model` (typed run). `Residue.delete_only_length`,
   `Residue.delete_leaves` and `Residue.delete_member_leaves`: the same for `delete`.
4. *`push()` after a `pop`.* solc's new `uint` is `0`; for a struct with a mapping the old entries
   come back. Here the `uint` is `0` too: `Regrow.push_zero`; the struct `push()` is refused:
   `Regrow.struct_refused`.
5. *`bytes`/`string` at 31 and 32.* solc moves the data between the head word and `keccak256(slot)`.
   Here the length is plain and each byte has a word at both lengths (`docs/semantic-gaps.md`), so
   nothing moves; length and bytes agree with solc: `Border.grow`, `Border.shrink`,
   `Border.copy_code`.
6. *Shorter array over a longer one.* solc clears the tail. The copy from memory does so at every
   length up to the old one: `Shorter.copy_code`, `Shorter.tail_cleared`. The copy from storage is
   refused: `Shorter.storage_refused`.
7. *`delete` of a struct with a mapping.* solc resets the other members and keeps the entries, as
   here: `Mapped.delete_keeps`.
8. *Write, then revert.* solc's frame leaves no write. Both runs end in a revert, which carries no
   store: `Undone.pop_empty`, `Undone.overflow`. Rollback in a caller's frame is not examined.

**Suggested fix.** Clear the leaves of the last element in `popCode` and the live elements in
`delete`, or list the leftover words in `docs/solc-alignment.md`.
-/

namespace Solidity.HuntCompiledStorage

open Solidity.Evm Solidity.Goals.HashContract Solidity.HuntBackendCompiler

/-- The words a successful run leaves in `ss`. -/
def words (ss : List Slot) : Evm.Out → Option (List Nat)
  | .ok m _ => some (ss.map (m.store ·))
  | _ => none

/-- Whether the checked compiler accepts `P`. -/
def accepts {C : Contract} {Γ : Ctx} (P : Prog C [] Γ) : Bool :=
  (Compiler.compile 0 (Frag.init []) P).isSome

/-- The words `P`'s code leaves in `ss` from the fresh world. -/
def after {C : Contract} {Γ : Ctx} (P : Prog C [] Γ) (ss : List Slot) : Option (List Nat) :=
  words ss (run (compileProg 0 P) world)

/-- Element `i` of the array of words at root slot `n`. -/
abbrev elem (n i : Nat) : Slot := .data (.root n) i

namespace Packed

/-- A write to one primitive member (or state variable) leaves every other one, from any base. -/
theorem neighbour {l : List (Name × Ty)} {f g : Name} {p q : PrimTy}
    (hf : Semantics.lookupBy f l = some (.prim p)) (hg : Semantics.lookupBy g l = some (.prim q))
    (hne : f ≠ g) (st : WordStore) (s : Slot) (v : Nat) :
    WordStore.write st (s.add (offsetIn l f)) v (s.add (offsetIn l g)) =
      st (s.add (offsetIn l g)) := by
  refine WordStore.write_other _ _ fun h => ?_
  have h := Slot.add_inj h
  have := offsetIn_disjoint hf hg hne
  simp only [size_prim] at this
  omega

def C : Contract := contract!{
  struct S { uint8 a; uint16 b; uint8 c; }
  S s; uint8 x; uint8 y; uint z; }

def P := (sol[C]{ s.a = 1; s.b = 2; s.c = 3; x = 4; y = 5; z = 6;
  s.b = 65535; x = 255; delete s.a; } : Prog C [] _)

/-- solc reads the same values, from the words `0x03ffff00`, `0x05ff` and `6`. -/
theorem fields : accepts P = true ∧
    after P [.root 0, .root 1, .root 2, .root 3, .root 4, .root 5] =
      some [0, 65535, 3, 255, 5, 6] := by decide +kernel

end Packed

namespace Dirty

def C : Contract := contract!{ uint8 x; uint8 y; }

def P := (sol[C]{ y = 7; uint v = 300; x = uint8(v); unchecked { y = y + 250; } } : Prog C [] _)

/-- solc: `x = 44`, `y = 1`. -/
theorem cast_cleans : accepts P = true ∧ after P [.root 0, .root 1] = some [44, 1] := by
  decide +kernel

/-- `y = 7; x = 300;` as typed statements. -/
def wide : Prog C [] [] :=
  .cons (.assign (.root "y" rfl) (.val (.simple (.lit 7 rfl))))
    (.cons (.assign (.root "x" rfl) (.val (.simple (.lit 300 rfl)))) .nil)

theorem wide_write : accepts wide = true ∧ after wide [.root 0, .root 1] = some [300, 7] := by
  decide +kernel

end Dirty

namespace Residue

/-- `pop`'s code changes the length and no other word, whatever the array and its elements. -/
theorem pop_only_length (m m' : Machine) (rest : List Word) (s x : Slot) (k : Nat) (hx : x ≠ s)
    (h : run popCode { m with stack := .slot s :: rest } = .ok m' k) :
    m'.store s = m.store s - 1 ∧ m'.store x = m.store x := by
  have hW := WordStore.read_lt m.store s
  rw [popCode_run m rest s hW] at h
  split at h
  · cases h
  · cases h
    exact ⟨WordStore.write_same_of_lt _ _ _ (by omega), WordStore.write_other _ _ hx⟩

/-- `delete` of a dynamic array writes its length slot only. -/
theorem delete_only_length (E : Ty) : Evm.leaves (.ref (.array E)) = [0] := by
  simp only [Evm.leaves, leavesF]

def C : Contract := contract!{
  struct B { uint n; uint[] xs; }
  uint[] a; B b; }

def P := (sol[C]{ a.push(7); a.push(8); a.pop(); } : Prog C [] _)

/-- Actual: the removed `8` stays. solc: `[1, 7, 0]`. -/
theorem pop_leaves :
    accepts P = true ∧ after P [.root 0, elem 0 0, elem 0 1] = some [1, 7, 8] := by decide +kernel

/-- Actual: the numeric machine holds `8` in the storage word `keccak256(0) + 1`. -/
theorem pop_leaves_word :
    left (address F (elem 0 1)).val (numeric 90 (compileProg 0 P)) = some 8 := by decide +kernel

/-- The live words of an array of `uint`, and its words past the end. -/
def cells : (T : Ty) → SVal T → Option (List Int × List Int)
  | .ref (.array (.prim .uint)), .array e sh _ =>
    some (e.toList.map fun | .prim v => v.1, sh.toList.map fun | .prim v => v.1)
  | _, _ => none

/-- Expected: the typed run of the same program clears the removed element, as solc does. -/
theorem pop_model :
    (match Prog.run (freshT C 0 W_pos (wmod 0)) P with
      | .ok o => cells _ (o.st.storage.get (f := "a") rfl)
      | .error _ => none) = some ([7], [0]) := by decide +kernel

def D := (sol[C]{ a.push(5); delete a; } : Prog C [] _)

/-- Actual: the element stays. solc: `[0, 0]`. -/
theorem delete_leaves : accepts D = true ∧ after D [.root 0, elem 0 0] = some [0, 5] := by
  decide +kernel

def M := (sol[C]{ b.n = 1; b.xs.push(5); delete b; } : Prog C [] _)

/-- Actual: so does the element of an array member. solc: `[0, 0, 0]`. -/
theorem delete_member_leaves :
    accepts M = true ∧ after M [.root 1, .root 2, elem 2 0] = some [0, 0, 5] := by decide +kernel

end Residue

namespace Regrow

def C : Contract := contract!{
  struct M { uint n; mapping(uint => uint) m; }
  uint[] a; M[] q; }

def P := (sol[C]{ a.push(7); a.pop(); a.push(); } : Prog C [] _)

theorem push_zero : accepts P = true ∧ after P [.root 0, elem 0 0] = some [1, 0] := by
  decide +kernel

/-- solc accepts this `push()`; after a `pop` it shows the old mapping entries again. -/
theorem struct_refused : accepts (sol[C]{ q.push(); } : Prog C [] _) = false := by decide +kernel

end Regrow

/-- One local, a memory array of words. -/
abbrev Arr : Ctx := [.mem (.array (.prim .uint))]

namespace Border

def C : Contract := contract!{ bytes b; string t; }

/-- `b` holds `n` bytes `0x61`. -/
def full (n : Nat) : Machine := { world with store := WordStore.ofFn fun
  | .root 0 => n
  | .data (.root 0) i => if i < n then 97 else 0
  | _ => 0 }

def push := (sol[C]{ b.push(0x62); } : Prog C [] _)
def pop := (sol[C]{ b.pop(); } : Prog C [] _)

/-- From 31 to 32 bytes: the old ones stay, the new one is last. solc's head word becomes `65`. -/
theorem grow : accepts push = true ∧
    words (.root 0 :: (List.range 33).map (elem 0)) (run (compileProg 0 push) (full 31)) =
      some (32 :: List.replicate 31 97 ++ [98, 0]) := by decide +kernel

/-- From 32 to 31 bytes: the length falls and the live bytes stay (as does the removed one, see
`Residue`). solc moves the bytes back into the head word. -/
theorem shrink : accepts pop = true ∧
    words (.root 0 :: (List.range 31).map (elem 0)) (run (compileProg 0 pop) (full 32)) =
      some (31 :: List.replicate 31 97) := by decide +kernel

/-- `t = xs;` from memory is the word-array copy of `Shorter`, whatever the lengths. -/
theorem copy_code :
    (Compiler.compile 1 (Frag.init Arr)
      (.cons (.assignFromMem (.root "t" rfl) (.var .here rfl)) .nil : Prog C Arr Arr)).map
        (·.code) = some ([.mload 1, .push (.slot (.root 1))] ++ Memory.memoryArrayCopyCode) := rfl

end Border

namespace Shorter

def C : Contract := contract!{ uint[] a; uint[] c; }

/-- `a = xs;` from memory. -/
def P : Prog C Arr Arr := .cons (.assignFromMem (.root "a" rfl) (.var .here rfl)) .nil

theorem copy_code : (Compiler.compile 1 (Frag.init Arr) P).map (·.code) =
    some ([.mload 1, .push (.slot (.root 0))] ++ Memory.memoryArrayCopyCode) := rfl

/-- That code, on `n` words at `base`, sets the length to `n`, writes the words and zeroes every
element from `n` up to the old length. -/
theorem tail_cleared (m : Machine) (base : Fin W) (n : Nat) (ws : Nat → Fin W) (hn : n < W)
    (hp : m.mem 1 = .val base) (hs : base.val + 1 + n ≤ W) (hl : m.mem base.val = .val (wmod n))
    (hw : ∀ i, i < n → m.mem (base.val + 1 + i) = .val (ws i)) :
    ∃ m', run ([.mload 1, .push (.slot (.root 0))] ++ Memory.memoryArrayCopyCode) m = .ok m' 0 ∧
      m'.store (.root 0) = n ∧ (∀ i, i < n → m'.store (elem 0 i) = (ws i).val) ∧
      ∀ i, n ≤ i → i < m.store (.root 0) → m'.store (elem 0 i) = 0 := by
  have h : run [.mload 1, .push (.slot (.root 0))] m =
      .ok ((m.push (.val base)).push (.slot (.root 0))) 0 := by
    simp only [run, exec_cons_zero, Instr.step, Machine.next, Machine.push, Out.ok_bind, exec_nil,
      hp]
  exact ⟨_, (run_append_ok h).trans (Memory.memoryArrayCopy_run m base (.root 0) n ws hn hs hl hw),
    Memory.arrayCopyStore_length _ _ _ _ hn, Memory.arrayCopyStore_live _ _ _ _,
    Memory.arrayCopyStore_tail _ _ _ _⟩

/-- solc accepts `a = c;` and clears the tail. -/
theorem storage_refused : accepts (sol[C]{ a = c; } : Prog C [] _) = false := by decide +kernel

end Shorter

namespace Mapped

def C : Contract := contract!{
  struct R { uint o; mapping(uint => uint) m; uint t; }
  R w; }

def P := (sol[C]{ w.o = 1; w.m[5] = 6; w.t = 2; delete w; } : Prog C [] _)

theorem delete_keeps : accepts P = true ∧
    after P [.root 0, .hash (wmod 5) (.root 1) 0, .root 2] = some [0, 6, 0] := by decide +kernel

end Mapped

namespace Undone

def C : Contract := contract!{ uint8 y; uint[] a; }

/-- The writes before the failing `pop`. -/
def before := (sol[C]{ y = 1; a.push(2); a.pop(); } : Prog C [] _)
def P := (sol[C]{ y = 1; a.push(2); a.pop(); a.pop(); } : Prog C [] _)

theorem pop_empty : accepts P = true ∧ after before [.root 0, elem 1 0] = some [1, 2] ∧
    (run (compileProg 0 P) world).isRevert = true ∧
    (Prog.run (freshT C 0 W_pos (wmod 0)) P).halt? = some .revert := by decide +kernel

def Q := (sol[C]{ y = 255; y++; } : Prog C [] _)

theorem overflow : accepts Q = true ∧ (run (compileProg 0 Q) world).isRevert = true ∧
    (Prog.run (freshT C 0 W_pos (wmod 0)) Q).halt? = some .revert := by decide +kernel

end Undone

open Lean Elab Command in
run_elab do
  for target in [``Packed.neighbour, ``Packed.fields, ``Dirty.cast_cleans, ``Dirty.wide_write,
      ``Residue.pop_only_length, ``Residue.delete_only_length, ``Residue.pop_leaves,
      ``Residue.pop_leaves_word, ``Residue.pop_model, ``Residue.delete_leaves,
      ``Residue.delete_member_leaves, ``Regrow.push_zero, ``Regrow.struct_refused, ``Border.grow,
      ``Border.shrink, ``Border.copy_code, ``Shorter.copy_code, ``Shorter.tail_cleared,
      ``Shorter.storage_refused, ``Mapped.delete_keeps, ``Undone.pop_empty, ``Undone.overflow] do
    let dependencies ← collectAxioms target
    unless dependencies.all (fun name =>
        [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.HuntCompiledStorage
