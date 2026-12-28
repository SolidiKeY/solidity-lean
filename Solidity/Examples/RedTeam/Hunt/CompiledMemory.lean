import Solidity.Backend.Payments.CompilerExact
import Solidity.Syntax.Splice

/-!
# Compiled-memory hunt: allocation, aliasing and copies

No new finding. In a world that is an `Input` of the compiled result, every accepted program below
agrees with its typed run; and except past solc's allocation limit it succeeds or fails as solc's code
does. Only that is compared with solc: a failing run here is a plain revert, without solc's panic
code. The limit is recorded (R25 of `docs/feature-work/roadmap-g04-restrictions.md`;
`docs/compiler-verification.md`, "Memory operations"): `Limit.half` succeeds where solc panics, and
`Limit.wrap`, accepted but without room in the world, overlaps two arrays. These are finitely many
programs, not a general theorem.

`Follows P` says of one program: the checked entry accepts it, the fresh world is an `Input` of the
result, and the typed and the compiled run both succeed. `Rejects P` says the same with both runs
reverting. The programs state solc's rule in their `require`s, `row` by an index
that is in bounds only if the rule holds. `Refused P` says that no checked
branch accepts `P`, so nothing is claimed of its code.

**Outside source.** Every body below was also compiled with solc 0.8.38 (`1835d247`), legacy and
via-IR, optimizer off, and run on `@ethereumjs/evm` (Osaka): those of `Limit` end in
`Panic(0x41)`, those of `Rejects` in `Panic(0x32)`, and all others succeed.

| Point | solc's rule | Here |
|---|---|---|
| 1. two references to one object | a write through one is read through the other | `Alias` |
| 2. assignment of a reference; copy from storage | memory to memory shares the object; storage to memory copies | `Copy` |
| 3. array of structs from storage | a deep copy, independent both ways | `StructArray`: refused |
| 4. allocation after allocation | the regions are disjoint | `Regions` |
| 5. length zero; length near the word limit | an array of length `0`; `Panic(0x41)`, at the latest from `2^64` elements | `Zero`, `Limit` |
| 6. default of a struct with reference members | a struct member is a fresh default; a dynamic array is empty (solc's shared zero slot) | `Default` |
| 7. index equal to the length | `Panic(0x32)`, read or write | `Bound` |
| 8. `delete` of a reference | the variable gets the default, a fresh struct or an empty array; the old object stays | `Delete` |

Already recorded, not repeated: a memory array of structs copied to storage and a struct with
reference members copied to storage are refused (`Solidity/Evm/MemoryStorageCopyExamples.lean`).
-/

namespace Solidity.HuntCompiledMemory

open Solidity.Evm Solidity.Evm.Memory

def C : Contract := contract!{
  struct Leaf { uint n; bool flag; }
  struct Holder { Leaf leaf; uint[] items; bool marker; }
  struct Wrapper { Holder holder; uint own; }
  struct Grid { uint[2] cells; uint own; }
  uint[] values;
  uint[2] pair;
  Leaf stored;
  Leaf[] leaves;
  Leaf[2] two;
  function touch(uint[] memory a) internal { a[0] = 9; a = new uint[](1); a[0] = 3; }
  function echo(uint[] memory a) internal returns (uint[] memory r) { r = a; }
  function drop(Leaf memory a) internal { delete a; a.n = 4; } }

local instance : InContract := ⟨C⟩

/-! ## The fresh world -/

def start : State C [] := State.init C
def base : Nat → Fin W := fun _ => wmod 0

/-- Free memory starts at cell `128`; cells `1` to `63` are the frame. -/
def world : Machine :=
  { Machine.init with stack := [w[77]], mem := fun a => if a = 0 then w[128] else w[0] }

private theorem noRef {R : RefTy} (r : HRef [] R) : False := by cases r.get?

theorem repr : Objects.StateRepr 4 1 64 (Frag.init []) start base world := by
  have hc := (Sim.init C 0 W_pos (fun _ => 0) ⟨0, W_pos⟩ rfl).mono (L' := 4) (by decide) (by decide)
  refine ⟨⟨hc.store, ?_, ?_, hc.net, hc.netSelf, hc.bound, ?_, hc.env, hc.funds, hc.oracle⟩,
    ⟨⟨fun r => (noRef r).elim, fun r => (noRef r).elim, fun r => (noRef r).elim⟩,
      fun _ r => (noRef r).elim, fun r => (noRef r).elim, fun r => (noRef r).elim⟩, ?_, by decide⟩
  all_goals intro p i; nomatch i

theorem allocator : Objects.AllocatorRepr start.heap base 64 (wmod 128) world := by
  refine ⟨repr.heap, ⟨by decide, by decide, rfl, fun a ha => ?_⟩, fun r => (noRef r).elim⟩
  change 128 ≤ a at ha
  simp only [world, if_neg (show a ≠ 0 by omega)]

/-! ## What is claimed of one program -/

variable {Δ : Ctx}

/-- The checked entry accepts `P`, and the fresh world is an input of the result. -/
def Accepted (P : Prog C [] Δ) (r : Compiler.Compilation 1 (Frag.init []) P) : Prop :=
  Compiler.compile 1 (Frag.init []) P = some r ∧ r.Input 4 64 base start world

def Follows (P : Prog C [] Δ) : Prop :=
  ∃ r, Accepted P r ∧ ∃ o m, P.run start = .ok o ∧ run r.code world = .ok m 0

def Rejects (P : Prog C [] Δ) : Prop :=
  ∃ r, Accepted P r ∧ P.run start = .error .revert ∧ run r.code world = .revert

def Refused (P : Prog C [] Δ) : Prop := Compiler.compile 1 (Frag.init []) P = none

/-- The branches used here. -/
inductive Route | memory | construction | calls | copy | copyConstruction

/-- The accepted result is on the route, and the fresh world has the frame, room and copy bound it
asks for. -/
def fits (P : Prog C [] Δ) (route : Route) : Bool :=
  match Compiler.compile 1 (Frag.init []) P with
  | none => false
  | some r => match route with
    | .memory => r.isMemory && decide (1 + frameNeedProg P ≤ 64) &&
        decide (128 + allocationCostProg P start < W)
    | .construction => r.isConstruction && decide (1 + frameNeedProg P ≤ 64) &&
        decide (128 + Construction.allocationCostProg P start < W)
    | .calls => r.isMemoryCalls && decide (1 + r.requiredFrame ≤ 64) &&
        decide (128 + r.allocationCost start < W)
    | .copy => r.isMemoryCopy && decide (1 + frameNeedProg P ≤ 64) &&
        decide (128 + StorageCopy.allocationCostProg P start < W) &&
        decide (copyBoundProg P start ≤ 4)
    | .copyConstruction => r.isCopyConstruction && decide (1 + frameNeedProg P ≤ 64) &&
        decide (128 + Construction.allocationCostProg P start < W) &&
        decide (copyBoundProg P start ≤ 4)

theorem accepted {P : Prog C [] Δ} (route : Route) (h : fits P route = true) :
    ∃ r, Accepted P r := by
  unfold fits at h
  split at h
  · cases h
  · rename_i r hr
    refine ⟨r, hr, ?_⟩
    cases route <;> simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    · exact (r.memory_input h.1.1 ..).mpr
        ⟨repr.legacy, h.1.2, .inr ⟨by decide, _, allocator.legacy, h.2⟩⟩
    · exact (r.construction_input h.1.1 ..).mpr
        ⟨repr, h.1.2, .inr ⟨by decide, _, allocator, h.2⟩⟩
    · exact (r.memoryCalls_input h.1.1 ..).mpr
        ⟨repr.legacy, h.1.2, .inr ⟨by decide, _, allocator.legacy, h.2⟩⟩
    · exact (r.memory_copy_input h.1.1.1 ..).mpr
        ⟨repr.legacy, h.1.1.2, .inr ⟨by decide, _, allocator.legacy, h.1.2⟩, h.2⟩
    · exact (r.copyConstruction_input h.1.1.1 ..).mpr
        ⟨repr, h.1.1.2, .inr ⟨by decide, _, allocator, h.1.2⟩, h.2⟩

def succeeds : TRes (Solidity.Out C [] Δ) → Bool
  | .ok _ => true
  | _ => false

def reverts : TRes (Solidity.Out C [] Δ) → Bool
  | .error .revert => true
  | _ => false

/-- The compiled run is not evaluated: `Compilation.compile_success` gives it. -/
theorem follows {P : Prog C [] Δ} (route : Route) (h : fits P route = true)
    (hs : succeeds (P.run start) = true) : Follows P := by
  obtain ⟨r, hr⟩ := accepted route h
  cases ho : P.run start with
  | error e => rw [ho] at hs; cases hs
  | ok o =>
    obtain ⟨m, hm, _⟩ := r.compile_success hr.2 ho
    exact ⟨r, hr, o, m, ho, hm⟩

theorem rejects {P : Prog C [] Δ} (route : Route) (h : fits P route = true)
    (hs : reverts (P.run start) = true) : Rejects P := by
  obtain ⟨r, hr⟩ := accepted route h
  refine ⟨r, hr, ?_⟩
  rcases r.correct_exact hr.2 with ⟨o, _, ho, _⟩ | ⟨he | ⟨_, he⟩, hm⟩ | ⟨he, _⟩
  · rw [ho] at hs; cases hs
  · exact ⟨he, hm⟩
  all_goals rw [he] at hs; cases hs

/-! ## 1. Two references to one object -/
namespace Alias
def array := (sol{
  uint[] memory a = new uint[](2); uint[] memory b = a;
  b[1] = 7; require(a[1] == 7); a[0] = 3; require(b[0] == 3); } : Prog C [] _)
theorem array_follows : Follows array := follows .memory (by decide +kernel) (by decide +kernel)

/-- A member that is a reference, reached through the struct and through a local. -/
def member := (sol{
  Holder memory h; Leaf memory l = h.leaf; uint[] memory a = new uint[](2); h.items = a;
  l.n = 5; require(h.leaf.n == 5); h.leaf.n = 6; require(l.n == 6);
  a[1] = 4; require(h.items[1] == 4); h.items[0] = 9; require(a[0] == 9); } : Prog C [] _)
theorem member_follows : Follows member := follows .memory (by decide +kernel) (by decide +kernel)

/-- One row held twice. This branch has no `require`: `probe` has length 1, so `probe[1 - i]` succeeds
only for `i = 1`, that is if the write through `t` is seen through `g[0]` and `g[1]`. -/
def row := (sol{
  uint[][] memory g = new uint[][](2); uint[] memory t = new uint[](1);
  g[0] = t; g[1] = t; t[0] = 1;
  uint[] memory probe = new uint[](1);
  uint i = g[1][0]; uint r = probe[1 - i]; uint j = g[0][0]; uint q = probe[1 - j]; } : Prog C [] _)
theorem row_follows : Follows row := follows .construction (by decide +kernel) (by decide +kernel)

/-- A callee writes the caller's object; its own rebinding stays private. -/
def call := (sol{
  uint[] memory a = new uint[](1); touch(a); require(a[0] == 9);
  uint[] memory b = echo(a); b[0] = 4; require(a[0] == 4); } : Prog C [] _)
theorem call_follows : Follows call := follows .calls (by decide +kernel) (by decide +kernel)
end Alias

/-! ## 2. Assignment of a reference beside a copy from storage -/
namespace Copy
/-- Rebinding `a` copies nothing and leaves the object that `c` holds. -/
def rebind := (sol{
  uint[] memory a = new uint[](1); uint[] memory b = new uint[](1); a[0] = 1; b[0] = 2;
  uint[] memory c = a; a = b; require(a[0] == 2 && c[0] == 1);
  a[0] = 8; require(b[0] == 8 && c[0] == 1); } : Prog C [] _)
theorem rebind_follows : Follows rebind := follows .memory (by decide +kernel) (by decide +kernel)

/-- `a = stored` copies: `a`, `b` and storage are three objects, and the old one stays in `c`. -/
def struct := (sol{
  stored.n = 3; Leaf memory a; Leaf memory c = a; a = stored; Leaf memory b = stored;
  a.n = 4; require(stored.n == 3 && b.n == 3 && c.n == 0);
  stored.n = 9; require(a.n == 4 && b.n == 3); } : Prog C [] _)
theorem struct_follows : Follows struct := follows .memory (by decide +kernel) (by decide +kernel)

/-- Memory to storage copies too. -/
def outward := (sol{
  uint[] memory a = new uint[](2); a[1] = 3; values = a;
  a[1] = 4; require(values[1] == 3); values[1] = 5; require(a[1] == 4);
  Leaf memory l; l.n = 3; stored = l; l.n = 4; require(stored.n == 3);
  stored.n = 5; require(l.n == 4); } : Prog C [] _)
theorem outward_follows : Follows outward := follows .copy (by decide +kernel) (by decide +kernel)

/-- The later write to storage is a second copy; `probe[r]` fails if it reaches `a`. -/
def outwardFixed := (sol{
  uint[2] memory a; a[1] = 3; pair = a; a[1] = 4; require(pair[1] == 3);
  uint[2] memory b; b[1] = 5; pair = b; uint r = a[1];
  uint[] memory probe = new uint[](5); uint q = probe[r]; } : Prog C [] _)
theorem outwardFixed_follows : Follows outwardFixed :=
  follows .copyConstruction (by decide +kernel) (by decide +kernel)

/-- An array from storage to memory is outside the fragment. -/
def array := (sol{ uint[] memory a = values; } : Prog C [] _)
theorem array_refused : Refused array := Option.isNone_iff_eq_none.mp (by decide +kernel)

def fixed := (sol{ uint[2] memory a = pair; } : Prog C [] _)
theorem fixed_refused : Refused fixed := Option.isNone_iff_eq_none.mp (by decide +kernel)
end Copy

/-! ## 3. An array of structs from storage: outside the fragment -/
namespace StructArray
def declare := (sol{ Leaf[] memory a = leaves; } : Prog C [] _)
theorem declare_refused : Refused declare := Option.isNone_iff_eq_none.mp (by decide +kernel)

def assign := (sol{ Leaf[] memory a; a = leaves; } : Prog C [] _)
theorem assign_refused : Refused assign := Option.isNone_iff_eq_none.mp (by decide +kernel)

def fixed := (sol{ Leaf[2] memory a = two; } : Prog C [] _)
theorem fixed_refused : Refused fixed := Option.isNone_iff_eq_none.mp (by decide +kernel)

/-- The full attack: refused as well, and the typed run keeps the copies apart, as solc does. -/
def attack := (sol{
  leaves.push(); leaves.push(); leaves[0].n = 1; leaves[1].n = 2;
  Leaf[] memory a = leaves; require(a.length == 2 && a[1].n == 2);
  a[1].n = 7; require(leaves[1].n == 2); leaves[0].n = 9; require(a[0].n == 1); } : Prog C [] _)
theorem attack_refused : Refused attack := Option.isNone_iff_eq_none.mp (by decide +kernel)
theorem attack_typed : succeeds (attack.run start) = true := by decide +kernel
end StructArray

/-! ## 4. One allocation after another -/
namespace Regions
/-- Both ends of each object are written, then every cell is read back. -/
def arrays := (sol{
  uint[] memory a = new uint[](2); uint[] memory b = new uint[](2);
  a[0] = 1; a[1] = 2; b[0] = 3; b[1] = 4;
  require(a.length == 2 && b.length == 2);
  require(a[0] == 1 && a[1] == 2 && b[0] == 3 && b[1] == 4); } : Prog C [] _)
theorem arrays_follows : Follows arrays := follows .memory (by decide +kernel) (by decide +kernel)

def mixed := (sol{
  uint[] memory a = new uint[](1); Holder memory h; Holder memory k;
  uint[] memory b = new uint[](1);
  a[0] = 1; h.leaf.n = 2; h.marker = true; k.leaf.n = 3; b[0] = 4;
  require(a.length == 1 && a[0] == 1 && h.leaf.n == 2 && h.marker && !h.leaf.flag);
  require(k.leaf.n == 3 && !k.marker && !k.leaf.flag && b.length == 1 && b[0] == 4);
  require(h.items.length == 0 && k.items.length == 0); } : Prog C [] _)
theorem mixed_follows : Follows mixed := follows .memory (by decide +kernel) (by decide +kernel)

/-- The object allocator: an array of structs, then an array. Each object holds its own index into
`probe`, whose values and the two lengths give the indices into `one`, of length 1: a wrong value or
length is out of its bounds. -/
def objects := (sol{
  Leaf[] memory a = new Leaf[](2); uint[] memory b = new uint[](1);
  uint[] memory probe = new uint[](5);
  a[0].n = 2; a[1].n = 3; b[0] = 4; probe[2] = 1; probe[3] = 2; probe[4] = 3;
  uint i = a[0].n; uint j = a[1].n; uint k = b[0];
  uint x = probe[i]; uint y = probe[j]; uint z = probe[k];
  uint[] memory one = new uint[](1);
  uint p = one[x - 1]; uint q = one[y - 2]; uint r = one[z - 3];
  uint l = a.length; uint m = b.length; uint s = one[l - 2]; uint t = one[m - 1]; } : Prog C [] _)
theorem objects_follows : Follows objects :=
  follows .construction (by decide +kernel) (by decide +kernel)
end Regions

/-! ## 5. Length zero, and lengths past solc's limit -/
namespace Zero
/-- Two empty arrays have length 0, and an array allocated after them works. Whether the two share a
length word is not observed. -/
def lengths := (sol{
  uint[] memory a = new uint[](0); uint[] memory c = new uint[](0);
  uint[] memory b = new uint[](1); b[0] = 5;
  require(a.length == 0 && c.length == 0 && b.length == 1 && b[0] == 5); } : Prog C [] _)
theorem lengths_follows : Follows lengths := follows .memory (by decide +kernel) (by decide +kernel)

def read := (sol{ uint[] memory a = new uint[](0); uint x = a[0]; } : Prog C [] _)
theorem read_rejects : Rejects read := rejects .memory (by decide +kernel) (by decide +kernel)

def write := (sol{ uint[] memory a = new uint[](0); a[0] = 1; } : Prog C [] _)
theorem write_rejects : Rejects write := rejects .memory (by decide +kernel) (by decide +kernel)
end Zero

/-! The recorded limit R25, on concrete programs: solc ends both in `Panic(0x41)`. -/
namespace Limit
/-- The memory branch accepts `P`, and its code succeeds in the fresh world, in a machine with `q`. -/
def runs (P : Prog C [] Δ) (q : Machine → Bool := fun _ => true) : Bool :=
  match Compiler.compile 1 (Frag.init []) P with
  | some r => r.isMemory && match run r.code world with | .ok m 0 => q m | _ => false
  | none => false

theorem runs_spec {P : Prog C [] Δ} {q : Machine → Bool} (h : runs P q = true) :
    ∃ r, Compiler.compile 1 (Frag.init []) P = some r ∧ r.isMemory = true ∧
      ∃ m, run r.code world = .ok m 0 ∧ q m = true := by
  unfold runs at h
  split at h
  · rename_i r hr
    refine ⟨r, hr, (Bool.and_eq_true_iff.mp h).1, ?_⟩
    have h := (Bool.and_eq_true_iff.mp h).2
    split at h
    · exact ⟨_, ‹_›, h⟩
    · cases h
  · cases h

/-- R25's example: `2^255` elements. -/
def half := (sol{ uint[] memory a = new uint[](
  57896044618658097711785492504343953926634992332820282019728792003956564819968); } : Prog C [] _)

/-- The world is an input, so the typed run succeeds as well. -/
theorem half_follows : Follows half := by
  obtain ⟨r, hr⟩ := accepted (P := half) .memory (by decide +kernel)
  obtain ⟨r', hr', _, m, hm, _⟩ := runs_spec (P := half) (q := fun _ => true) (by decide +kernel)
  cases hr.1.symm.trans hr'
  refine ⟨r, hr, ?_⟩
  rcases r.correct_exact hr.2 with ⟨o, _, ho, _⟩ | ⟨_, he⟩ | ⟨_, he⟩
  · exact ⟨o, m, ho, hm⟩
  all_goals rw [hm] at he; cases he

/-- `2^256 - 1` elements and the length word are `2^256` cells: the free pointer wraps to where it
was, and the next array lies on the first. -/
def wrap := (sol{
  uint[] memory a = new uint[](
    115792089237316195423570985008687907853269984665640564039457584007913129639935);
  uint[] memory b = new uint[](1); b[0] = 7;
  require(a.length == 1 && a[0] == 7); } : Prog C [] _)

theorem wrap_cost : W ≤ allocationCostProg wrap start := by
  unfold wrap allocationCostProg
  exact Nat.le_trans (by decide +kernel) (Nat.le_add_right _ _)

/-- Accepted, and the code succeeds with one address, `128`, in the cells of both references (`1`
is that of `a`, `2` that of `b`), so the arrays overlap. The endpoint claims nothing of this run: the world has no room for the allocation, so it is no `Input`. -/
theorem wrap_overlaps : ∃ r, Compiler.compile 1 (Frag.init []) wrap = some r ∧
    (∃ m, run r.code world = .ok m 0 ∧ m.mem 1 = w[128] ∧ m.mem 2 = w[128]) ∧ ¬ r.Input 4 64 base start world := by
  obtain ⟨r, hr, hm, m, ok, cells⟩ := runs_spec (P := wrap)
    (q := fun m => decide (m.mem 1 = w[128] ∧ m.mem 2 = w[128])) (by decide +kernel)
  refine ⟨r, hr, ⟨m, ok, of_decide_eq_true cells⟩, fun h => ?_⟩
  have cost := wrap_cost
  rcases ((r.memory_input hm ..).mp h).2.2 with hz | ⟨_, _, _, hs⟩
  · have := W_pos; omega
  · omega
end Limit

/-! ## 6. The default of a struct with reference members -/
namespace Default
/-- Two levels of members are zero and empty, and a write into one default leaves the other. -/
def nested := (sol{
  Wrapper memory w; Wrapper memory v;
  require(w.holder.leaf.n == 0 && !w.holder.leaf.flag && w.holder.items.length == 0);
  require(!w.holder.marker && w.own == 0);
  w.holder.leaf.n = 7; w.holder.items = new uint[](1);
  require(v.holder.leaf.n == 0 && v.holder.items.length == 0); } : Prog C [] _)
theorem nested_follows : Follows nested := follows .memory (by decide +kernel) (by decide +kernel)

def itemsRead := (sol{ Holder memory h; uint x = h.items[0]; } : Prog C [] _)
theorem itemsRead_rejects : Rejects itemsRead :=
  rejects .memory (by decide +kernel) (by decide +kernel)

/-- The elements of a new array of structs are distinct objects: were they one, `r` would be out
of bounds. -/
def elements := (sol{
  Leaf[] memory a = new Leaf[](2); a[0].n = 2;
  uint[] memory probe = new uint[](2); uint i = a[1].n; uint r = probe[i]; } : Prog C [] _)
theorem elements_follows : Follows elements :=
  follows .construction (by decide +kernel) (by decide +kernel)

/-- A fixed-array member is outside the fragment. -/
def fixedMember := (sol{ Grid memory g; } : Prog C [] _)
theorem fixedMember_refused : Refused fixedMember :=
  Option.isNone_iff_eq_none.mp (by decide +kernel)
end Default

/-! ## 7. An index equal to the length -/
namespace Bound
def last := (sol{ uint[] memory a = new uint[](2); a[1] = 1; require(a[1] == 1); } : Prog C [] _)
theorem last_follows : Follows last := follows .memory (by decide +kernel) (by decide +kernel)

def read := (sol{ uint[] memory a = new uint[](2); uint x = a[2]; } : Prog C [] _)
theorem read_rejects : Rejects read := rejects .memory (by decide +kernel) (by decide +kernel)

def write := (sol{ uint[] memory a = new uint[](2); a[2] = 1; } : Prog C [] _)
theorem write_rejects : Rejects write := rejects .memory (by decide +kernel) (by decide +kernel)

/-- The largest index, whose cell address wraps. -/
def largest := (sol{ uint[] memory a = new uint[](2);
  a[115792089237316195423570985008687907853269984665640564039457584007913129639935] = 1; } :
  Prog C [] _)
theorem largest_rejects : Rejects largest :=
  rejects .memory (by decide +kernel) (by decide +kernel)

def fixedRead := (sol{ uint i = 2; uint[2] memory a; uint x = a[i]; } : Prog C [] _)
theorem fixedRead_rejects : Rejects fixedRead :=
  rejects .construction (by decide +kernel) (by decide +kernel)

def fixedWrite := (sol{ uint i = 2; uint[2] memory a; a[i] = 1; } : Prog C [] _)
theorem fixedWrite_rejects : Rejects fixedWrite :=
  rejects .construction (by decide +kernel) (by decide +kernel)

/-- Elements that are references. -/
def rowRead := (sol{ uint[][] memory g = new uint[][](2); uint[] memory t = new uint[](1);
  t = g[2]; } : Prog C [] _)
theorem rowRead_rejects : Rejects rowRead :=
  rejects .construction (by decide +kernel) (by decide +kernel)

def rowWrite := (sol{ uint[][] memory g = new uint[][](2); uint[] memory t = new uint[](1);
  g[2] = t; } : Prog C [] _)
theorem rowWrite_rejects : Rejects rowWrite :=
  rejects .construction (by decide +kernel) (by decide +kernel)
end Bound

/-! ## 8. `delete` while another reference is live -/
namespace Delete
def array := (sol{
  uint[] memory a = new uint[](2); uint[] memory b = a; a[0] = 5; delete a;
  require(a.length == 0 && b.length == 2 && b[0] == 5);
  b[0] = 6; require(a.length == 0); } : Prog C [] _)
theorem array_follows : Follows array := follows .memory (by decide +kernel) (by decide +kernel)

def struct := (sol{
  Leaf memory a; a.n = 5; Leaf memory b = a; delete a;
  require(a.n == 0 && b.n == 5); a.n = 7; require(b.n == 5); } : Prog C [] _)
theorem struct_follows : Follows struct := follows .memory (by decide +kernel) (by decide +kernel)

/-- `delete h.leaf` replaces the member in the object that `k` shares; `l` keeps the old leaf. -/
def member := (sol{
  Holder memory h; h.leaf.n = 5; Leaf memory l = h.leaf; Holder memory k = h; delete h.leaf;
  require(h.leaf.n == 0 && l.n == 5 && k.leaf.n == 0); l.n = 6; require(k.leaf.n == 0); } :
  Prog C [] _)
theorem member_follows : Follows member := follows .memory (by decide +kernel) (by decide +kernel)

/-- `delete` of an element or a value member writes the shared object. -/
def value := (sol{
  uint[] memory a = new uint[](2); a[1] = 5; uint[] memory b = a; delete a[1];
  require(b[1] == 0 && b.length == 2);
  Leaf memory l; l.n = 5; Leaf memory m = l; delete l.n; require(m.n == 0); } : Prog C [] _)
theorem value_follows : Follows value := follows .memory (by decide +kernel) (by decide +kernel)

/-- A callee's `delete` of its parameter leaves the caller's object. -/
def call := (sol{ Leaf memory a; a.n = 5; drop(a); require(a.n == 5); } : Prog C [] _)
theorem call_follows : Follows call := follows .calls (by decide +kernel) (by decide +kernel)

/-- `delete` of a fixed array is outside the fragment. -/
def fixed := (sol{ uint[2] memory a; delete a; } : Prog C [] _)
theorem fixed_refused : Refused fixed := Option.isNone_iff_eq_none.mp (by decide +kernel)
end Delete

open Lean Elab Command in
run_elab do
  for target in [``Alias.array_follows, ``Alias.member_follows, ``Alias.row_follows,
      ``Alias.call_follows, ``Copy.rebind_follows, ``Copy.struct_follows, ``Copy.outward_follows,
      ``Copy.outwardFixed_follows, ``Copy.array_refused, ``Copy.fixed_refused,
      ``StructArray.declare_refused, ``StructArray.assign_refused, ``StructArray.fixed_refused,
      ``StructArray.attack_refused, ``StructArray.attack_typed, ``Regions.arrays_follows,
      ``Regions.mixed_follows, ``Regions.objects_follows, ``Zero.lengths_follows, ``Zero.read_rejects, ``Zero.write_rejects,
      ``Limit.half_follows, ``Limit.wrap_overlaps,
      ``Default.nested_follows, ``Default.itemsRead_rejects, ``Default.elements_follows,
      ``Default.fixedMember_refused, ``Bound.last_follows, ``Bound.read_rejects,
      ``Bound.write_rejects, ``Bound.largest_rejects, ``Bound.fixedRead_rejects,
      ``Bound.fixedWrite_rejects, ``Bound.rowRead_rejects,
      ``Bound.rowWrite_rejects, ``Delete.array_follows, ``Delete.struct_follows,
      ``Delete.member_follows, ``Delete.value_follows, ``Delete.call_follows,
      ``Delete.fixed_refused] do
    let dependencies ← collectAxioms target
    unless dependencies.all (fun name =>
        [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.HuntCompiledMemory
