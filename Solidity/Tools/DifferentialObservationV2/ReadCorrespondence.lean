import Solidity.Semantics.RunFuel
import Lean.Data.Json

/-! Storage layout derivation and the universal read correspondence (relation packet
`df2-state-relation/1.0.0-draft4`, L and R7), for the differential state relation. -/

/-! ## Storage layout (relation packet `df2-state-relation/1.0.0-draft4`, L)

An independent derivation of the packed storage layout from the declared types
(`Contract.vars`) and widths (`Contract.widths`, `structWidths`) by solc's rules.
It certifies nothing alone. `checkLayoutV2` (`scripts/differential/state-observation.mjs`) compares it
with solc's `storageLayout`, and a difference leaves the program unadmitted
(INVALID), never a mismatch; no runner path calls that check yet.
A value position without a width row is read as a word: an enum the AST importer
gives no `#enum` row, a function type, and an immutable kept as a root then
differ from solc and stay unadmitted; the comparison is the check, not this. -/
namespace Solidity.Tools.DifferentialObservationV2.Layout

open Semantics

/-- A storage type's footprint: a value type of some bytes, packed into the
current slot when it fits; or whole slots, starting and ending a slot. -/
inductive Shape where
  | value (bytes : Nat)
  | slots (count : Nat)
  deriving DecidableEq, Repr

/-- solc's `numberOfBytes`. -/
def typeBytes : Shape → Nat
  | .value bytes => bytes
  | .slots count => 32 * count

/-- A storage type as solc's `storageLayout.types` describes it: its bytes, its
`encoding` (`inplace`, `dynamic_array` or `mapping`), and the types below it (an
array's `base`, a static array's `length`, a mapping's `key` and `value`, a struct's
`members` as entries). -/
def typeNode (bytes : Nat) (encoding : String) (below : List (String × Lean.Json)) : Lean.Json :=
  .mkObj ([("bytes", .str (toString bytes)), ("encoding", .str encoding)] ++ below)

/-- One placed variable or member: slot and byte offset relative to its base. -/
structure Entry where
  label : String
  slot : Nat
  offset : Nat
  bytes : Nat
  /-- `typeNode`. -/
  type : Lean.Json

/-- The wire of one entry, as `checkLayoutV2` compares it with solc's `storageLayout`. -/
def Entry.toJson (e : Entry) : Lean.Json :=
  .mkObj [("label", .str e.label), ("slot", .str (toString e.slot)),
    ("offset", .num e.offset), ("type", e.type)]

/-- A value position's bytes from the width rows at `path`; `none` for a width
solc has no type of. -/
def valueBytes (widths : List (Name × Nat)) (path : String) : PrimTy → Option Nat
  | .bool => some 1
  | _ =>
    match lookupBy (path ++ "#address") widths, lookupBy (path ++ "#bytes") widths,
        lookupBy path widths with
    | none, none, none => if (lookupBy (path ++ "#enum") widths).isSome then some 1 else some 32
    | some _, _, _ => some 20
    | none, some n, _ => if 1 ≤ n ∧ n ≤ 32 then some n else none
    | none, none, some w => if w % 8 = 0 ∧ 8 ≤ w ∧ w < 256 then some (w / 8) else none

/-- Place labelled shapes from slot `s`, byte `o`; the entries and the slots used. -/
def placeAll : List (String × Shape × Lean.Json) → Nat → Nat → List Entry × Nat
  | [], s, o => ([], if o = 0 then s else s + 1)
  | (x, .value k, t) :: rest, s, o =>
    let s' := if o + k ≤ 32 then s else s + 1
    let o' := if o + k ≤ 32 then o else 0
    let r := placeAll rest s' (o' + k)
    (⟨x, s', o', k, t⟩ :: r.1, r.2)
  | (x, .slots n, t) :: rest, s, o =>
    let s' := if o = 0 then s else s + 1
    let r := placeAll rest (s' + n) 0
    (⟨x, s', 0, 32 * n, t⟩ :: r.1, r.2)

/-- The shape and type tree of a type at `path` below `widths`; `none` when the
depth runs out, a width is not a solc type, or a struct or a fixed array is empty. -/
def shape : Nat → List (Name × Nat) → String → Ty → Option (Shape × Lean.Json)
  | _, widths, path, .prim p => (valueBytes widths path p).map fun k => (.value k, typeNode k "inplace" [])
  | 0, _, _, .ref _ => none
  | fuel + 1, widths, path, .ref (.array e) =>
    (shape fuel widths (path ++ "[]") e).map fun (_, b) => (.slots 1, typeNode 32 "dynamic_array" [("base", b)])
  | fuel + 1, widths, path, .ref (.mapping k v) =>
    match valueBytes widths (path ++ "{}") k, shape fuel widths (path ++ "[]") v with
    | some kb, some (_, vt) =>
      some (.slots 1, typeNode 32 "mapping" [("key", typeNode kb "inplace" []), ("value", vt)])
    | _, _ => none
  | fuel + 1, widths, path, .ref (.fixed e n) =>
    if n = 0 then none else
    match shape fuel widths (path ++ "[]") e with
    | some (.value k, b) =>
      let c := (n + 32 / k - 1) / (32 / k)
      some (.slots c, typeNode (32 * c) "inplace" [("base", b), ("length", .str (toString n))])
    | some (.slots m, b) =>
      some (.slots (n * m), typeNode (32 * (n * m)) "inplace" [("base", b), ("length", .str (toString n))])
    | none => none
  | fuel + 1, _, _, .ref (.struct s) =>
    match (structDef s).mapM fun (x, t) => (shape fuel (structWidths s) x t).map (x, ·) with
    | some [] => none
    | some ms =>
      let r := placeAll ms 0 0
      some (.slots r.2, typeNode (32 * r.2) "inplace" [("members", .arr (r.1.map Entry.toJson).toArray)])
    | none => none

/-- The nesting depth the layout follows. -/
def depth : Nat := 32

/-- A struct's members, relative to the struct's first slot. -/
def memberLayout (s : Name) : Option (List Entry) :=
  ((structDef s).mapM fun (x, t) => (shape depth (structWidths s) x t).map (x, ·)).bind
    fun ms => if ms.isEmpty then none else some (placeAll ms 0 0).1

/-- The persistent state variables (transient roots excluded), from slot 0. -/
def packedLayout (C : Contract) : Option (List Entry) :=
  ((C.vars.filter fun (v : Name × Ty) => !C.transientRoots.contains v.1).mapM
    fun (x, t) => (shape depth C.widths x t).map (x, ·)).map fun ms => (placeAll ms 0 0).1

/-- Element `i` of an array of element shape `e`, relative to its data slot
(`keccak(slot)` for a dynamic array): slot ⌊i/per⌋ and offset `(i mod per)·k`
for `per = ⌊32/k⌋` value elements of `k` bytes; whole slots otherwise. -/
def elementLayout (e : Shape) (i : Nat) : Nat × Nat :=
  match e with
  | .value k => (i / (32 / k), i % (32 / k) * k)
  | .slots m => (i * m, 0)

/-- The layout wire: `null` when no layout is derived. -/
def layoutJson : Option (List Entry) → Lean.Json
  | some es => .arr (es.map Entry.toJson).toArray
  | none => .null

/-- Everything `checkLayoutV2` compares: the variables and each own struct's members,
by the name the struct is written by. -/
def layoutReport (C : Contract) : Lean.Json :=
  .mkObj [("storage", layoutJson (packedLayout C)),
    ("structs", .mkObj (C.structs.map fun (n, enc) => (n, layoutJson (memberLayout enc))))]

end Solidity.Tools.DifferentialObservationV2.Layout

/-! ## Universal read correspondence (relation packet `df2-state-relation/1.0.0-draft4`, R7 (a))

R7 from R1, R2 and the explicit premise `KeccakSeparated`, over abstract value-typed
storage paths: each path decodes, from the world's bytes at solc's place for it, to
what the Lean read returns, or to the default where the read fails (an absent mapping
key, an index past the shadow). `scalarReadCorrespondence` discharges the round trip
and the zero default for solc's value-type encodings; the first instantiation fragment
(below) links value roots and value-to-value mappings to `SVal.find` and keccak
addressing. Not established here: that the paths, places and obligations are those of
a whole contract's storage and `packedLayout`. The checker in
`scripts/differential/state-observation.mjs` computes the obligations and checks a
finite proxy only (the enumerated hashed regions apart from each other and from the
root region, plus probes); `KeccakSeparated` itself, over every absent key, stays a
premise resting on keccak256 collision resistance. Until the link lands credit stays
partial. -/
namespace Solidity.Tools.DifferentialObservationV2.ReadCorrespondence

/-- A byte range of one storage slot: `size` bytes from cell position `start`, counted
from the most significant byte of the 32-byte cell (a value at solc offset `o` of `k`
bytes starts at `32 - o - k`, so its big-endian bytes read in order). -/
structure Loc where
  slot : Nat
  start : Nat
  size : Nat
  deriving DecidableEq, Repr

/-- Byte `i` of slot `s` lies in the range. -/
def Loc.Covers (l : Loc) (s i : Nat) : Prop := l.slot = s ∧ l.start ≤ i ∧ i < l.start + l.size

/-- The ranges share no byte. -/
def Loc.Disjoint (l m : Loc) : Prop := ∀ i, l.Covers l.slot i → ¬ m.Covers l.slot i

/-- The target's storage in the reference world: cell position `i` of slot `s` (an
absent or short cell, right-aligned, reads as zero bytes). -/
abbrev World := Nat → Nat → Nat

def read (W : World) (l : Loc) : List Nat := (List.range l.size).map fun j => W l.slot (l.start + j)

/-- R1: every obligation's bytes are the world's bytes there. -/
def R1 (W : World) (obs : List (Loc × List Nat)) : Prop := ∀ o ∈ obs, read W o.1 = o.2

/-- R2: every nonzero byte lies in some obligation's range. -/
def R2 (W : World) (obs : List (Loc × List Nat)) : Prop :=
  ∀ s i, W s i ≠ 0 → ∃ o ∈ obs, o.1.Covers s i

/-- Value-typed storage paths `P` of the Lean state: where solc places each (`loc`),
what the Lean read returns (`find`), the default an unwritten path reads as, and the
per-path byte encoding with its decoder. -/
structure Paths (P V : Type) where
  loc : P → Loc
  find : P → Option V
  dflt : P → V
  enc : P → V → List Nat
  dec : P → List Nat → V

variable {P V : Type}

/-- R1's enumeration: every path the Lean read succeeds on yields its obligation, and
its value is the decoding of its own encoding (in range). -/
def Enumerated (ps : Paths P V) (obs : List (Loc × List Nat)) : Prop :=
  ∀ p v, ps.find p = some v → (ps.loc p, ps.enc p v) ∈ obs ∧ ps.dec p (ps.enc p v) = v

/-- The explicit hypothesis: every path the Lean read fails on (an absent key, an index
past the shadow) is placed apart from every obligation. A premise, never an axiom. -/
def KeccakSeparated (ps : Paths P V) (obs : List (Loc × List Nat)) : Prop :=
  ∀ p, ps.find p = none → ∀ o ∈ obs, (ps.loc p).Disjoint o.1

/-- Unwritten paths: the default decodes from zero bytes, as an absent path's bytes are
zero by R2 and `KeccakSeparated`. -/
def DefaultZero (ps : Paths P V) : Prop :=
  ∀ p, ps.dec p ((List.range (ps.loc p).size).map fun _ => 0) = ps.dflt p

theorem read_zero (W : World) (l : Loc) (h : ∀ j, j < l.size → W l.slot (l.start + j) = 0) :
    read W l = (List.range l.size).map fun _ => 0 := by
  unfold read
  apply List.map_congr_left
  intro j hj
  exact h j (List.mem_range.mp hj)

/-- R7 (i)–(iii): every value-typed path reads back, from the world's bytes at its
place, exactly what the Lean read returns, or the default where it fails. -/
theorem readCorrespondence (W : World) (obs : List (Loc × List Nat)) (ps : Paths P V)
    (r1 : R1 W obs) (r2 : R2 W obs) (en : Enumerated ps obs) (ks : KeccakSeparated ps obs)
    (dz : DefaultZero ps) (p : P) :
    ps.dec p (read W (ps.loc p)) = (ps.find p).getD (ps.dflt p) := by
  cases hf : ps.find p with
  | some v =>
    obtain ⟨mem, rt⟩ := en p v hf
    simpa [r1 _ mem] using rt
  | none =>
    have zero : read W (ps.loc p) = (List.range (ps.loc p).size).map fun _ => 0 := by
      apply read_zero
      intro j hj
      apply Classical.byContradiction
      intro hne
      obtain ⟨o, mem, cov⟩ := r2 _ _ hne
      exact ks p hf o mem ((ps.loc p).start + j) ⟨rfl, Nat.le_add_right _ _, Nat.add_lt_add_left hj _⟩ cov
    simpa [zero] using dz p

/-! ### Scalar encodings: solc's value-type bytes, big-endian -/

/-- `k` big-endian bytes of `n` (mod `256^k`). -/
def be : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, n => be k (n / 256) ++ [n % 256]

def unbe (bs : List Nat) : Nat := bs.foldl (fun a b => a * 256 + b) 0

theorem unbe_append (bs : List Nat) (b : Nat) : unbe (bs ++ [b]) = unbe bs * 256 + b := by
  simp [unbe, List.foldl_append]

theorem unbe_be (k n : Nat) (h : n < 256 ^ k) : unbe (be k n) = n := by
  induction k generalizing n with
  | zero => simp [be, unbe]; omega
  | succ k ih =>
    rw [be, unbe_append, ih (n / 256) (by rw [Nat.pow_succ, Nat.mul_comm] at h; exact Nat.div_lt_of_lt_mul h)]
    omega

theorem be_length (k n : Nat) : (be k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [be, ih]

theorem unbe_zeros (k : Nat) : unbe ((List.range k).map fun _ => 0) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.range_succ, List.map_append, List.map_singleton, unbe_append, ih]

/-- A value type's storage form: bool (one byte), `uintN` or `intN` of `k` bytes. -/
inductive Scalar where
  | bool
  | uint (k : Nat)
  | int (k : Nat)
  deriving DecidableEq, Repr

def Scalar.bytes : Scalar → Nat
  | .bool => 1
  | .uint k | .int k => k

/-- The Lean value (bool as 0/1) is representable: R1's range check. -/
def Scalar.InRange : Scalar → Int → Prop
  | .bool, v => v = 0 ∨ v = 1
  | .uint k, v => 0 ≤ v ∧ v < ((256 ^ k : Nat) : Int)
  | .int k, v => 0 < k ∧ -((256 ^ k : Nat) / 2 : Nat) ≤ v ∧ v < ((256 ^ k : Nat) / 2 : Nat)

/-- solc's bytes: unsigned and bool big-endian, signed two's complement. -/
def Scalar.enc : Scalar → Int → List Nat
  | .bool, v => be 1 v.toNat
  | .uint k, v => be k v.toNat
  | .int k, v => be k (v % (256 ^ k : Nat)).toNat

def Scalar.dec : Scalar → List Nat → Int
  | .bool, bs => if unbe bs = 0 then 0 else 1
  | .uint _, bs => unbe bs
  | .int k, bs => if unbe bs * 2 < 256 ^ k then unbe bs else (unbe bs : Int) - (256 ^ k : Nat)

theorem Scalar.dec_enc (s : Scalar) (v : Int) (h : s.InRange v) : s.dec (s.enc v) = v := by
  cases s with
  | bool =>
    rcases h with rfl | rfl <;> decide
  | uint k =>
    obtain ⟨h0, h1⟩ := h
    simp only [dec, enc]
    rw [unbe_be k v.toNat (by omega)]
    omega
  | int k =>
    obtain ⟨hk, h0, h1⟩ := h
    have pos : 0 < 256 ^ k := Nat.pow_pos (by decide)
    simp only [dec, enc]
    by_cases hv : 0 ≤ v
    · have e : v % ((256 ^ k : Nat) : Int) = v := Int.emod_eq_of_lt hv (by omega)
      rw [e, unbe_be k v.toNat (by omega)]
      split <;> omega
    · have e : v % ((256 ^ k : Nat) : Int) = v + (256 ^ k : Nat) := by
        rw [← Int.add_emod_right]; exact Int.emod_eq_of_lt (by omega) (by omega)
      rw [e, unbe_be k (v + (256 ^ k : Nat)).toNat (by omega)]
      split <;> omega

theorem Scalar.enc_length (s : Scalar) (v : Int) : (s.enc v).length = s.bytes := by
  cases s <;> simp [enc, bytes, be_length]

theorem Scalar.dec_zero (s : Scalar) : s.dec ((List.range s.bytes).map fun _ => 0) = 0 := by
  cases s <;> simp only [dec, bytes, unbe_zeros] <;> simp [Nat.pow_pos]

/-- Value-typed paths with solc's scalar encodings, the default zero. -/
def scalarPaths (scalar : P → Scalar) (place : P → Nat × Nat) (find : P → Option Int) : Paths P Int where
  loc p := ⟨(place p).1, (place p).2, (scalar p).bytes⟩
  find := find
  dflt _ := 0
  enc p := (scalar p).enc
  dec p := (scalar p).dec

/-- R7 for value-typed paths: from R1, R2, the enumeration premise `en` (every found
value in range, with its obligation) and `KeccakSeparated`, every path decodes from the
world's bytes to the Lean read, or to zero where the read fails. -/
theorem scalarReadCorrespondence (W : World) (obs : List (Loc × List Nat)) (scalar : P → Scalar)
    (place : P → Nat × Nat) (find : P → Option Int) (r1 : R1 W obs) (r2 : R2 W obs)
    (en : ∀ p v, find p = some v → (scalar p).InRange v ∧
      (((place p).1, (place p).2, (scalar p).bytes) , (scalar p).enc v) ∈
        obs.map (fun o => ((o.1.slot, o.1.start, o.1.size), o.2)))
    (ks : KeccakSeparated (scalarPaths scalar place find) obs) (p : P) :
    (scalar p).dec (read W ⟨(place p).1, (place p).2, (scalar p).bytes⟩) = (find p).getD 0 := by
  refine readCorrespondence W obs (scalarPaths scalar place find) r1 r2 ?_ ks ?_ p
  · intro p v hf
    obtain ⟨range, mem⟩ := en p v hf
    obtain ⟨⟨⟨s, o, n⟩, bs⟩, m, e⟩ := List.mem_map.mp mem
    simp only [Prod.mk.injEq] at e
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := e
    exact ⟨m, (scalar p).dec_enc v range⟩
  · intro p; exact (scalar p).dec_zero

/-! ### Instantiation, first fragment: value roots and value-to-value mappings

The paths of value roots and of `mapping(K => V)` roots with a value type `V`, read by
`SVal.find`, placed by solc's rules from a slot and cell position (`entryStart` gives a
`packedLayout` entry's) and, for a mapping entry, right-aligned in slot
`hash (key ‖ slot)` for an abstract `hash` (keccak256 in the reference machine).
`fragmentReadCorrespondence` is R7 for them from R1 and R2 against `obligations`, the
explicit `KeccakSeparated`, the written values in range (`InRanges`) and every mapping's
default zero (`DefaultsZero`).

Scope. R2 covers the whole world, so the theorem applies only where every nonzero
storage byte belongs to these roots. `obligations` is computed from the Lean state's
entries; nothing here proves it equal to the JS checker's. A root's `Scalar` is a
parameter here; `contractRoots` (the second fragment) derives it from the declared
width. `InRanges` holds outright for word-wide roots (`inRanges_of_word`); for a
narrower width it is where the type enters, assumed rather than proved from the
semantics. Still open: dynamic arrays inside arrays; inside structs their roots
(`deepDynRoots`, a superset of `contractDynRoots`) are tied to the arrays
they read by `deepDynRoots_read` (values only; slot and scalar not tied to the layout); fixed arrays of reference types, nested mappings, `bytesN` values and keys, and
`KeccakSeparated` itself. Credit stays partial. -/

/-- A primitive storage value as the integer solc stores (a `bool` 0 or 1). -/
def primInt {p : PrimTy} : SVal (.prim p) → Int
  | .prim x => PrimTy.key x

/-- A root of the fragment: its stored value and solc's scalar form, with its place: a
value root's slot and cell position; a mapping root's slot. -/
inductive Root where
  | value {p : PrimTy} (s : Scalar) (v : SVal (.prim p)) (slot start : Nat)
  | mapping {K p : PrimTy} (s : Scalar) (v : SVal (.ref (.mapping K (.prim p)))) (slot : Nat)

/-- What selects a path below a root: nothing for a value root, a key for a mapping. -/
@[reducible] def Root.Key : Root → Type
  | .value .. => Unit
  | @Root.mapping K .. => K.Denote

def Root.scalar : Root → Scalar
  | .value s .. | .mapping s .. => s

/-- What the Lean state reads at a path, by `SVal.find`: a mapping's default for an
absent key. -/
def Root.find : (r : Root) → r.Key → Option Int
  | .value _ v .., _ => (v.find .nil).map primInt
  | .mapping _ v _, k => (v.find (.key k .nil)).map primInt

/-- The paths written: a value root, a key present in a mapping's entries. -/
def Root.written : (r : Root) → r.Key → Option Int
  | .value _ v .., _ => some (primInt v)
  | .mapping _ (.map m _) _, k => (Semantics.lookupBy k m.toList).map primInt

/-- The 32-byte word a key is hashed as: a number padded (signed sign-extended), a
`bool` 0 or 1. -/
def keyWord {K : PrimTy} (k : K.Denote) : List Nat := be 32 (PrimTy.key k % (2 ^ 256 : Nat)).toNat

/-- solc's place of a path: a value root's own; a mapping entry's value right-aligned
in slot `hash (key ‖ slot)`. -/
def Root.place (hash : List Nat → Nat) : (r : Root) → r.Key → Nat × Nat
  | .value _ _ slot start, _ => (slot, start)
  | .mapping s _ slot, k => (hash (keyWord k ++ be 32 slot), 32 - s.bytes)

/-- The cell position of a `packedLayout` value entry: `bytes` bytes at solc byte
offset `offset`, counted from the least significant end. -/
def entryStart (e : Layout.Entry) : Nat := 32 - e.offset - e.bytes

theorem entryStart_fits (e : Layout.Entry) (h : e.offset + e.bytes ≤ 32) :
    entryStart e + e.bytes ≤ 32 := by
  unfold entryStart; omega

/-- Every placed entry starts a slot or ends within it. -/
theorem placeAll_fits : ∀ (ms : List (String × Layout.Shape × Lean.Json)) (s o : Nat),
    ∀ e ∈ (Layout.placeAll ms s o).1, e.offset = 0 ∨ e.offset + e.bytes ≤ 32
  | [], _, _, e, h => by simp [Layout.placeAll] at h
  | (x, .value k, t) :: rest, s, o, e, h => by
    simp only [Layout.placeAll, List.mem_cons] at h
    rcases h with rfl | h
    · by_cases c : o + k ≤ 32 <;> simp [c]
    · exact placeAll_fits rest _ _ e h
  | (x, .slots n, t) :: rest, s, o, e, h => by
    simp only [Layout.placeAll, List.mem_cons] at h
    rcases h with rfl | h
    · exact .inl rfl
    · exact placeAll_fits rest _ _ e h

/-- The paths below a list of roots. -/
abbrev FPath (rs : List Root) := { x : (r : Root) × r.Key // x.1 ∈ rs }

/-- The obligations of a root: one per written path, its bytes at its place. -/
def Root.obligations (hash : List Nat → Nat) : Root → List (Loc × List Nat)
  | .value s v slot start => [(⟨slot, start, s.bytes⟩, s.enc (primInt v))]
  | .mapping s (.map m _) slot => m.toList.map fun e =>
      (⟨hash (keyWord e.1 ++ be 32 slot), 32 - s.bytes, s.bytes⟩,
        s.enc (((Semantics.lookupBy e.1 m.toList).map primInt).getD 0))

def obligations (hash : List Nat → Nat) (rs : List Root) : List (Loc × List Nat) :=
  rs.flatMap (Root.obligations hash)

/-- The fragment's paths as abstract value-typed paths. -/
def fragmentPaths (hash : List Nat → Nat) (rs : List Root) : Paths (FPath rs) Int :=
  scalarPaths (fun p => p.1.1.scalar) (fun p => p.1.1.place hash p.1.2) (fun p => p.1.1.written p.1.2)

/-- Every written value is representable in its root's scalar form. -/
def InRanges (rs : List Root) : Prop := ∀ r ∈ rs, ∀ k v, r.written k = some v → r.scalar.InRange v

/-- Every unwritten path (a mapping key outside the entries) reads zero by `SVal.find`:
the mapping's default is zero, as in canonical storage. -/
def DefaultsZero (rs : List Root) : Prop :=
  ∀ r ∈ rs, ∀ k, r.written k = none → r.find k = some 0

theorem unbe_foldl (a : Nat) (ys : List Nat) :
    ys.foldl (fun a b => a * 256 + b) a = a * 256 ^ ys.length + unbe ys := by
  induction ys generalizing a with
  | nil => simp [unbe]
  | cons y ys ih =>
    simp only [List.foldl_cons, unbe, Nat.zero_mul, Nat.zero_add] at ih ⊢
    rw [ih, ih y, List.length_cons, Nat.pow_succ, Nat.add_mul, Nat.add_assoc]
    congr 1; rw [Nat.mul_comm (256 ^ ys.length) 256, Nat.mul_assoc]

theorem unbe_append_all (xs ys : List Nat) : unbe (xs ++ ys) = unbe xs * 256 ^ ys.length + unbe ys := by
  rw [unbe, List.foldl_append]; exact unbe_foldl _ ys

theorem obligations_mem (hash : List Nat → Nat) (r : Root) (k : r.Key) (v : Int)
    (h : r.written k = some v) :
    (⟨(r.place hash k).1, (r.place hash k).2, r.scalar.bytes⟩, r.scalar.enc v) ∈
      r.obligations hash := by
  cases r with
  | value s x slot start =>
    simp only [Root.written, Option.some.injEq] at h
    subst h; simp [Root.obligations, Root.place, Root.scalar]
  | mapping s x slot =>
    cases x with
    | map m d =>
      simp only [Root.written, Option.map_eq_some_iff] at h
      obtain ⟨y, hy, rfl⟩ := h
      refine List.mem_map.mpr ⟨(k, y), Semantics.lookupBy_eq_some_mem hy, ?_⟩
      simp [hy, Root.scalar, Root.place]

/-- R7 for the fragment: every path decodes, from the world's bytes at solc's place for
it, to what `SVal.find` reads there. -/
theorem fragmentReadCorrespondence (hash : List Nat → Nat) (rs : List Root) (W : World)
    (r1 : R1 W (obligations hash rs)) (r2 : R2 W (obligations hash rs))
    (ks : KeccakSeparated (fragmentPaths hash rs) (obligations hash rs))
    (ir : InRanges rs) (dz : DefaultsZero rs) (p : FPath rs) :
    p.1.1.scalar.dec (read W ⟨(p.1.1.place hash p.1.2).1, (p.1.1.place hash p.1.2).2,
      p.1.1.scalar.bytes⟩) = (p.1.1.find p.1.2).getD 0 := by
  have h := scalarReadCorrespondence W (obligations hash rs) (fun p : FPath rs => p.1.1.scalar)
    (fun p => p.1.1.place hash p.1.2) (fun p => p.1.1.written p.1.2) r1 r2 ?_ ks p
  · rw [h]
    cases hw : p.1.1.written p.1.2 with
    | none => simp [dz _ p.2 _ hw]
    | some v =>
      obtain ⟨⟨r, k⟩, hr⟩ := p
      cases r with
      | value s x slot start =>
        simp only [Root.written, Option.some.injEq] at hw
        subst hw; cases x; rfl
      | mapping s x slot =>
        cases x with
        | map m d =>
          simp only [Root.written, Option.map_eq_some_iff] at hw
          obtain ⟨y, hy, rfl⟩ := hw
          simp [Root.find, SVal.find_key, hy, SVal.find_nil]
  · intro p v hf
    refine ⟨ir _ p.2 _ _ hf, List.mem_map.mpr ⟨_, List.mem_flatMap.mpr ⟨p.1.1, p.2,
      obligations_mem hash p.1.1 p.1.2 v hf⟩, rfl⟩⟩

/-! ### Instantiation, second fragment: the fragment's roots of a contract's storage

`contractRoots` builds the first fragment's roots from a contract's storage: each
persistent value root and `mapping(K => V)` root with value types `K` and `V`, at its
`packedLayout` slot and cell position, with the scalar form its declared width gives
(`scalarOf`, sized as `Layout.valueBytes` sizes it: `scalarOf_bytes`). A value root's
cell position comes from the entry (`entryStart`), and a value root whose entry does
not hold its scalar's bytes within one slot is left out. On `packedLayout`'s own
entries that check always passes for a persistent value member with a scalar form
(`rootOf_prim_isSome`). Every root fits its slot (`contractRoots_fits`): a value root
by that check, a mapping value by its scalar's size (`scalarOf_le`). A struct root
contributes its members' roots, nested structs included, from the struct's slot by
`memberLayout` and the struct's widths (`rootsOfVal`); a member's root holds the member's
value, which (member names being distinct) is what `SVal.find` reads at the struct's
`.field` path (`SVal.find_field`; one level, shifted: `rootsOfVal_struct_member`, then
`rootsOfVal_prim`).
A fixed array of a value type contributes one root per element, packed from the array's
slot (`elemRoots`); element `i`'s root holds `xs.toList[i]`, which is what `SVal.find`
reads at `.atF i` (`fixed_roots_read`; for a member,
`rootsOfVal_fixed_read`). Each top-level root is a `FieldMember` (`contractRoots_member`);
a value member's root holds its value (`rootsOfVal_prim`), a value mapping's is the
mapping at its slot (`rootsOfVal_mapping`). Composed over nested structs, every root
carries the value `SVal.find` reads in some root variable at some path
(`contractRoots_read`, for fixed arrays of at most `2^256` elements); that theorem relates
values only, not the root's slot or offset to the path. The completeness lemma
`rootOf_prim_isSome` covers top-level value members only. Left out: dynamic arrays,
fixed arrays of reference types, nested mappings, `bytesN` values and `bytesN` keys, so
R2 over `obligations` can hold only for a world whose bytes at those roots (array
lengths and elements, …) are zero. Transient roots are not in persistent storage at all. -/

/-- A number of `k` bytes, signed for an `int`. -/
def numScalar : PrimTy → Nat → Scalar
  | .int, k => .int k
  | _, k => .uint k

/-- solc's scalar form of a value position from the width rows at `path`: `none` for a
`bytesN` (left-aligned, not a number) or a width solc has no type of. -/
def scalarOf (widths : List (Name × Nat)) (path : String) : PrimTy → Option Scalar
  | .bool => some .bool
  | p =>
    match Semantics.lookupBy (path ++ "#address") widths, Semantics.lookupBy (path ++ "#bytes") widths,
        Semantics.lookupBy path widths with
    | none, none, none =>
      if (Semantics.lookupBy (path ++ "#enum") widths).isSome then some (.uint 1) else some (numScalar p 32)
    | some _, _, _ => some (.uint 20)
    | none, some _, _ => none
    | none, none, some w => if w % 8 = 0 ∧ 8 ≤ w ∧ w < 256 then some (numScalar p (w / 8)) else none

/-- The scalar has the bytes `packedLayout` places. -/
theorem scalarOf_bytes (widths : List (Name × Nat)) (path : String) (p : PrimTy) (s : Scalar)
    (h : scalarOf widths path p = some s) : Layout.valueBytes widths path p = some s.bytes := by
  cases p with
  | bool => simp only [scalarOf, Option.some.injEq] at h; subst h; rfl
  | uint | int =>
    simp only [scalarOf, Layout.valueBytes] at h ⊢
    revert h
    cases Semantics.lookupBy (path ++ "#address") widths <;>
      cases Semantics.lookupBy (path ++ "#bytes") widths <;>
      cases Semantics.lookupBy path widths <;> intro h <;> (repeat' split at h) <;>
      simp_all <;> subst_vars <;> simp [numScalar, Scalar.bytes]

/-- The fragment's root for the member `x : T` holding `v`, placed by the entries `es`. -/
def rootOf (widths : List (Name × Nat)) (es : List Layout.Entry) (x : Name) :
    (T : Ty) → SVal T → Option Root
  | .prim p, v => do
    let e ← es.find? (·.label == x)
    let s ← scalarOf widths x p
    -- The entry must hold the scalar's bytes within its slot.
    if e.bytes = s.bytes ∧ e.offset + e.bytes ≤ 32 then pure (.value s v e.slot (entryStart e)) else none
  | .ref (.mapping K (.prim p)), v => do
    let e ← es.find? (·.label == x)
    -- A key hashes as a number (`keyWord`); a `bytesN` key is left-aligned: left out.
    let _ ← scalarOf widths (x ++ "{}") K
    let s ← scalarOf widths (x ++ "[]") p
    pure (.mapping s v e.slot)
  | _, _ => none

/-- A root offset by `b` slots: a struct member's, from its struct's slot. -/
def Root.shift (b : Nat) : Root → Root
  | .value s v slot start => .value s v (b + slot) start
  | .mapping s v slot => .mapping s v (b + slot)

/-- The roots of a fixed array's value elements from index `i`, packed `⌊32/k⌋` to a slot
from `slot` as `Layout.elementLayout` places them: element `i` at slot
`slot + i / per`, solc offset `(i mod per)·k`. -/
def elemRoots {p : PrimTy} (s : Scalar) (slot : Nat) : Nat → List (SVal (.prim p)) → List Root
  | _, [] => []
  | i, y :: ys => .value s y (slot + i / (32 / s.bytes)) (32 - i % (32 / s.bytes) * s.bytes - s.bytes) ::
      elemRoots s slot (i + 1) ys

mutual
/-- The fragment's roots of the member `x` holding `v`: a struct's members' roots, from
the struct's slot by `memberLayout` and the struct's widths; else `rootOf`'s. -/
def rootsOfVal (widths : List (Name × Nat)) (es : List Layout.Entry) (x : Name) :
    (T : Ty) → SVal T → List Root
  | _, @SVal.struct s fs =>
    match es.find? (·.label == x), Layout.memberLayout s with
    | some e, some ms => (rootsOfFields (Semantics.structWidths s) ms fs).map (Root.shift e.slot)
    | _, _ => []
  | _, @SVal.fixed (.prim p) _ xs =>
    match es.find? (·.label == x), scalarOf widths (x ++ "[]") p with
    | some e, some s => elemRoots s e.slot 0 xs.toList
    | _, _ => []
  | T, v => (rootOf widths es x T v).toList

/-- The fragment's roots among the members `fs`, in order. -/
def rootsOfFields (widths : List (Name × Nat)) (es : List Layout.Entry) :
    {fs : List (Name × Ty)} → SFields fs → List Root
  | _, .nil => []
  | _, @SFields.cons x T _ v rest => rootsOfVal widths es x T v ++ rootsOfFields widths es rest
end

/-- The fragment's roots of a contract's storage; none without a layout. -/
def contractRoots (C : Contract) (st : Storage C) : List Root :=
  match Layout.packedLayout C with
  | some es => rootsOfFields C.widths es st
  | none => []

/-- A root's place lies within one 32-byte slot. -/
def Root.Fits : Root → Prop
  | .value s _ _ start => start + s.bytes ≤ 32
  | .mapping s _ _ => s.bytes ≤ 32

theorem scalarOf_le (widths : List (Name × Nat)) (path : String) (p : PrimTy) (s : Scalar)
    (h : scalarOf widths path p = some s) : s.bytes ≤ 32 := by
  cases p with
  | bool => simp only [scalarOf, Option.some.injEq] at h; subst h; decide
  | uint | int =>
    simp only [scalarOf] at h
    revert h
    cases Semantics.lookupBy (path ++ "#address") widths <;>
      cases Semantics.lookupBy (path ++ "#bytes") widths <;>
      cases Semantics.lookupBy path widths <;> intro h <;> (repeat' split at h) <;>
      simp_all <;> subst_vars <;> simp [numScalar, Scalar.bytes] <;> omega

theorem rootOf_fits (widths : List (Name × Nat)) (es : List Layout.Entry) (x : Name) :
    (T : Ty) → (v : SVal T) → ∀ r ∈ rootOf widths es x T v, r.Fits
  | .prim p, v, r, h => by
    simp only [rootOf, Option.mem_def, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨e, -, s, hs, h⟩ := h
    split at h
    · rename_i c; simp only [pure, Option.some.injEq] at h; subst h
      simp only [Root.Fits, entryStart]; omega
    · cases h
  | .ref (.mapping K (.prim p)), v, r, h => by
    simp only [rootOf, Option.mem_def, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨e, -, _, -, s, hs, h⟩ := h
    simp only [pure, Option.some.injEq] at h; subst h
    exact scalarOf_le _ _ _ _ hs
  | .ref (.mapping _ (.ref _)), _, _, h => by simp [rootOf] at h
  | .ref (.array _), _, _, h => by simp [rootOf] at h
  | .ref (.fixed _ _), _, _, h => by simp [rootOf] at h
  | .ref (.struct _), _, _, h => by simp [rootOf] at h

theorem elemRoots_fits {p : PrimTy} (s : Scalar) (hs : s.bytes ≤ 32) (slot : Nat) :
    ∀ (i : Nat) (ys : List (SVal (.prim p))), ∀ r ∈ elemRoots s slot i ys, r.Fits
  | _, [], r, h => by simp [elemRoots] at h
  | i, y :: ys, r, h => by
    simp only [elemRoots, List.mem_cons] at h
    rcases h with rfl | h
    · simp only [Root.Fits]; omega
    · exact elemRoots_fits s hs slot (i + 1) ys r h

theorem Root.shift_fits (b : Nat) (r : Root) (h : r.Fits) : (r.shift b).Fits := by
  cases r <;> exact h

mutual
theorem rootsOfVal_fits (widths : List (Name × Nat)) (es : List Layout.Entry) (x : Name) :
    (T : Ty) → (v : SVal T) → ∀ r ∈ rootsOfVal widths es x T v, r.Fits
  | _, @SVal.struct s fs, r, h => by
    simp only [rootsOfVal] at h
    split at h
    · rename_i e ms _ _
      obtain ⟨r', h', rfl⟩ := List.mem_map.mp h
      exact Root.shift_fits _ _ (rootsOfFields_fits _ ms fs r' h')
    · simp at h
  | _, .prim v, r, h => rootOf_fits widths es x _ _ r (by simpa [rootsOfVal] using h)
  | _, .array e sh hn, r, h => rootOf_fits widths es x _ _ r (by simpa [rootsOfVal] using h)
  | _, @SVal.fixed (.prim p) _ xs, r, h => by
    simp only [rootsOfVal] at h
    split at h
    · rename_i e s _ hs
      exact elemRoots_fits s (scalarOf_le _ _ _ _ hs) e.slot 0 xs.toList r h
    · simp at h
  | _, @SVal.fixed (.ref _) _ e, r, h => rootOf_fits widths es x _ _ r (by simpa [rootsOfVal] using h)
  | _, .map m d, r, h => rootOf_fits widths es x _ _ r (by simpa [rootsOfVal] using h)

theorem rootsOfFields_fits (widths : List (Name × Nat)) (es : List Layout.Entry) :
    {fs : List (Name × Ty)} → (x : SFields fs) → ∀ r ∈ rootsOfFields widths es x, r.Fits
  | _, .nil, r, h => by simp [rootsOfFields] at h
  | _, @SFields.cons y T _ v rest, r, h => by
    simp only [rootsOfFields, List.mem_append] at h
    rcases h with h | h
    · exact rootsOfVal_fits widths es y T v r h
    · exact rootsOfFields_fits widths es rest r h
end

/-- Every root `contractRoots` builds lies within one slot: start + size ≤ 32. -/
theorem contractRoots_fits (C : Contract) (st : Storage C) : ∀ r ∈ contractRoots C st, r.Fits := by
  unfold contractRoots
  split
  · exact rootsOfFields_fits _ _ st
  · simp

/-- The word-wide scalar form of a type: a `bool`, a `uint256` or an `int256`. -/
def wordScalar : PrimTy → Scalar
  | .bool => .bool
  | p => numScalar p 32

/-- Every Lean value fits its type's word-wide form: `InRanges` needs no premise there. -/
theorem wordScalar_inRange {p : PrimTy} (v : SVal (.prim p)) : (wordScalar p).InRange (primInt v) := by
  have e1 : ((256 ^ 32 : Nat) : Int) = ((2 ^ 256 : Nat) : Int) := by decide
  have e2 : (((256 ^ 32 : Nat) / 2 : Nat) : Int) = ((2 ^ 255 : Nat) : Int) := by decide
  cases v with
  | prim x =>
    cases p with
    | bool => cases x <;> simp [wordScalar, primInt, PrimTy.key, Scalar.InRange]
    | uint =>
      have h := x.2
      simp only [PrimTy.inRange, decide_eq_true_eq] at h
      simp only [wordScalar, numScalar, Scalar.InRange, primInt, PrimTy.key, e1]
      exact h
    | int =>
      have h := x.2
      simp only [PrimTy.inRange, decide_eq_true_eq] at h
      simp only [wordScalar, numScalar, Scalar.InRange, primInt, PrimTy.key, e2]
      exact ⟨by decide, h⟩

/-- A root in its type's word-wide form. -/
def Root.Word : Root → Prop
  | @Root.value p s .. => s = wordScalar p
  | @Root.mapping _ p s .. => s = wordScalar p

/-- `InRanges` for roots all in word-wide form, from the value types alone. -/
theorem inRanges_of_word (rs : List Root) (h : ∀ r ∈ rs, r.Word) : InRanges rs := by
  intro r hr k v hw
  have hword := h r hr
  cases r with
  | value s x slot start =>
    simp only [Root.Word] at hword; subst hword
    simp only [Root.written, Option.some.injEq] at hw; subst hw
    exact wordScalar_inRange x
  | mapping s x slot =>
    simp only [Root.Word] at hword; subst hword
    cases x with
    | map m d =>
      simp only [Root.written, Option.map_eq_some_iff] at hw
      obtain ⟨y, -, rfl⟩ := hw
      exact wordScalar_inRange y

/-- A mapping root's default is its value type's default, as in canonical storage
(`canonH`, `Typing/Reachability.lean`). -/
def Root.DfltDefault : Root → Prop
  | .value .. => True
  | @Root.mapping _ p _ (.map _ d) _ => d = SVal.dflt (.prim p)

theorem primInt_dflt (p : PrimTy) : primInt (SVal.dflt (.prim p)) = 0 := by
  cases p <;> rfl

/-- `DefaultsZero` for roots whose mapping defaults are the type's default. -/
theorem defaultsZero_of_dflt (rs : List Root) (h : ∀ r ∈ rs, r.DfltDefault) : DefaultsZero rs := by
  intro r hr k hw
  have hd := h r hr
  cases r with
  | value s x slot start => simp [Root.written] at hw
  | mapping s x slot =>
    cases x with
    | map m d =>
      simp only [Root.DfltDefault] at hd; subst hd
      simp only [Root.written, Option.map_eq_none_iff] at hw
      simp only [Root.find, SVal.find_key, hw, SVal.find_nil, Option.map_some, primInt_dflt]

/-! The slot check never drops a value root of `packedLayout`'s own: the entry labelled
by a persistent value member holds its scalar's bytes within one slot. -/

theorem placeAll_find (x : String) (k : Nat) (hk : k ≤ 32) :
    ∀ (ms : List (String × Layout.Shape × Lean.Json)) (s o : Nat) (t : Lean.Json),
    ms.find? (·.1 == x) = some (x, .value k, t) →
    ∃ e, (Layout.placeAll ms s o).1.find? (·.label == x) = some e ∧ e.bytes = k ∧ e.offset + k ≤ 32
  | [], _, _, _, h => by simp at h
  | (y, .value j, u) :: rest, s, o, t, h => by
    by_cases hy : y = x
    · subst hy
      simp only [List.find?_cons, beq_self_eq_true, Option.some.injEq, Prod.mk.injEq,
        Layout.Shape.value.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      refine ⟨⟨y, if o + j ≤ 32 then s else s + 1, if o + j ≤ 32 then o else 0, j, u⟩,
        by simp [Layout.placeAll], rfl, ?_⟩
      by_cases c : o + j ≤ 32 <;> simp [c] <;> omega
    · have h' : rest.find? (·.1 == x) = some (x, .value k, t) := by
        simpa [List.find?_cons, hy] using h
      obtain ⟨e, he, hb, ho⟩ := placeAll_find x k hk rest (if o + j ≤ 32 then s else s + 1)
        ((if o + j ≤ 32 then o else 0) + j) t h'
      exact ⟨e, by simp [Layout.placeAll, hy, he], hb, ho⟩
  | (y, .slots n, u) :: rest, s, o, t, h => by
    by_cases hy : y = x
    · subst hy; simp at h
    · have h' : rest.find? (·.1 == x) = some (x, .value k, t) := by
        simpa [List.find?_cons, hy] using h
      obtain ⟨e, he, hb, ho⟩ := placeAll_find x k hk rest ((if o = 0 then s else s + 1) + n) 0 t h'
      exact ⟨e, by simp [Layout.placeAll, hy, he], hb, ho⟩

theorem shapes_find (w : List (Name × Nat)) (x : Name) (p : PrimTy) :
    ∀ (vs : List (Name × Ty)) (ms : List (String × Layout.Shape × Lean.Json)),
    vs.mapM (fun (x, t) => (Layout.shape Layout.depth w x t).map (x, ·)) = some ms →
    Semantics.lookupBy x vs = some (.prim p) →
    ∃ k t, Layout.valueBytes w x p = some k ∧ ms.find? (·.1 == x) = some (x, .value k, t)
  | [], _, _, h => by simp [Semantics.lookupBy] at h
  | (y, T) :: rest, ms, hm, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hm
    obtain ⟨b, ⟨sh, hsh, rfl⟩, bs, hbs, hms⟩ := hm
    simp only [pure, Option.some.injEq] at hms; subst hms
    simp only [Semantics.lookupBy] at h
    split at h
    · rename_i hxy; subst hxy
      simp only [Option.some.injEq] at h; subst h
      simp only [Layout.shape, Option.map_eq_some_iff] at hsh
      obtain ⟨k, hk, rfl⟩ := hsh
      exact ⟨k, Layout.typeNode k "inplace" [], hk, by simp⟩
    · rename_i hxy
      obtain ⟨k, t, hk, hf⟩ := shapes_find w x p rest bs hbs h
      exact ⟨k, t, hk, by simp [Ne.symm hxy, hf]⟩

/-- A persistent value member with a scalar form always gets its root: the slot check in
`rootOf` passes on `packedLayout`'s own entry for it. -/
theorem rootOf_prim_isSome (C : Contract) (es : List Layout.Entry) (hes : Layout.packedLayout C = some es)
    (x : Name) (p : PrimTy) (v : SVal (.prim p)) (s : Scalar)
    (hx : Semantics.lookupBy x (C.vars.filter fun (v : Name × Ty) => !C.transientRoots.contains v.1) =
      some (.prim p))
    (hs : scalarOf C.widths x p = some s) : (rootOf C.widths es x (.prim p) v).isSome := by
  simp only [Layout.packedLayout, Option.map_eq_some_iff] at hes
  obtain ⟨ms, hms, rfl⟩ := hes
  obtain ⟨k, t, hk, hf⟩ := shapes_find C.widths x p _ ms hms hx
  have hkb : k = s.bytes := by
    rw [scalarOf_bytes _ _ _ _ hs] at hk; exact (Option.some.inj hk).symm
  subst hkb
  obtain ⟨e, he, hb, ho⟩ := placeAll_find x s.bytes (scalarOf_le _ _ _ _ hs) ms 0 0 t hf
  simp [rootOf, he, hs, hb, ho]

/-! ### Instantiation: top-level dynamic arrays of a value type

A dynamic array at slot `p` keeps its length word at `p` and its elements packed from
slot `hash (p)` (keccak256 of the padded slot). `contractDynRoots` gives, for each
top-level persistent `T[]` of a value type `T`, the length root and one root per slot
`SVal.find` reads: the live elements and the shadow past the end. On tight storage
(`tightH`, `Typing/Tight.lean`) a value array's shadow is all defaults, so its
obligations are zero bytes, as solc leaves the slots it pops. The R7 theorem applies to
`contractRoots C st ++ contractDynRoots hash C st`. `deepDynRoots` (below) also takes
those inside structs and replaces `contractDynRoots` there (it includes the top-level ones);
those inside other arrays are left out. The roots cover the shadow too, so there are more element
roots than the length word counts. Each root is a `dynRoots` root of a member
(`contractDynRoots_member`); when live and shadow together are shorter than `2^256` it is
that member's length word or a `.at` read of it (`dynRoots_read`, premise `hlen`). -/

/-- A dynamic value array at `slot`: its length word, then its elements from `hash slot`. -/
def dynRoots (hash : List Nat → Nat) {p : PrimTy} (s : Scalar) (slot n : Nat) (hn : n < 2 ^ 256)
    (ys : List (SVal (.prim p))) : List Root :=
  .value (p := .uint) (.uint 32) (.prim ⟨n, by simp only [PrimTy.inRange, decide_eq_true_eq]; omega⟩) slot 0 ::
    elemRoots s (hash (be 32 slot)) 0 ys

/-- The dynamic-array roots among the members `fs`, in order. -/
def dynFieldRoots (hash : List Nat → Nat) (widths : List (Name × Nat)) (es : List Layout.Entry) :
    {fs : List (Name × Ty)} → SFields fs → List Root
  | _, .nil => []
  | _, @SFields.cons x _ _ (@SVal.array (.prim p) n xs sh hn) rest =>
    (match es.find? (·.label == x), scalarOf widths (x ++ "[]") p with
      | some e, some s => dynRoots hash s e.slot n hn (xs.toList ++ sh.toList)
      | _, _ => []) ++ dynFieldRoots hash widths es rest
  | _, .cons _ rest => dynFieldRoots hash widths es rest

/-- The roots of a contract's top-level dynamic value arrays. -/
def contractDynRoots (hash : List Nat → Nat) (C : Contract) (st : Storage C) : List Root :=
  match Layout.packedLayout C with
  | some es => dynFieldRoots hash C.widths es st
  | none => []

theorem dynFieldRoots_fits (hash : List Nat → Nat) (widths : List (Name × Nat)) (es : List Layout.Entry) :
    {fs : List (Name × Ty)} → (x : SFields fs) → ∀ r ∈ dynFieldRoots hash widths es x, r.Fits
  | _, .nil, r, h => by simp [dynFieldRoots] at h
  | _, @SFields.cons x _ _ (@SVal.array (.prim p) n xs sh hn) rest, r, h => by
    simp only [dynFieldRoots, List.mem_append] at h
    rcases h with h | h
    · split at h
      · rename_i e s _ hs
        simp only [dynRoots, List.mem_cons] at h
        rcases h with rfl | h
        · simp [Root.Fits, Scalar.bytes]
        · exact elemRoots_fits s (scalarOf_le _ _ _ _ hs) _ 0 _ r h
      · simp at h
    · exact dynFieldRoots_fits hash widths es rest r h
  | _, @SFields.cons _ _ _ (.prim _) rest, r, h => dynFieldRoots_fits hash widths es rest r (by simpa [dynFieldRoots] using h)
  | _, @SFields.cons _ _ _ (.struct _) rest, r, h => dynFieldRoots_fits hash widths es rest r (by simpa [dynFieldRoots] using h)
  | _, @SFields.cons _ _ _ (@SVal.array (.ref _) _ _ _ _) rest, r, h =>
    dynFieldRoots_fits hash widths es rest r (by simpa [dynFieldRoots] using h)
  | _, @SFields.cons _ _ _ (.fixed _) rest, r, h => dynFieldRoots_fits hash widths es rest r (by simpa [dynFieldRoots] using h)
  | _, @SFields.cons _ _ _ (.map _ _) rest, r, h => dynFieldRoots_fits hash widths es rest r (by simpa [dynFieldRoots] using h)

theorem contractDynRoots_fits (hash : List Nat → Nat) (C : Contract) (st : Storage C) :
    ∀ r ∈ contractDynRoots hash C st, r.Fits := by
  unfold contractDynRoots
  split
  · exact dynFieldRoots_fits hash _ _ st
  · simp

theorem elemRoots_dfltDefault {p : PrimTy} (s : Scalar) (slot : Nat) :
    ∀ (i : Nat) (ys : List (SVal (.prim p))), ∀ r ∈ elemRoots s slot i ys, r.DfltDefault
  | _, [], r, h => by simp [elemRoots] at h
  | i, y :: ys, r, h => by
    simp only [elemRoots, List.mem_cons] at h
    rcases h with rfl | h
    · trivial
    · exact elemRoots_dfltDefault s slot (i + 1) ys r h

theorem dynFieldRoots_dflt (hash : List Nat → Nat) (widths : List (Name × Nat)) (es : List Layout.Entry) :
    {fs : List (Name × Ty)} → (x : SFields fs) → ∀ r ∈ dynFieldRoots hash widths es x, r.DfltDefault
  | _, .nil, r, h => by simp [dynFieldRoots] at h
  | _, @SFields.cons x _ _ (@SVal.array (.prim p) n xs sh hn) rest, r, h => by
    simp only [dynFieldRoots, List.mem_append] at h
    rcases h with h | h
    · split at h
      · simp only [dynRoots, List.mem_cons] at h
        rcases h with rfl | h
        · trivial
        · exact elemRoots_dfltDefault _ _ 0 _ r h
      · simp at h
    · exact dynFieldRoots_dflt hash widths es rest r h
  | _, @SFields.cons _ _ _ (.prim _) rest, r, h => dynFieldRoots_dflt hash widths es rest r (by simpa [dynFieldRoots] using h)
  | _, @SFields.cons _ _ _ (.struct _) rest, r, h => dynFieldRoots_dflt hash widths es rest r (by simpa [dynFieldRoots] using h)
  | _, @SFields.cons _ _ _ (@SVal.array (.ref _) _ _ _ _) rest, r, h =>
    dynFieldRoots_dflt hash widths es rest r (by simpa [dynFieldRoots] using h)
  | _, @SFields.cons _ _ _ (.fixed _) rest, r, h => dynFieldRoots_dflt hash widths es rest r (by simpa [dynFieldRoots] using h)
  | _, @SFields.cons _ _ _ (.map _ _) rest, r, h => dynFieldRoots_dflt hash widths es rest r (by simpa [dynFieldRoots] using h)

/-- The dynamic-array roots have no mapping default: `DefaultsZero` holds for them. -/
theorem contractDynRoots_dflt (hash : List Nat → Nat) (C : Contract) (st : Storage C) :
    ∀ r ∈ contractDynRoots hash C st, r.DfltDefault := by
  unfold contractDynRoots
  split
  · exact dynFieldRoots_dflt hash _ _ st
  · simp

/-! ### Element roots are the elements `SVal.find` reads -/

/-- Each element root holds the element at its index `i + j`, placed by that index. -/
theorem elemRoots_mem {p : PrimTy} (s : Scalar) (slot : Nat) :
    ∀ (i : Nat) (ys : List (SVal (.prim p))) (r : Root), r ∈ elemRoots s slot i ys →
      ∃ j y, ys[j]? = some y ∧ r = .value s y (slot + (i + j) / (32 / s.bytes))
        (32 - (i + j) % (32 / s.bytes) * s.bytes - s.bytes)
  | _, [], r, h => by simp [elemRoots] at h
  | i, y :: ys, r, h => by
    simp only [elemRoots, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨0, y, rfl, by simp⟩
    · obtain ⟨j, z, hz, rfl⟩ := elemRoots_mem s slot (i + 1) ys r h
      refine ⟨j + 1, z, by simpa using hz, ?_⟩
      rw [show i + (j + 1) = i + 1 + j by omega]

/-- A fixed array's element `j`, read at `.atF j`. -/
theorem fixed_find_elem {p : PrimTy} {n : Nat} (xs : SVec (.prim p) n) (j : Nat) (y : SVal (.prim p))
    (hy : xs.toList[j]? = some y) (hj : PrimTy.uint.inRange (j : Int) = true) :
    (SVal.fixed xs).find (.atF ⟨(j : Int), hj⟩ .nil) = some y := by
  rw [SVal.find_atF]; simp [hy, SVal.find_nil]

/-- A dynamic array's slot `j`, live or in the shadow, read at `.at j`. -/
theorem array_find_elem {p : PrimTy} {n : Nat} (xs : SVec (.prim p) n) (sh : SList (.prim p))
    (hn : n < 2 ^ 256) (j : Nat) (y : SVal (.prim p)) (hy : (xs.toList ++ sh.toList)[j]? = some y)
    (hj : PrimTy.uint.inRange (j : Int) = true) :
    (SVal.array xs sh hn).find (.at ⟨(j : Int), hj⟩ .nil) = some y := by
  rw [SVal.find_at]; simp [hy, SVal.find_nil]

/-- Every root of a fixed value array (fewer than `2^256` elements) holds what `SVal.find`
reads at `.atF j` for its index `j`, placed by `j`. -/
theorem fixed_roots_read {p : PrimTy} {n : Nat} (s : Scalar) (slot : Nat) (xs : SVec (.prim p) n)
    (hn : n < 2 ^ 256) (r : Root) (h : r ∈ elemRoots s slot 0 xs.toList) :
    ∃ (j : Nat) (hj : PrimTy.uint.inRange (j : Int) = true) (y : SVal (.prim p)),
      (SVal.fixed xs).find (.atF ⟨(j : Int), hj⟩ .nil) = some y ∧
      r = .value s y (slot + j / (32 / s.bytes)) (32 - j % (32 / s.bytes) * s.bytes - s.bytes) := by
  obtain ⟨j, y, hy, rfl⟩ := elemRoots_mem s slot 0 _ r h
  have hjn : j < n := by
    have := (List.getElem?_eq_some_iff.mp hy).1
    simpa [SVec.length_toList] using this
  have hj : PrimTy.uint.inRange (j : Int) = true := by
    simp only [PrimTy.inRange, decide_eq_true_eq]; omega
  exact ⟨j, hj, y, fixed_find_elem xs j y hy hj, by simp⟩

/-- Every element root of a dynamic value array (live slots and shadow fewer than `2^256`,
as `bndH` keeps them) holds what `SVal.find` reads at `.at j` for its index `j`. -/
theorem array_roots_read {p : PrimTy} {n : Nat} (s : Scalar) (slot : Nat) (xs : SVec (.prim p) n)
    (sh : SList (.prim p)) (hn : n < 2 ^ 256) (hlen : n + sh.toList.length < 2 ^ 256) (r : Root)
    (h : r ∈ elemRoots s slot 0 (xs.toList ++ sh.toList)) :
    ∃ (j : Nat) (hj : PrimTy.uint.inRange (j : Int) = true) (y : SVal (.prim p)),
      (SVal.array xs sh hn).find (.at ⟨(j : Int), hj⟩ .nil) = some y ∧
      r = .value s y (slot + j / (32 / s.bytes)) (32 - j % (32 / s.bytes) * s.bytes - s.bytes) := by
  obtain ⟨j, y, hy, rfl⟩ := elemRoots_mem s slot 0 _ r h
  have hjn : j < n + sh.toList.length := by
    have := (List.getElem?_eq_some_iff.mp hy).1
    simpa [SVec.length_toList] using this
  have hj : PrimTy.uint.inRange (j : Int) = true := by
    simp only [PrimTy.inRange, decide_eq_true_eq]; omega
  exact ⟨j, hj, y, array_find_elem xs sh hn j y hy hj, by simp⟩

/-- A dynamic value array's roots are its length word, holding `n` at `slot`, and element
reads at `.at j` from `hash slot`, shadow included. -/
theorem dynRoots_read (hash : List Nat → Nat) {p : PrimTy} {n : Nat} (s : Scalar) (slot : Nat)
    (xs : SVec (.prim p) n) (sh : SList (.prim p)) (hn : n < 2 ^ 256)
    (hlen : n + sh.toList.length < 2 ^ 256) (r : Root)
    (h : r ∈ dynRoots hash s slot n hn (xs.toList ++ sh.toList)) :
    (∃ hn' : PrimTy.uint.inRange (n : Int) = true,
        r = .value (p := .uint) (.uint 32) (.prim ⟨n, hn'⟩) slot 0) ∨
      ∃ (j : Nat) (hj : PrimTy.uint.inRange (j : Int) = true) (y : SVal (.prim p)),
        (SVal.array xs sh hn).find (.at ⟨(j : Int), hj⟩ .nil) = some y ∧
        r = .value s y (hash (be 32 slot) + j / (32 / s.bytes))
          (32 - j % (32 / s.bytes) * s.bytes - s.bytes) := by
  simp only [dynRoots, List.mem_cons] at h
  rcases h with rfl | h
  · exact .inl ⟨_, rfl⟩
  · exact .inr (array_roots_read s _ xs sh hn hlen r h)

/-- `r` is a `dynRoots` root of a member `x` of `st` whose value (`SFields.get`, the first
member named `x`) is a dynamic value array. -/
def DynMember (hash : List Nat → Nat) (widths : List (Name × Nat)) (es : List Layout.Entry)
    {fs : List (Name × Ty)} (st : SFields fs) (r : Root) : Prop :=
  ∃ (x : Name) (p : PrimTy) (n : Nat) (xs : SVec (.prim p) n) (sh : SList (.prim p))
    (hn : n < 2 ^ 256) (hx : Semantics.lookupBy x fs = some (.ref (.array (.prim p)))),
    st.get hx = SVal.array xs sh hn ∧
    ∃ e s, es.find? (·.label == x) = some e ∧ scalarOf widths (x ++ "[]") p = some s ∧
      r ∈ dynRoots hash s e.slot n hn (xs.toList ++ sh.toList)

/-- Every root `dynFieldRoots` gives over members with distinct names is a `DynMember`. -/
theorem dynFieldRoots_member (hash : List Nat → Nat) (widths : List (Name × Nat))
    (es : List Layout.Entry) :
    {fs : List (Name × Ty)} → (st : SFields fs) → Semantics.nodupKeysB fs = true →
    ∀ r ∈ dynFieldRoots hash widths es st, DynMember hash widths es st r
  | _, .nil, _, r, h => by simp [dynFieldRoots] at h
  | _, @SFields.cons x T fs v rest, hnd, r, h => by
    simp only [Semantics.nodupKeysB, Bool.and_eq_true] at hnd
    have tail : r ∈ dynFieldRoots hash widths es rest → DynMember hash widths es (SFields.cons v rest) r :=
      fun h' => by
      obtain ⟨y, p, n, xs, sh, hn, hy, hget, hr⟩ := dynFieldRoots_member hash widths es rest hnd.2 r h'
      have hne : ¬y = x := by
        rintro rfl; rw [hy] at hnd; simp at hnd
      have hy' : Semantics.lookupBy y ((x, T) :: fs) = some (.ref (.array (.prim p))) := by
        simp only [Semantics.lookupBy, if_neg hne]; exact hy
      exact ⟨y, p, n, xs, sh, hn, hy', by rw [SFields.get_cons, dif_neg hne]; exact hget, hr⟩
    match T, v with
    | .ref (.array (.prim p)), @SVal.array _ n xs sh hn =>
      simp only [dynFieldRoots, List.mem_append] at h
      rcases h with h | h
      · split at h
        · rename_i e s he hs
          have hx : Semantics.lookupBy x ((x, .ref (.array (.prim p))) :: fs) = some (.ref (.array (.prim p))) := by
            simp [Semantics.lookupBy]
          exact ⟨x, p, n, xs, sh, hn, hx, by rw [SFields.get_cons, dif_pos rfl], e, s, he, hs, h⟩
        · simp at h
      · exact tail h
    | _, .prim _ => exact tail (by simpa [dynFieldRoots] using h)
    | _, .struct _ => exact tail (by simpa [dynFieldRoots] using h)
    | _, @SVal.array (.ref _) _ _ _ _ => exact tail (by simpa [dynFieldRoots] using h)
    | _, .fixed _ => exact tail (by simpa [dynFieldRoots] using h)
    | _, .map _ _ => exact tail (by simpa [dynFieldRoots] using h)

/-- A contract's dynamic-array roots come from its root variables (`vars_nodup`). -/
theorem contractDynRoots_member (hash : List Nat → Nat) (C : Contract) (st : Storage C) (r : Root)
    (h : r ∈ contractDynRoots hash C st) :
    ∃ (x : Name) (p : PrimTy) (n : Nat) (xs : SVec (.prim p) n) (sh : SList (.prim p))
      (hn : n < 2 ^ 256) (hx : Semantics.lookupBy x C.vars = some (.ref (.array (.prim p)))),
      SFields.get st hx = SVal.array xs sh hn ∧
      ∃ es e s, Layout.packedLayout C = some es ∧ es.find? (·.label == x) = some e ∧
        scalarOf C.widths (x ++ "[]") p = some s ∧
        r ∈ dynRoots hash s e.slot n hn (xs.toList ++ sh.toList) := by
  unfold contractDynRoots at h
  split at h
  · rename_i es hes
    obtain ⟨x, p, n, xs, sh, hn, hx, hg, e, s, he, hs, hr⟩ :=
      dynFieldRoots_member hash C.widths es st C.vars_nodup r h
    exact ⟨x, p, n, xs, sh, hn, hx, hg, es, e, s, hes, he, hs, hr⟩
  · simp at h

/-! ### Contract roots come from members -/

/-- `r` is one of `rootsOfVal`'s roots of a member `x` of `st`, at `x`'s value
(`SFields.get`, the first member named `x`). -/
def FieldMember (widths : List (Name × Nat)) (es : List Layout.Entry)
    {fs : List (Name × Ty)} (st : SFields fs) (r : Root) : Prop :=
  ∃ (x : Name) (T : Ty) (hx : Semantics.lookupBy x fs = some T),
    r ∈ rootsOfVal widths es x T (st.get hx)

/-- Every root `rootsOfFields` gives over members with distinct names is a `FieldMember`. -/
theorem rootsOfFields_member (widths : List (Name × Nat)) (es : List Layout.Entry) :
    {fs : List (Name × Ty)} → (st : SFields fs) → Semantics.nodupKeysB fs = true →
    ∀ r ∈ rootsOfFields widths es st, FieldMember widths es st r
  | _, .nil, _, r, h => by simp [rootsOfFields] at h
  | _, @SFields.cons x T fs v rest, hnd, r, h => by
    simp only [Semantics.nodupKeysB, Bool.and_eq_true] at hnd
    simp only [rootsOfFields, List.mem_append] at h
    rcases h with h | h
    · have hx : Semantics.lookupBy x ((x, T) :: fs) = some T := by simp [Semantics.lookupBy]
      exact ⟨x, T, hx, by rw [SFields.get_cons, dif_pos rfl]; exact h⟩
    · obtain ⟨y, U, hy, hr⟩ := rootsOfFields_member widths es rest hnd.2 r h
      have hne : ¬y = x := by
        rintro rfl; rw [hy] at hnd; simp at hnd
      have hy' : Semantics.lookupBy y ((x, T) :: fs) = some U := by
        simp only [Semantics.lookupBy, if_neg hne]; exact hy
      exact ⟨y, U, hy', by rw [SFields.get_cons, dif_neg hne]; exact hr⟩

/-- A contract's fragment roots come from its root variables (`vars_nodup`). -/
theorem contractRoots_member (C : Contract) (st : Storage C) (r : Root)
    (h : r ∈ contractRoots C st) :
    ∃ es, Layout.packedLayout C = some es ∧ FieldMember C.widths es st r := by
  unfold contractRoots at h
  split at h
  · rename_i es hes
    exact ⟨es, hes, rootsOfFields_member C.widths es st C.vars_nodup r h⟩
  · simp at h

/-- A value member's root holds the member's value, at the member's slot. -/
theorem rootsOfVal_prim (widths : List (Name × Nat)) (es : List Layout.Entry) (x : Name)
    {p : PrimTy} (v : SVal (.prim p)) (r : Root) (h : r ∈ rootsOfVal widths es x (.prim p) v) :
    ∃ e s, es.find? (·.label == x) = some e ∧ scalarOf widths x p = some s ∧
      r = .value s v e.slot (entryStart e) := by
  cases v with
  | prim a =>
    simp only [rootsOfVal, rootOf, Option.mem_toList, Option.bind_eq_bind] at h
    cases he : es.find? (·.label == x) with
    | none => simp [he] at h
    | some e =>
      cases hs : scalarOf widths x p with
      | none => simp [he, hs] at h
      | some s =>
        simp only [he, hs, Option.bind_some] at h
        split at h
        · exact ⟨e, s, rfl, rfl, (Option.some.inj h).symm⟩
        · simp at h

/-- A fixed value array member's roots are its elements' roots, each what `SVal.find`
reads at `.atF j` (`fixed_roots_read`). -/
theorem rootsOfVal_fixed_read (widths : List (Name × Nat)) (es : List Layout.Entry) (x : Name)
    {p : PrimTy} {n : Nat} (xs : SVec (.prim p) n) (hn : n < 2 ^ 256) (r : Root)
    (h : r ∈ rootsOfVal widths es x (.ref (.fixed (.prim p) n)) (SVal.fixed xs)) :
    ∃ e s, es.find? (·.label == x) = some e ∧ scalarOf widths (x ++ "[]") p = some s ∧
      ∃ (j : Nat) (hj : PrimTy.uint.inRange (j : Int) = true) (y : SVal (.prim p)),
        (SVal.fixed xs).find (.atF ⟨(j : Int), hj⟩ .nil) = some y ∧
        r = .value s y (e.slot + j / (32 / s.bytes)) (32 - j % (32 / s.bytes) * s.bytes - s.bytes) := by
  simp only [rootsOfVal] at h
  split at h
  · rename_i e s he hs
    exact ⟨e, s, he, hs, fixed_roots_read s e.slot xs hn r h⟩
  · simp at h

/-- A struct member's roots are its own members' roots, shifted to the struct's slot: each,
unshifted, is one of `rootsOfVal`'s roots (under the struct's widths and member layout) at the value
`SVal.find` reads at `.field f` (`structDef_nodup`). -/
theorem rootsOfVal_struct_member (widths : List (Name × Nat)) (es : List Layout.Entry) (x : Name)
    {s : Name} (fs : SFields (Semantics.structDef s)) (r : Root)
    (h : r ∈ rootsOfVal widths es x _ (SVal.struct fs)) :
    ∃ e ms r', es.find? (·.label == x) = some e ∧ Layout.memberLayout s = some ms ∧
      r = r'.shift e.slot ∧
      ∃ (f : Name) (T : Ty) (hf : Semantics.lookupBy f (Semantics.structDef s) = some T) (v : SVal T),
        (SVal.struct fs).find (.field hf .nil) = some v ∧
        r' ∈ rootsOfVal (Semantics.structWidths s) ms f T v := by
  simp only [rootsOfVal] at h
  split at h
  · rename_i e ms he hms
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp h
    obtain ⟨f, T, hf, hm⟩ := rootsOfFields_member _ ms fs (structDef_nodup s) r' hr'
    exact ⟨e, ms, r', he, hms, rfl, f, T, hf, fs.get hf,
      by rw [SVal.find_field, SVal.find_nil], hm⟩
  · simp at h

/-- A value-mapping member's root is the mapping itself at the member's slot; its reads
(`Root.find`) are `SVal.find` at `.key k .nil`, as integers (`primInt`). A `bytesN` key has no root. -/
theorem rootsOfVal_mapping (widths : List (Name × Nat)) (es : List Layout.Entry) (x : Name)
    {K p : PrimTy} (v : SVal (.ref (.mapping K (.prim p)))) (r : Root)
    (h : r ∈ rootsOfVal widths es x _ v) :
    ∃ e s, es.find? (·.label == x) = some e ∧ (scalarOf widths (x ++ "{}") K).isSome ∧
      scalarOf widths (x ++ "[]") p = some s ∧ r = .mapping s v e.slot := by
  cases v with
  | map m d =>
    simp only [rootsOfVal, rootOf, Option.mem_toList, Option.bind_eq_bind] at h
    cases he : es.find? (·.label == x) with
    | none => simp [he] at h
    | some e =>
      cases hk : scalarOf widths (x ++ "{}") K with
      | none => simp [he, hk] at h
      | some _ =>
        cases hs : scalarOf widths (x ++ "[]") p with
        | none => simp [he, hk, hs] at h
        | some s =>
          simp only [he, hk, hs, Option.bind_some] at h
          exact ⟨e, s, rfl, rfl, rfl, (Option.some.inj h).symm⟩

/-! ### Every fragment root is a storage read -/

/-- The value a root holds: a value root's scalar value, a mapping root's mapping. -/
def Root.Holds : Root → {U : Ty} → SVal U → Prop
  | .value _ y .., _, w => HEq w y
  | .mapping _ m _, _, w => HEq w m

/-- Shifting a root keeps the value it carries. -/
theorem Root.shift_holds (b : Nat) (r : Root) {U : Ty} (w : SVal U) :
    (r.shift b).Holds w ↔ r.Holds w := by
  cases r <;> exact Iff.rfl

/-- Every fixed array reached from `T` has at most `2^256` elements, so its indices are
`uint`s: a premise on the type, the same as `FixedFitsAt` in `Typing/Fits.lean`. -/
def FixedBounded (T : Ty) : Prop := ∀ E n, Path T (.ref (.fixed E n)) → n ≤ 2 ^ 256

/-- `r` carries the value `SVal.find` reads in `v` at some path. This relates values only:
nothing here ties the root's slot, offset or scalar to the path. -/
def ReadIn {T : Ty} (v : SVal T) (r : Root) : Prop :=
  ∃ (U : Ty) (P : Path T U) (w : SVal U), v.find P = some w ∧ r.Holds w

theorem elemRoots_read {p : PrimTy} {n : Nat} (s : Scalar) (slot : Nat) (xs : SVec (.prim p) n)
    (hn : n ≤ 2 ^ 256) (r : Root) (h : r ∈ elemRoots s slot 0 xs.toList) : ReadIn (SVal.fixed xs) r := by
  obtain ⟨j, y, hy, rfl⟩ := elemRoots_mem s slot 0 _ r h
  have hjn : j < n := by
    have := (List.getElem?_eq_some_iff.mp hy).1
    simpa [SVec.length_toList] using this
  have hj : PrimTy.uint.inRange (j : Int) = true := by
    simp only [PrimTy.inRange, decide_eq_true_eq]; omega
  exact ⟨_, .atF ⟨(j : Int), hj⟩ .nil, y, fixed_find_elem xs j y (by simpa using hy) hj, HEq.rfl⟩

mutual
/-- Every root of a member value is a read of that value at some path. -/
theorem rootsOfVal_read (widths : List (Name × Nat)) (es : List Layout.Entry) (x : Name) :
    (T : Ty) → (v : SVal T) → FixedBounded T → ∀ r ∈ rootsOfVal widths es x T v, ReadIn v r
  | _, @SVal.struct s fs, hF, r, h => by
    simp only [rootsOfVal] at h
    split at h
    · rename_i e ms _ _
      obtain ⟨r', h', rfl⟩ := List.mem_map.mp h
      obtain ⟨f, T, hf, U, P, w, hw, hh⟩ :=
        rootsOfFields_read _ ms fs (structDef_nodup s)
          (fun f T hf E n q => hF E n (.field hf q)) r' h'
      refine ⟨U, .field hf P, w, ?_, (Root.shift_holds _ _ _).2 hh⟩
      rw [SVal.find_field]; exact hw
    · simp at h
  | _, .prim a, _, r, h => by
    obtain ⟨e, s, _, _, rfl⟩ := rootsOfVal_prim widths es x _ r h
    exact ⟨_, .nil, _, SVal.find_nil _, HEq.rfl⟩
  | _, .array _ _ _, _, r, h => by simp [rootsOfVal, rootOf] at h
  | _, @SVal.fixed (.prim p) n xs, hF, r, h => by
    simp only [rootsOfVal] at h
    split at h
    · rename_i e s _ _
      exact elemRoots_read s e.slot xs (hF _ _ .nil) r h
    · simp at h
  | _, @SVal.fixed (.ref _) _ _, _, r, h => by simp [rootsOfVal, rootOf] at h
  | _, @SVal.map K (.prim p) m d, _, r, h => by
    obtain ⟨e, s, _, _, _, rfl⟩ := rootsOfVal_mapping widths es x _ r h
    exact ⟨_, .nil, _, SVal.find_nil _, HEq.rfl⟩
  | _, @SVal.map K (.ref _) m d, _, r, h => by simp [rootsOfVal, rootOf] at h

/-- Every root among members with distinct names is a read of some member at some path. -/
theorem rootsOfFields_read (widths : List (Name × Nat)) (es : List Layout.Entry) :
    {fs : List (Name × Ty)} → (st : SFields fs) → Semantics.nodupKeysB fs = true →
    (∀ f T, Semantics.lookupBy f fs = some T → FixedBounded T) →
    ∀ r ∈ rootsOfFields widths es st,
      ∃ (f : Name) (T : Ty) (hf : Semantics.lookupBy f fs = some T), ReadIn (st.get hf) r
  | _, .nil, _, _, r, h => by simp [rootsOfFields] at h
  | _, @SFields.cons x T fs v rest, hnd, hF, r, h => by
    simp only [Semantics.nodupKeysB, Bool.and_eq_true] at hnd
    have hx : Semantics.lookupBy x ((x, T) :: fs) = some T := by simp [Semantics.lookupBy]
    simp only [rootsOfFields, List.mem_append] at h
    rcases h with h | h
    · refine ⟨x, T, hx, ?_⟩
      rw [SFields.get_cons, dif_pos rfl]
      exact rootsOfVal_read widths es x T v (hF x T hx) r h
    · have hF' : ∀ f U, Semantics.lookupBy f fs = some U → FixedBounded U := fun f U hf => by
        have hne : ¬f = x := by rintro rfl; rw [hf] at hnd; simp at hnd
        exact hF f U (by simp only [Semantics.lookupBy, if_neg hne]; exact hf)
      obtain ⟨y, U, hy, hr⟩ := rootsOfFields_read widths es rest hnd.2 hF' r h
      have hne : ¬y = x := by rintro rfl; rw [hy] at hnd; simp at hnd
      have hy' : Semantics.lookupBy y ((x, T) :: fs) = some U := by
        simp only [Semantics.lookupBy, if_neg hne]; exact hy
      exact ⟨y, U, hy', by rw [SFields.get_cons, dif_neg hne]; exact hr⟩
end

/-- Every root of a contract's fragment carries the value `SVal.find` reads in some root
variable at some path (values only, not places), when the contract's fixed arrays have at most `2^256` elements. -/
theorem contractRoots_read (C : Contract) (st : Storage C)
    (hF : ∀ f T, Semantics.lookupBy f C.vars = some T → FixedBounded T) (r : Root)
    (h : r ∈ contractRoots C st) :
    ∃ (f : Name) (T : Ty) (hf : Semantics.lookupBy f C.vars = some T), ReadIn (SFields.get st hf) r := by
  unfold contractRoots at h
  split at h
  · exact rootsOfFields_read C.widths _ st C.vars_nodup hF r h
  · simp at h

/-! ### Dynamic arrays inside structs

`contractDynRoots` takes top-level dynamic value arrays only. `deepDynRoots` takes those and
the ones inside (nested) structs, so it replaces `contractDynRoots`
(`contractRoots ++ deepDynRoots`, never all three): a struct passes its absolute slot down (`base`), since an
array's elements sit at `hash (base + slot)`, which no later shift can move. Dynamic arrays
inside arrays, and arrays of reference types, stay out. -/

mutual
/-- The dynamic-array roots of the member `x` holding `v`, its layout entries `es` relative
to the absolute slot `base`. -/
def deepDynRootsOfVal (hash : List Nat → Nat) (widths : List (Name × Nat))
    (es : List Layout.Entry) (base : Nat) (x : Name) : (T : Ty) → SVal T → List Root
  | _, @SVal.struct s fs =>
    match es.find? (·.label == x), Layout.memberLayout s with
    | some e, some ms => deepDynRootsOfFields hash (Semantics.structWidths s) ms (base + e.slot) fs
    | _, _ => []
  | _, @SVal.array (.prim p) n xs sh hn =>
    match es.find? (·.label == x), scalarOf widths (x ++ "[]") p with
    | some e, some s => dynRoots hash s (base + e.slot) n hn (xs.toList ++ sh.toList)
    | _, _ => []
  | _, _ => []

/-- The dynamic-array roots among the members `fs`, in order. -/
def deepDynRootsOfFields (hash : List Nat → Nat) (widths : List (Name × Nat))
    (es : List Layout.Entry) (base : Nat) : {fs : List (Name × Ty)} → SFields fs → List Root
  | _, .nil => []
  | _, @SFields.cons x T _ v rest =>
    deepDynRootsOfVal hash widths es base x T v ++ deepDynRootsOfFields hash widths es base rest
end

/-- The roots of a contract's dynamic value arrays, top-level or inside structs. -/
def deepDynRoots (hash : List Nat → Nat) (C : Contract) (st : Storage C) : List Root :=
  match Layout.packedLayout C with
  | some es => deepDynRootsOfFields hash C.widths es 0 st
  | none => []

theorem dynRoots_fits (hash : List Nat → Nat) {p : PrimTy} (s : Scalar) (hs : s.bytes ≤ 32)
    (slot n : Nat) (hn : n < 2 ^ 256) (ys : List (SVal (.prim p))) :
    ∀ r ∈ dynRoots hash s slot n hn ys, r.Fits := by
  intro r h
  simp only [dynRoots, List.mem_cons] at h
  rcases h with rfl | h
  · simp [Root.Fits, Scalar.bytes]
  · exact elemRoots_fits s hs _ 0 _ r h

theorem dynRoots_dflt (hash : List Nat → Nat) {p : PrimTy} (s : Scalar) (slot n : Nat)
    (hn : n < 2 ^ 256) (ys : List (SVal (.prim p))) :
    ∀ r ∈ dynRoots hash s slot n hn ys, r.DfltDefault := by
  intro r h
  simp only [dynRoots, List.mem_cons] at h
  rcases h with rfl | h
  · trivial
  · exact elemRoots_dfltDefault _ _ 0 _ r h

mutual
theorem deepDynRootsOfVal_fits (hash : List Nat → Nat) (widths : List (Name × Nat))
    (es : List Layout.Entry) (base : Nat) (x : Name) :
    (T : Ty) → (v : SVal T) → ∀ r ∈ deepDynRootsOfVal hash widths es base x T v, r.Fits
  | _, @SVal.struct s fs, r, h => by
    simp only [deepDynRootsOfVal] at h
    split at h
    · exact deepDynRootsOfFields_fits hash _ _ _ fs r h
    · simp at h
  | _, @SVal.array (.prim p) n xs sh hn, r, h => by
    simp only [deepDynRootsOfVal] at h
    split at h
    · rename_i e s _ hs
      exact dynRoots_fits hash s (scalarOf_le _ _ _ _ hs) _ n hn _ r h
    · simp at h
  | _, .prim _, r, h => by simp [deepDynRootsOfVal] at h
  | _, @SVal.array (.ref _) _ _ _ _, r, h => by simp [deepDynRootsOfVal] at h
  | _, .fixed _, r, h => by simp [deepDynRootsOfVal] at h
  | _, .map _ _, r, h => by simp [deepDynRootsOfVal] at h

theorem deepDynRootsOfFields_fits (hash : List Nat → Nat) (widths : List (Name × Nat))
    (es : List Layout.Entry) (base : Nat) :
    {fs : List (Name × Ty)} → (x : SFields fs) → ∀ r ∈ deepDynRootsOfFields hash widths es base x, r.Fits
  | _, .nil, r, h => by simp [deepDynRootsOfFields] at h
  | _, @SFields.cons y T _ v rest, r, h => by
    simp only [deepDynRootsOfFields, List.mem_append] at h
    rcases h with h | h
    · exact deepDynRootsOfVal_fits hash widths es base y T v r h
    · exact deepDynRootsOfFields_fits hash widths es base rest r h
end

mutual
theorem deepDynRootsOfVal_dflt (hash : List Nat → Nat) (widths : List (Name × Nat))
    (es : List Layout.Entry) (base : Nat) (x : Name) :
    (T : Ty) → (v : SVal T) → ∀ r ∈ deepDynRootsOfVal hash widths es base x T v, r.DfltDefault
  | _, @SVal.struct s fs, r, h => by
    simp only [deepDynRootsOfVal] at h
    split at h
    · exact deepDynRootsOfFields_dflt hash _ _ _ fs r h
    · simp at h
  | _, @SVal.array (.prim p) n xs sh hn, r, h => by
    simp only [deepDynRootsOfVal] at h
    split at h
    · exact dynRoots_dflt hash _ _ n hn _ r h
    · simp at h
  | _, .prim _, r, h => by simp [deepDynRootsOfVal] at h
  | _, @SVal.array (.ref _) _ _ _ _, r, h => by simp [deepDynRootsOfVal] at h
  | _, .fixed _, r, h => by simp [deepDynRootsOfVal] at h
  | _, .map _ _, r, h => by simp [deepDynRootsOfVal] at h

theorem deepDynRootsOfFields_dflt (hash : List Nat → Nat) (widths : List (Name × Nat))
    (es : List Layout.Entry) (base : Nat) :
    {fs : List (Name × Ty)} → (x : SFields fs) →
      ∀ r ∈ deepDynRootsOfFields hash widths es base x, r.DfltDefault
  | _, .nil, r, h => by simp [deepDynRootsOfFields] at h
  | _, @SFields.cons y T _ v rest, r, h => by
    simp only [deepDynRootsOfFields, List.mem_append] at h
    rcases h with h | h
    · exact deepDynRootsOfVal_dflt hash widths es base y T v r h
    · exact deepDynRootsOfFields_dflt hash widths es base rest r h
end

theorem deepDynRoots_fits (hash : List Nat → Nat) (C : Contract) (st : Storage C) :
    ∀ r ∈ deepDynRoots hash C st, r.Fits := by
  unfold deepDynRoots
  split
  · exact deepDynRootsOfFields_fits hash _ _ _ st
  · simp

theorem deepDynRoots_dflt (hash : List Nat → Nat) (C : Contract) (st : Storage C) :
    ∀ r ∈ deepDynRoots hash C st, r.DfltDefault := by
  unfold deepDynRoots
  split
  · exact deepDynRootsOfFields_dflt hash _ _ _ st
  · simp

/-- `r` is a `dynRoots` root of a dynamic value array `SVal.find` reads in `v` at some path:
its length word, or (with `dynRoots_read`) one of its elements. `s` and `slot` are
existential: this ties the root to the array's value, not to the layout's slot or scalar. -/
def DynIn (hash : List Nat → Nat) {T : Ty} (v : SVal T) (r : Root) : Prop :=
  ∃ (p : PrimTy) (n : Nat) (xs : SVec (.prim p) n) (sh : SList (.prim p)) (hn : n < 2 ^ 256)
    (P : Path T (.ref (.array (.prim p)))) (s : Scalar) (slot : Nat),
    v.find P = some (SVal.array xs sh hn) ∧ r ∈ dynRoots hash s slot n hn (xs.toList ++ sh.toList)

mutual
/-- Every dynamic-array root of a member value is a `DynIn` of that value. -/
theorem deepDynRootsOfVal_read (hash : List Nat → Nat) (widths : List (Name × Nat))
    (es : List Layout.Entry) (base : Nat) (x : Name) :
    (T : Ty) → (v : SVal T) → ∀ r ∈ deepDynRootsOfVal hash widths es base x T v, DynIn hash v r
  | _, @SVal.struct s fs, r, h => by
    simp only [deepDynRootsOfVal] at h
    split at h
    · obtain ⟨f, T, hf, p, n, xs, sh, hn, P, sc, slot, hP, hr⟩ :=
        deepDynRootsOfFields_read hash _ _ _ fs (structDef_nodup s) r h
      exact ⟨p, n, xs, sh, hn, .field hf P, sc, slot, by rw [SVal.find_field]; exact hP, hr⟩
    · simp at h
  | _, @SVal.array (.prim p) n xs sh hn, r, h => by
    simp only [deepDynRootsOfVal] at h
    split at h
    · rename_i e s _ _
      exact ⟨p, n, xs, sh, hn, .nil, s, base + e.slot, SVal.find_nil _, h⟩
    · simp at h
  | _, .prim _, r, h => by simp [deepDynRootsOfVal] at h
  | _, @SVal.array (.ref _) _ _ _ _, r, h => by simp [deepDynRootsOfVal] at h
  | _, .fixed _, r, h => by simp [deepDynRootsOfVal] at h
  | _, .map _ _, r, h => by simp [deepDynRootsOfVal] at h

/-- Every dynamic-array root among members with distinct names is a `DynIn` of a member. -/
theorem deepDynRootsOfFields_read (hash : List Nat → Nat) (widths : List (Name × Nat))
    (es : List Layout.Entry) (base : Nat) :
    {fs : List (Name × Ty)} → (st : SFields fs) → Semantics.nodupKeysB fs = true →
    ∀ r ∈ deepDynRootsOfFields hash widths es base st,
      ∃ (f : Name) (T : Ty) (hf : Semantics.lookupBy f fs = some T), DynIn hash (st.get hf) r
  | _, .nil, _, r, h => by simp [deepDynRootsOfFields] at h
  | _, @SFields.cons x T fs v rest, hnd, r, h => by
    simp only [Semantics.nodupKeysB, Bool.and_eq_true] at hnd
    simp only [deepDynRootsOfFields, List.mem_append] at h
    rcases h with h | h
    · have hx : Semantics.lookupBy x ((x, T) :: fs) = some T := by simp [Semantics.lookupBy]
      refine ⟨x, T, hx, ?_⟩
      rw [SFields.get_cons, dif_pos rfl]
      exact deepDynRootsOfVal_read hash widths es base x T v r h
    · obtain ⟨y, U, hy, hr⟩ := deepDynRootsOfFields_read hash widths es base rest hnd.2 r h
      have hne : ¬y = x := by rintro rfl; rw [hy] at hnd; simp at hnd
      have hy' : Semantics.lookupBy y ((x, T) :: fs) = some U := by
        simp only [Semantics.lookupBy, if_neg hne]; exact hy
      exact ⟨y, U, hy', by rw [SFields.get_cons, dif_neg hne]; exact hr⟩
end

/-- Every root of `deepDynRoots` is a `dynRoots` root of a dynamic value array that
`SVal.find` reads in some root variable at some path (`vars_nodup`); values only, the slot
and scalar are not tied to the layout (`DynIn`). -/
theorem deepDynRoots_read (hash : List Nat → Nat) (C : Contract) (st : Storage C) (r : Root)
    (h : r ∈ deepDynRoots hash C st) :
    ∃ (f : Name) (T : Ty) (hf : Semantics.lookupBy f C.vars = some T),
      DynIn hash (SFields.get st hf) r := by
  unfold deepDynRoots at h
  split at h
  · exact deepDynRootsOfFields_read hash C.widths _ 0 st C.vars_nodup r h
  · simp at h

end Solidity.Tools.DifferentialObservationV2.ReadCorrespondence
