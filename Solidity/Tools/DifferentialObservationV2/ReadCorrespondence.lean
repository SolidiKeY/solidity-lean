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
and the zero default for solc's value-type encodings. Not established here: that the
paths, places and obligations are those of a given contract's `SVal.find`,
`packedLayout` and keccak addressing. The checker in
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

end Solidity.Tools.DifferentialObservationV2.ReadCorrespondence
