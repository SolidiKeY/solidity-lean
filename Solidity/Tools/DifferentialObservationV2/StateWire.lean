import Solidity.Tools.DifferentialObservationV2

/-! The boundary wire of the state codec (relation packet
`df2-state-relation/1.0.0-draft4`, §4), with its round trip. -/

/-! ## Boundary wire (relation packet `df2-state-relation/1.0.0-draft4`, §4)

The tagged JSON mirror of the Codec constructors that the relation reads at a
transaction boundary: storage, `net`, `selfBalance` and `tx`. Heap, objects and
locals are excluded by §2 (`transactionEntry` discards them) and get no wire here.
Each constructor is `{"tag":"<ctor>","fields":[...]}`; atoms are `DecimalWire` and
`HexWire` strings (a `bool` is a JSON bool, a function name a JSON string) and arrays
keep their order. `decodeBoundary` reads fields by key, so it does not depend on an
object's tree shape, and recovers every encoded boundary at fuel covering its storage
nesting (`decodeBoundary_encode`).
No runner path produces or reads this wire yet. -/
namespace Solidity.Tools.DifferentialObservationV2.Codec.StateWire

open Lean (Json)

def tagged (t : String) (fs : List Json) : Json :=
  .mkObj [("tag", .str t), ("fields", .arr fs.toArray)]

/-- A tagged constructor, read by key (so independent of the object's tree shape). -/
def untag (j : Json) : Option (String × List Json) :=
  match j.getObjVal? "tag", j.getObjVal? "fields" with
  | .ok (.str t), .ok (.arr fs) => some (t, fs.toList)
  | _, _ => none

theorem untag_tagged (t : String) (fs : List Json) : untag (tagged t fs) = some (t, fs) := by
  have h1 : (tagged t fs).getObjVal? "tag" = .ok (.str t) := rfl
  have h2 : (tagged t fs).getObjVal? "fields" = .ok (.arr fs.toArray) := rfl
  simp only [untag, h1, h2, Array.toList_toArray]

def encodePrimitive : Primitive → Json
  | .bool v => tagged "bool" [.bool v]
  | .uint v => tagged "uint" [JsonWire.encodeInt v]
  | .int v => tagged "int" [JsonWire.encodeInt v]

def decodePrimitive (j : Json) : Option Primitive :=
  match untag j with
  | some ("bool", [.bool v]) => some (.bool v)
  | some ("uint", [v]) => (JsonWire.decodeInt v).map .uint
  | some ("int", [v]) => (JsonWire.decodeInt v).map .int
  | _ => none

theorem decodePrimitive_encode (p : Primitive) : decodePrimitive (encodePrimitive p) = some p := by
  cases p <;> simp [decodePrimitive, encodePrimitive, untag_tagged, JsonWire.decodeInt_encode]

open StorageCodec

mutual
def encodeValue : Value → Json
  | .prim p => tagged "prim" [encodePrimitive p]
  | .struct fs => tagged "struct" [.arr (encodeFields fs).toArray]
  | .array n live shadow =>
    tagged "array" [JsonWire.encodeNat n, .arr (encodeVector live).toArray,
      .arr (encodeValues shadow).toArray]
  | .fixed live => tagged "fixed" [.arr (encodeVector live).toArray]
  | .map es dflt => tagged "map" [.arr (encodeEntries es).toArray, encodeValue dflt]
def encodeFields : Fields → List Json
  | .nil => []
  | .cons v rest => encodeValue v :: encodeFields rest
def encodeValues : Values → List Json
  | .nil => []
  | .cons v rest => encodeValue v :: encodeValues rest
def encodeVector : Vector → List Json
  | .nil => []
  | .cons v rest => encodeValue v :: encodeVector rest
def encodeEntries : Entries → List Json
  | .nil => []
  | .cons k v rest => tagged "entry" [encodePrimitive k, encodeValue v] :: encodeEntries rest
end

def toFields : List Value → Fields | [] => .nil | v :: vs => .cons v (toFields vs)
def toValues : List Value → Values | [] => .nil | v :: vs => .cons v (toValues vs)
def toVector : List Value → Vector | [] => .nil | v :: vs => .cons v (toVector vs)
def toEntries : List (Primitive × Value) → Entries
  | [] => .nil | (k, v) :: es => .cons k v (toEntries es)

/-- A map entry, its value read by `dec`. -/
def decodeEntryWith (dec : Json → Option Value) (e : Json) : Option (Primitive × Value) :=
  match untag e with
  | some ("entry", [k, v]) => do pure (← decodePrimitive k, ← dec v)
  | _ => none

/-- The decoder: `fuel` bounds the nesting it follows (`depthValue`). -/
def decodeValue : Nat → Json → Option Value
  | 0, _ => none
  | n + 1, j =>
    match untag j with
    | some ("prim", [p]) => (decodePrimitive p).map .prim
    | some ("struct", [.arr fs]) => (fs.toList.mapM (decodeValue n)).map (.struct ∘ toFields)
    | some ("array", [l, .arr live, .arr shadow]) => do
      let l ← JsonWire.decodeNat l
      let live ← live.toList.mapM (decodeValue n)
      let shadow ← shadow.toList.mapM (decodeValue n)
      pure (.array l (toVector live) (toValues shadow))
    | some ("fixed", [.arr live]) => (live.toList.mapM (decodeValue n)).map (.fixed ∘ toVector)
    | some ("map", [.arr es, dflt]) => do
      let es ← es.toList.mapM (decodeEntryWith (decodeValue n))
      let dflt ← decodeValue n dflt
      pure (.map (toEntries es) dflt)
    | _ => none

mutual
def depthValue : Value → Nat
  | .prim _ => 1
  | .struct fs => depthFields fs + 1
  | .array _ live shadow => max (depthVector live) (depthValues shadow) + 1
  | .fixed live => depthVector live + 1
  | .map es dflt => max (depthEntries es) (depthValue dflt) + 1
def depthFields : Fields → Nat
  | .nil => 0
  | .cons v rest => max (depthValue v) (depthFields rest)
def depthValues : Values → Nat
  | .nil => 0
  | .cons v rest => max (depthValue v) (depthValues rest)
def depthVector : Vector → Nat
  | .nil => 0
  | .cons v rest => max (depthValue v) (depthVector rest)
def depthEntries : Entries → Nat
  | .nil => 0
  | .cons _ v rest => max (depthValue v) (depthEntries rest)
end

def ofFields : Fields → List Value | .nil => [] | .cons v r => v :: ofFields r
def ofValues : Values → List Value | .nil => [] | .cons v r => v :: ofValues r
def ofVector : Vector → List Value | .nil => [] | .cons v r => v :: ofVector r
def ofEntries : Entries → List (Primitive × Value) | .nil => [] | .cons k v r => (k, v) :: ofEntries r

theorem toFields_of : ∀ fs, toFields (ofFields fs) = fs
  | .nil => rfl | .cons v r => by rw [ofFields, toFields, toFields_of r]
theorem toValues_of : ∀ fs, toValues (ofValues fs) = fs
  | .nil => rfl | .cons v r => by rw [ofValues, toValues, toValues_of r]
theorem toVector_of : ∀ fs, toVector (ofVector fs) = fs
  | .nil => rfl | .cons v r => by rw [ofVector, toVector, toVector_of r]
theorem toEntries_of : ∀ es, toEntries (ofEntries es) = es
  | .nil => rfl | .cons k v r => by rw [ofEntries, toEntries, toEntries_of r]

-- Round trip at any fuel that covers the value's nesting.
mutual
theorem decodeValue_encode : ∀ (v : Value) (n : Nat), depthValue v ≤ n →
    decodeValue n (encodeValue v) = some v
  | .prim p, n + 1, _ => by
    simp [encodeValue, decodeValue, untag_tagged, decodePrimitive_encode]
  | .struct fs, n + 1, h => by
    have := decodeFields_encode fs n (by simp only [depthValue] at h; omega)
    simp [encodeValue, decodeValue, untag_tagged, this, toFields_of]
  | .array l live shadow, n + 1, h => by
    simp only [depthValue] at h
    have h1 := decodeVector_encode live n (by omega)
    have h2 := decodeValues_encode shadow n (by omega)
    simp [encodeValue, decodeValue, untag_tagged, JsonWire.decodeNat_encode, h1, h2,
      toVector_of, toValues_of]
  | .fixed live, n + 1, h => by
    have := decodeVector_encode live n (by simp only [depthValue] at h; omega)
    simp [encodeValue, decodeValue, untag_tagged, this, toVector_of]
  | .map es dflt, n + 1, h => by
    simp only [depthValue] at h
    have h1 := decodeEntries_encode es n (by omega)
    have h2 := decodeValue_encode dflt n (by omega)
    simp [encodeValue, decodeValue, untag_tagged, h1, h2, toEntries_of]
  | .prim _, 0, h | .struct _, 0, h | .array .., 0, h | .fixed _, 0, h | .map .., 0, h => by
    simp [depthValue] at h
theorem decodeFields_encode : ∀ (fs : Fields) (n : Nat), depthFields fs ≤ n →
    (encodeFields fs).mapM (decodeValue n) = some (ofFields fs)
  | .nil, _, _ => rfl
  | .cons v r, n, h => by
    simp only [depthFields] at h
    simp [encodeFields, ofFields, decodeValue_encode v n (by omega), decodeFields_encode r n (by omega)]
theorem decodeValues_encode : ∀ (fs : Values) (n : Nat), depthValues fs ≤ n →
    (encodeValues fs).mapM (decodeValue n) = some (ofValues fs)
  | .nil, _, _ => rfl
  | .cons v r, n, h => by
    simp only [depthValues] at h
    simp [encodeValues, ofValues, decodeValue_encode v n (by omega), decodeValues_encode r n (by omega)]
theorem decodeVector_encode : ∀ (fs : Vector) (n : Nat), depthVector fs ≤ n →
    (encodeVector fs).mapM (decodeValue n) = some (ofVector fs)
  | .nil, _, _ => rfl
  | .cons v r, n, h => by
    simp only [depthVector] at h
    simp [encodeVector, ofVector, decodeValue_encode v n (by omega), decodeVector_encode r n (by omega)]
theorem decodeEntries_encode : ∀ (es : Entries) (n : Nat), depthEntries es ≤ n →
    (encodeEntries es).mapM (decodeEntryWith (decodeValue n)) = some (ofEntries es)
  | .nil, _, _ => rfl
  | .cons k v r, n, h => by
    simp only [depthEntries] at h
    simp [encodeEntries, ofEntries, decodeEntryWith, untag_tagged, decodePrimitive_encode,
      decodeValue_encode v n (by omega), decodeEntries_encode r n (by omega)]
end

def encodeKey (k : Key) : Json :=
  tagged "key" [JsonWire.encodeInt k.addr, .str k.fn, .arr (k.args.map encodePrimitive).toArray]

def decodeKey (j : Json) : Option Key :=
  match untag j with
  | some ("key", [a, .str f, .arr xs]) => do
    pure ⟨← JsonWire.decodeInt a, f, ← xs.toList.mapM decodePrimitive⟩
  | _ => none

theorem mapM_encode {f : α → Json} {g : Json → Option α} (h : ∀ a, g (f a) = some a) :
    ∀ xs : List α, (xs.map f).mapM g = some xs
  | [] => rfl
  | x :: xs => by simp [h x, mapM_encode h xs]

theorem decodeKey_encode (k : Key) : decodeKey (encodeKey k) = some k := by
  simp [decodeKey, encodeKey, untag_tagged, JsonWire.decodeInt_encode,
    mapM_encode decodePrimitive_encode]

def encodeResult : Result → Json
  | .ok ws => tagged "ok" [.arr (ws.map JsonWire.encodeInt).toArray]
  | .error bs => tagged "error" [JsonWire.encodeBytes bs]
  | .panic w => tagged "panic" [JsonWire.encodeInt w]
  | .other bs => tagged "other" [JsonWire.encodeBytes bs]

def decodeResult (j : Json) : Option Result :=
  match untag j with
  | some ("ok", [.arr ws]) => (ws.toList.mapM JsonWire.decodeInt).map .ok
  | some ("error", [bs]) => (JsonWire.decodeBytes bs).map .error
  | some ("panic", [w]) => (JsonWire.decodeInt w).map .panic
  | some ("other", [bs]) => (JsonWire.decodeBytes bs).map .other
  | _ => none

theorem decodeResult_encode (r : Result) : decodeResult (encodeResult r) = some r := by
  cases r <;> simp [decodeResult, encodeResult, untag_tagged, JsonWire.decodeInt_encode,
    JsonWire.decodeBytes_encode, mapM_encode JsonWire.decodeInt_encode]

def encodeExternal (e : Key × Result) : Json := tagged "external" [encodeKey e.1, encodeResult e.2]

def decodeExternal (j : Json) : Option (Key × Result) :=
  match untag j with
  | some ("external", [k, r]) => do pure (← decodeKey k, ← decodeResult r)
  | _ => none

theorem decodeExternal_encode (e : Key × Result) : decodeExternal (encodeExternal e) = some e := by
  simp [decodeExternal, encodeExternal, untag_tagged, decodeKey_encode, decodeResult_encode]

def encodeTransaction (t : Transaction) : Json :=
  tagged "tx" [JsonWire.encodeInt t.msgSender, JsonWire.encodeInt t.selfAddress,
    JsonWire.encodeInt t.msgValue, JsonWire.encodeInt t.timestamp,
    .arr (t.ext.map encodeExternal).toArray]

def decodeTransaction (j : Json) : Option Transaction :=
  match untag j with
  | some ("tx", [s, a, v, t, .arr e]) => do
    pure ⟨← JsonWire.decodeInt s, ← JsonWire.decodeInt a, ← JsonWire.decodeInt v,
      ← JsonWire.decodeInt t, ← e.toList.mapM decodeExternal⟩
  | _ => none

theorem decodeTransaction_encode (t : Transaction) :
    decodeTransaction (encodeTransaction t) = some t := by
  simp [decodeTransaction, encodeTransaction, untag_tagged, JsonWire.decodeInt_encode,
    mapM_encode decodeExternal_encode]

def encodeNet (e : Int × Int) : Json := tagged "net" [JsonWire.encodeInt e.1, JsonWire.encodeInt e.2]

def decodeNet (j : Json) : Option (Int × Int) :=
  match untag j with
  | some ("net", [a, x]) => do pure (← JsonWire.decodeInt a, ← JsonWire.decodeInt x)
  | _ => none

theorem decodeNet_encode (e : Int × Int) : decodeNet (encodeNet e) = some e := by
  simp [decodeNet, encodeNet, untag_tagged, JsonWire.decodeInt_encode]

/-- The parts of a `StateData` the relation reads at a transaction boundary. `storage`
is the whole tree, transient roots included; R6 ignores those after commit. -/
structure Boundary where
  storage : StorageCodec.Fields
  net : List (Int × Int)
  selfBalance : Int
  tx : Transaction

def encodeBoundary (b : Boundary) : Json :=
  tagged "boundary" [.arr (encodeFields b.storage).toArray, .arr (b.net.map encodeNet).toArray,
    JsonWire.encodeInt b.selfBalance, encodeTransaction b.tx]

/-- The boundary a wire carries, following storage nesting up to `fuel`. -/
def decodeBoundary (fuel : Nat) (j : Json) : Option Boundary :=
  match untag j with
  | some ("boundary", [.arr s, .arr n, b, t]) => do
    pure ⟨toFields (← s.toList.mapM (decodeValue fuel)), ← n.toList.mapM decodeNet,
      ← JsonWire.decodeInt b, ← decodeTransaction t⟩
  | _ => none

/-- The round trip, at any fuel that covers the storage nesting. -/
theorem decodeBoundary_encode (b : Boundary) (fuel : Nat) (h : depthFields b.storage ≤ fuel) :
    decodeBoundary fuel (encodeBoundary b) = some b := by
  cases b
  simp [decodeBoundary, encodeBoundary, untag_tagged, decodeFields_encode _ _ h, toFields_of,
    mapM_encode decodeNet_encode, JsonWire.decodeInt_encode, decodeTransaction_encode]

/-- Equal wires carry equal boundaries. -/
theorem encodeBoundary_injective (a b : Boundary) (h : encodeBoundary a = encodeBoundary b) :
    a = b := by
  have ha := decodeBoundary_encode a _ (Nat.le_max_left (depthFields a.storage) (depthFields b.storage))
  have hb := decodeBoundary_encode b _ (Nat.le_max_right (depthFields a.storage) (depthFields b.storage))
  rw [h, hb] at ha
  exact (Option.some.inj ha).symm

/-- The boundary wire of a committed state: the observer that
`#upstream_batch_context … observing` takes (`Upstream.replayObserved`). -/
def boundarySnap (C : Contract) (s : State C []) : Json :=
  let d := encodeState s
  encodeBoundary ⟨d.storage, d.net, d.selfBalance, d.tx⟩

/-- An immutable's Lean value for R4 (H11670, H12179): its solc AST id, its solc type
name and its value (bool as 0/1). The importer step that records them is pending; the
checker fills each `immutableReferences` range from these values. -/
structure Immutable where
  id : Int
  type : String
  value : Int
  deriving DecidableEq, Repr

def encodeImmutable (m : Immutable) : Json :=
  tagged "immutable" [JsonWire.encodeInt m.id, .str m.type, JsonWire.encodeInt m.value]

def decodeImmutable (j : Json) : Option Immutable :=
  match untag j with
  | some ("immutable", [i, .str t, v]) => do pure ⟨← JsonWire.decodeInt i, t, ← JsonWire.decodeInt v⟩
  | _ => none

theorem decodeImmutable_encode (m : Immutable) : decodeImmutable (encodeImmutable m) = some m := by
  simp [decodeImmutable, encodeImmutable, untag_tagged, JsonWire.decodeInt_encode]

def encodeImmutables (ms : List Immutable) : Json := .arr (ms.map encodeImmutable).toArray

def decodeImmutables : Json → Option (List Immutable)
  | .arr xs => xs.toList.mapM decodeImmutable
  | _ => none

theorem decodeImmutables_encode (ms : List Immutable) :
    decodeImmutables (encodeImmutables ms) = some ms := by
  simp [decodeImmutables, encodeImmutables, mapM_encode decodeImmutable_encode]

end Solidity.Tools.DifferentialObservationV2.Codec.StateWire
