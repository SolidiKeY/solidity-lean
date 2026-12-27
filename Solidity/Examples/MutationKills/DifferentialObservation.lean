import Solidity.Tools.DifferentialObservationV2.ReadCorrespondence
import Solidity.Tools.DifferentialObservationV2.StateWire

/-!
# Mutation kills: the differential state observation

Each other theorem, and the `#guard`, states a property of a definition of
`Tools/DifferentialObservationV2/StateWire.lean` or `.../ReadCorrespondence.lean` that
fails under a one-change mutant of that definition, although both modules and
`Examples/DifferentialObservationV2.lean` still checked under it (mutation run of the
protocol in `docs/audits/direction-tools/mutation-run/`; this run is not recorded there).
`layoutReport_hides_struct` is a finding on the original instead: a difference it hides.
-/

namespace Solidity.Examples.MutationKills.DifferentialObservation

open Lean (Json)
open Solidity.Tools.DifferentialObservationV2

/-! ## The boundary observer -/

section Wire
open Codec Codec.StateWire

/-- The boundary observer sees exactly the storage, the ledger, the balance and the
transaction: two states have one wire iff they agree on those four. The memory heap, the
only other part of a state with no locals, is not seen. -/
theorem boundarySnap_eq_iff {C : Contract} (s t : State C []) :
    boundarySnap C s = boundarySnap C t ↔
      s.storage = t.storage ∧ s.net = t.net ∧ s.selfBalance = t.selfBalance ∧ s.tx = t.tx := by
  constructor
  · intro h
    have h := encodeBoundary_injective _ _ h
    simp only [encodeState, Boundary.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    refine ⟨?_, ?_, Subtype.ext h3, ?_⟩
    · exact Option.some.inj (by rw [← StorageCodec.decodeFields_encode, h1, StorageCodec.decodeFields_encode])
    · exact Option.some.inj (by rw [← decodeLedger_encodeLedger, h2, decodeLedger_encodeLedger])
    · exact Option.some.inj (by rw [← decodeTx_encodeTx, h4, decodeTx_encodeTx])
  · rintro ⟨h1, h2, h3, h4⟩
    simp only [boundarySnap, encodeState, h1, h2, h3, h4]

/-- An object with a tag and no fields is not a tagged constructor. -/
theorem untag_missing_fields : untag (.mkObj [("tag", .str "tx")]) = none := rfl

/-- Each tagged decoder looks at its tag: the fields of each of its constructors give nothing under
the tag `"?"`, the one foreign tag tried. -/
theorem decoders_check_tag :
    ([[.bool true], [.str "0"]].all fun fs => (decodePrimitive (tagged "?" fs)).isNone) ∧
    (decodeEntryWith (decodeValue 1)
      (tagged "?" [encodePrimitive (.uint 0), encodeValue (.prim (.uint 0))])).isNone ∧
    ([[encodePrimitive (.uint 0)], [.arr #[]], [.str "0", .arr #[], .arr #[]],
      [.arr #[], encodeValue (.prim (.uint 0))]].all fun fs => (decodeValue 2 (tagged "?" fs)).isNone) ∧
    (decodeKey (tagged "?" [.str "0", .str "f()", .arr #[]])).isNone ∧
    ([[.arr #[]], [.str "0x"], [.str "0"]].all fun fs => (decodeResult (tagged "?" fs)).isNone) ∧
    (decodeExternal (tagged "?" [encodeKey ⟨0, "f()", []⟩, encodeResult (.ok [])])).isNone ∧
    (decodeTransaction (tagged "?" [.str "0", .str "0", .str "0", .str "0", .arr #[]])).isNone ∧
    (decodeNet (tagged "?" [.str "0", .str "0"])).isNone ∧
    (decodeBoundary 1 (tagged "?" [.arr #[], .arr #[], .str "0",
      encodeTransaction ⟨0, 0, 0, 0, []⟩])).isNone ∧
    (decodeImmutable (tagged "?" [.str "0", .str "bool", .str "0"])).isNone :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A missing immutables list is not an empty one. -/
theorem decodeImmutables_null : decodeImmutables .null = none := rfl

/-- Siblings add no nesting: two leaves in a shadow, a live part or a mapping's entries are
as deep as one. -/
theorem depth_siblings (p q k l : Primitive) :
    depthValue (.array 0 .nil (.cons (.prim p) (.cons (.prim q) .nil))) = 2 ∧
    depthValue (.fixed (.cons (.prim p) (.cons (.prim q) .nil))) = 2 ∧
    depthValue (.map (.cons k (.prim p) (.cons l (.prim q) .nil)) (.prim p)) = 2 :=
  ⟨rfl, rfl, rfl⟩

end Wire

/-! ## The layout report -/

section Layout
open Layout

/-- An entry's wire carries its label, slot, byte offset and type. -/
theorem entry_toJson_fields (e : Entry) :
    e.toJson.getObjVal? "label" = .ok (.str e.label) ∧
    e.toJson.getObjVal? "slot" = .ok (.str (toString e.slot)) ∧
    e.toJson.getObjVal? "offset" = .ok (.num e.offset) ∧
    e.toJson.getObjVal? "type" = .ok e.type := ⟨rfl, rfl, rfl, rfl⟩

/-- A `bytes33` row is no solc type. -/
theorem valueBytes_bytes33 : valueBytes [("b#bytes", 33)] "b" .uint = none := by decide

/-- A placed whole-slot type keeps all its bytes, not one slot's. -/
theorem placeAll_slots_bytes (x : String) (n s : Nat) (t : Json) :
    (placeAll [(x, .slots n, t)] s 0).1.map (·.bytes) = [32 * n] := rfl

/-- The type of a fixed array carries its length `n`, whether the elements are packed
values (`uint8[n]`) or whole slots (`uint[][n]`). Equal slot totals, as of `uint8[3]` and
`uint8[4]`, do not hide it. -/
theorem shape_fixed_length (n : Nat) (h : n ≠ 0) :
    (shape 1 [("a[]", 8)] "a" (.ref (.fixed (.prim .uint) n))).map
      (fun r => (r.2.getObjVal? "length").toOption) = some (some (.str (toString n))) ∧
    (shape 2 [] "a" (.ref (.fixed (.ref (.array (.prim .uint))) n))).map
      (fun r => (r.2.getObjVal? "length").toOption) = some (some (.str (toString n))) := by
  constructor <;> (rw [shape, if_neg h]; rfl)

-- A struct's type lists its members with their places: `struct Sub { uint x; uint y; }`.
#guard (shape 1 [] "s" (.ref (.struct "Sub"))).map (·.2.compress) == some
  ("{\"bytes\":\"64\",\"encoding\":\"inplace\",\"members\":[" ++
   "{\"label\":\"x\",\"offset\":0,\"slot\":\"0\",\"type\":{\"bytes\":\"32\",\"encoding\":\"inplace\"}}," ++
   "{\"label\":\"y\",\"offset\":0,\"slot\":\"1\",\"type\":{\"bytes\":\"32\",\"encoding\":\"inplace\"}}]}")

/-- `n` array brackets around `uint`. -/
private def nested : Nat → Ty
  | 0 => .prim .uint
  | n + 1 => .ref (.array (nested n))

/-- The layout follows 32 levels of dynamic arrays, not 33. -/
theorem depth_bound : (shape depth [] "a" (nested 32)).isSome = true ∧
    (shape depth [] "a" (nested 33)).isNone = true := by decide +kernel

/-- `NoSuchStruct`, missing from the struct table, has no member layout. -/
theorem memberLayout_missing : (memberLayout "NoSuchStruct").isNone = true := by decide +kernel

/-- A missing layout is written `null`, and an empty one `[]`. -/
theorem layoutJson_none : layoutJson none = .null ∧ layoutJson (some []) = .arr #[] := ⟨rfl, rfl⟩

/-- The report carries the variables' layout, and the own structs' keyed by name. -/
theorem layoutReport_fields (C : Contract) :
    (layoutReport C).getObjVal? "storage" = .ok (layoutJson (packedLayout C)) ∧
    (layoutReport C).getObjVal? "structs" =
      .ok (.mkObj (C.structs.map fun (n, enc) => (n, layoutJson (memberLayout enc)))) := ⟨rfl, rfl⟩

/-- Two rows named `T`: `Sub`'s and `WithSub`'s members. -/
private def twoT : Contract := { vars := [], structs := [("T", "Sub"), ("T", "WithSub")] }
/-- One row named `T`: `WithSub`'s. -/
private def oneT : Contract := { vars := [], structs := [("T", "WithSub")] }

/-- The report hides a struct row whose name a later row repeats, although it is described
as showing each own struct's members: `Sub`'s, with a different layout, is not seen.
Nothing in `Contract` excludes such rows. -/
theorem layoutReport_hides_struct :
    layoutReport twoT = layoutReport oneT ∧ ("T", "Sub") ∈ twoT.structs ∧
    (memberLayout "Sub").map (·.map (·.bytes)) ≠ (memberLayout "WithSub").map (·.map (·.bytes)) :=
  ⟨rfl, by decide, by decide +kernel⟩

end Layout

/-! ## Read correspondence -/

section Read
open ReadCorrespondence

/-- Nonzero `bool` bytes decode to 1, whatever their number. -/
theorem dec_bool_nonzero (bs : List Nat) (h : unbe bs ≠ 0) : Scalar.dec .bool bs = 1 := if_neg h

/-- A two-byte value starting at a slot's last byte does not fit the slot. -/
theorem value_not_fits (v : SVal (.prim .uint)) : ¬ (Root.value (.uint 2) v 0 31).Fits := by
  simp only [Root.Fits, Scalar.bytes]; omega

private def word (n : Int) (h : PrimTy.uint.inRange n = true := by decide) : SVal (.prim .uint) :=
  .prim ⟨n, h⟩

/-- A mapping root holds its own mapping only: here not one with another default. -/
theorem mapping_holds_own (s : Scalar) (slot : Nat) :
    ¬ (Root.mapping (K := .uint) s (.map .nil (word 0)) slot).Holds
      (.map .nil (word 1) : SVal (.ref (.mapping .uint (.prim .uint)))) := by
  intro h
  simp only [Root.Holds, word, heq_eq_eq, SVal.map.injEq, SVal.prim.injEq, true_and] at h
  exact absurd (congrArg Subtype.val h) (by decide)

/-- The slot a root starts at. -/
private def slotOf : Root → Nat
  | .value _ _ slot _ | .mapping _ _ slot => slot

/-- A struct inside a struct passes its absolute slot down: `Packed p` at member slot 1 of a
struct at slot 5 has the length of its `uint8[] xs` (member slot 2) at slot 8. -/
theorem nested_struct_array_slot :
    (deepDynRootsOfVal (fun _ => 0) [] [⟨"p", 1, 0, 96, .null⟩] 5 "p" (.ref (.struct "Packed"))
      (.struct (.cons (word 7) (.cons (.prim (p := .int) ⟨-2, by decide⟩) (.cons (word 9)
        (.cons (.array .nil .nil (by decide)) .nil)))))).map slotOf = [8] := by
  decide +kernel

end Read
/-- info: 'Solidity.Examples.MutationKills.DifferentialObservation.boundarySnap_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms boundarySnap_eq_iff
/-- info: 'Solidity.Examples.MutationKills.DifferentialObservation.untag_missing_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms untag_missing_fields
/-- info: 'Solidity.Examples.MutationKills.DifferentialObservation.decoders_check_tag' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms decoders_check_tag
/-- info: 'Solidity.Examples.MutationKills.DifferentialObservation.decodeImmutables_null' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms decodeImmutables_null
/-- info: 'Solidity.Examples.MutationKills.DifferentialObservation.entry_toJson_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms entry_toJson_fields
/-- info: 'Solidity.Examples.MutationKills.DifferentialObservation.valueBytes_bytes33' does not depend on any axioms -/
#guard_msgs in #print axioms valueBytes_bytes33
/-- info: 'Solidity.Examples.MutationKills.DifferentialObservation.placeAll_slots_bytes' does not depend on any axioms -/
#guard_msgs in #print axioms placeAll_slots_bytes
/-- info: 'Solidity.Examples.MutationKills.DifferentialObservation.shape_fixed_length' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms shape_fixed_length
/-- info: 'Solidity.Examples.MutationKills.DifferentialObservation.depth_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms depth_bound
/-- info: 'Solidity.Examples.MutationKills.DifferentialObservation.memberLayout_missing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms memberLayout_missing
/-- info: 'Solidity.Examples.MutationKills.DifferentialObservation.layoutJson_none' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms layoutJson_none
/-- info: 'Solidity.Examples.MutationKills.DifferentialObservation.layoutReport_fields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms layoutReport_fields
/-- info: 'Solidity.Examples.MutationKills.DifferentialObservation.dec_bool_nonzero' does not depend on any axioms -/
#guard_msgs in #print axioms dec_bool_nonzero
/-- info: 'Solidity.Examples.MutationKills.DifferentialObservation.value_not_fits' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms value_not_fits
/-- info: 'Solidity.Examples.MutationKills.DifferentialObservation.mapping_holds_own' depends on axioms: [propext] -/
#guard_msgs in #print axioms mapping_holds_own
/-- info: 'Solidity.Examples.MutationKills.DifferentialObservation.nested_struct_array_slot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms nested_struct_array_slot
/-- info: 'Solidity.Examples.MutationKills.DifferentialObservation.depth_siblings' does not depend on any axioms -/
#guard_msgs in #print axioms depth_siblings
/-- info: 'Solidity.Examples.MutationKills.DifferentialObservation.layoutReport_hides_struct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms layoutReport_hides_struct

end Solidity.Examples.MutationKills.DifferentialObservation
