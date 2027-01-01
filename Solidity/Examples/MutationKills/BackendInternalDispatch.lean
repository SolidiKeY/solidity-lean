import Solidity.Backend.InternalDispatch.Chain
import Solidity.Backend.FunctionValues.Representation
import Solidity.Backend.CalldataPackets.RawBool.Execution
import Solidity.Backend.CalldataPackets.RawUint.Execution

/-!
# Mutation kills: internal dispatch, function values and calldata packets

Each theorem states a property of a definition of `Backend/InternalDispatch/Typed.lean`,
`Agreement.lean` or `Chain.lean`, `Backend/FunctionValues/` or `Backend/CalldataPackets/`
that fails under the one-change mutants its docstring names
(mutation run of the protocol in `docs/audits/direction-tools/mutation-run/`).  Those
mutants passed every module under `Solidity/` importing the definition, or passed them once
proof scripts and fixtures were adapted, every theorem statement unchanged.
-/

namespace Solidity.Examples.MutationKills.BackendInternalDispatch

open Backend

section Dispatch
open Backend.InternalDispatch
variable {E : Source.Env} {ps rs : List Source.STy} {m : Option Source.Mutability}

/-- For every finite family of distinct candidates smaller than the word range there is a table of
that size; the statement says nothing of its entries.
Mutant: `Table.capacity` is `size + 1 < Evm.W`. -/
theorem table_of_family (size : Nat) (candidate : Fin size → Candidate E ps rs m)
    (distinct : Function.Injective fun i => (candidate i).identity)
    (capacity : size < Evm.W) : ∃ t : Table E ps rs m, t.size = size :=
  ⟨⟨size, candidate, distinct, capacity⟩, rfl⟩

/-- Only a value of internal function type has a declaration name.
Mutants: `functionName` names an external function value, or a boolean. -/
theorem functionName_internal {D : Source.Layout} {τ : Source.STy} {d : Source.DeclName}
    (v : Source.Val D τ) (h : functionName v = some d) :
    ∃ ps rs m, τ = .fn false ps rs m := by
  cases v <;> first | exact ⟨_, _, _, rfl⟩ | cases h

/-- With no fuel a source call times out and changes nothing, whatever the program,
the frame and the candidate.  Mutant: `sourceCall` adds one to the horizon. -/
theorem sourceCall_zero (G : Source.Glob E) (F : Source.Fr) (c : Candidate E ps rs m)
    (args : Source.Vals E.layout ps) (st : Source.St E) :
    sourceCall G F 0 c args st = (.error .timeout, (Source.L0 E, st)) := rfl

/-- The dispatch arms are listed in table order.  Mutant: `Table.code` is reversed. -/
theorem code_sorted (t : Table E ps rs m) : t.code.Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j _ _ h
  simpa only [Table.code, List.getElem_finRange, Fin.lt_def] using h

end Dispatch

section Values
open Backend.FunctionValues
variable {D : Source.Layout} {ps rs : List Source.STy} {m : Option Source.Mutability}

/-- The field a codec is indexed by. -/
def codecField {τ : Source.STy} {f : Yul.Views.Field} (_ : Yul.Views.ScalarCodec D τ f) :
    Yul.Views.Field := f

/-- The field of the function-value codec reads the encoded value back from its word.  Encodings
fit in 192 bits, so this does not bound the width of the field.  Mutant: `codec` places the field at byte offset 8. -/
theorem codec_field_find (v : Source.Val D (.fn true ps rs m)) :
    (codecField (codec D ps rs m)).find (encode v).val = (encode v).val := by
  have h : (encode v).val < 256 ^ 24 := ((codec D ps rs m).encode v).isLt
  change (encode v).val / 256 ^ 0 % 256 ^ 24 = _
  omega

/-- A word represents an external function value iff it is its encoding.
Mutants: `Represents` ignores the source value, ignores the high bits of the word or
accepts the zero word; `ExternalValue` excludes the zero address. -/
theorem represents_iff (v : Source.Val D (.fn true ps rs m)) (w : Fin Evm.W) :
    Represents v w ↔ w = encode v := by
  constructor
  · rintro ⟨x, rfl, h⟩
    exact Fin.ext h
  · rintro rfl
    cases v with
    | externalFn a s h => exact ⟨⟨a, s, h⟩, rfl, rfl⟩
    | memRef h _ | storRef h _ | cdRef h _ => cases h

end Values

section Packets
open Backend.CalldataPackets
variable {D : Source.Layout}

/-- The decoded bool and uint tables keep the frame's calldata and have no object at another
offset.  Mutants, of either table: its `input` is `[]`; its objects also resolve at offset
`0`. -/
theorem tables_only (F : Source.Fr) (off len k : Nat) (h : k ≠ off) :
    (RawBool.table (D := D) F off len).input = F.cd ∧
      (RawUint.table (D := D) F off len).input = F.cd ∧
      (RawBool.table (D := D) F off len).objects k = none ∧
      (RawUint.table (D := D) F off len).objects k = none :=
  ⟨rfl, rfl, if_neg h, if_neg h⟩

/-- A demanded view records the offset and the length it was requested at.
Mutants: `rawView` adds one to either. -/
theorem rawView_request (F : Source.Fr) (r : Nat × Nat) :
    (RawUint.rawView (D := D) F r).rawOffset = r.1 ∧
      (RawUint.rawView (D := D) F r).rawLength = r.2 := ⟨rfl, rfl⟩

end Packets

end Solidity.Examples.MutationKills.BackendInternalDispatch

/-- info: 'Solidity.Examples.MutationKills.BackendInternalDispatch.table_of_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.BackendInternalDispatch.table_of_family
/-- info: 'Solidity.Examples.MutationKills.BackendInternalDispatch.functionName_internal' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.BackendInternalDispatch.functionName_internal
/-- info: 'Solidity.Examples.MutationKills.BackendInternalDispatch.sourceCall_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.BackendInternalDispatch.sourceCall_zero
/-- info: 'Solidity.Examples.MutationKills.BackendInternalDispatch.code_sorted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.BackendInternalDispatch.code_sorted
/-- info: 'Solidity.Examples.MutationKills.BackendInternalDispatch.codec_field_find' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.BackendInternalDispatch.codec_field_find
/-- info: 'Solidity.Examples.MutationKills.BackendInternalDispatch.represents_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.BackendInternalDispatch.represents_iff
/-- info: 'Solidity.Examples.MutationKills.BackendInternalDispatch.tables_only' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.BackendInternalDispatch.tables_only
/-- info: 'Solidity.Examples.MutationKills.BackendInternalDispatch.rawView_request' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Solidity.Examples.MutationKills.BackendInternalDispatch.rawView_request
