import Solidity.Backend.Passes.Bytes.FullMachine.LocalInputStoreRead
import Solidity.Examples.Backend.BytesFullMachine.DenseLocals

/-! Concrete equal/distinct local checks for the Input-derived entry.
The original compiler Input is inhabited; no byte-image premise is supplied. -/
namespace Solidity.Examples.Backend.BytesFullMachine.LocalInputStoreRead
open Solidity.Backend
open Backend.Passes.Bytes.FullMachine
open Backend.Passes.Bytes.FullMachine.V2

/-- The unchanged compiler accepts the empty Solidity block with two uint locals
and has an original Input, so the following Input-parametric checks are inhabited. -/
theorem input_available (C : Contract) :
    ∃ (r : Evm.Compiler.Compilation 0 (Evm.Frag.init [.val .uint, .val .uint])
        (Solidity.Prog.nil (C := C)))
      (source : Solidity.State C [.val .uint, .val .uint]) (machine : Evm.Machine),
      Evm.Compiler.compile 0 (Evm.Frag.init _) .nil = some r ∧
      r.Input 1 0 (fun _ => ⟨0, Evm.W_pos⟩) source machine :=
  DenseLocals.input C 2

/-- After x = value, reading x returns the new value and recovers the exact update. -/
theorem same_local {C : Contract} {Δ : Ctx}
    {F : Evm.Frag [.val .uint, .val .uint]}
    {P : Solidity.Prog C [.val .uint, .val .uint] Δ} {b L frame : Nat}
    (r : Evm.Compiler.Compilation b F P) {base : Nat → Fin Evm.W}
    {snapshot : Solidity.State C [.val .uint, .val .uint]} {machine : Evm.Machine}
    (input : r.Input L frame base snapshot machine) (value : PrimTy.uint.Denote) (s : V2.State) :
    ∃ words : Nat → Fin Evm.W,
    let entered : V2.State := { s with data := ⟨s.data.stack,
      EntryRelocation.memory snapshot (NumericMemory.bytes words)⟩ }
    let code := encode (WordWrite.code 192 ++ WordRead.code 192)
    let initial := entered.withControl ⟨0, [Scalar.encodeValue .uint value]⟩
    let stored := WordWrite.result entered 34 192 (Scalar.encodeValue .uint value) []
    let final := stored.withControl ⟨68, [Scalar.encodeValue .uint (value)]⟩
    checkedAdvance 4 code initial = some (final, none) ∧
      LocalFrame.recoverLocal snapshot .here 192 final = some (snapshot.setLocal .here value) ∧
      ∀ observation : ByteObservation,
        ObservesBytes code initial observation ↔ ObservesBytes code final observation := by
  obtain ⟨words, result⟩ :=
    Backend.Passes.Bytes.FullMachine.V2.LocalInputStoreRead.recover r input
      .here .here value [] [] s 192 192 [] (by decide) (by decide) (by decide)
  refine ⟨words, ?_⟩
  simpa only [List.nil_append, List.append_nil, List.length_nil, Nat.zero_add] using result

/-- After x = value, reading y retains its original value while x is recovered from bytes. -/
theorem other_local {C : Contract} {Δ : Ctx}
    {F : Evm.Frag [.val .uint, .val .uint]}
    {P : Solidity.Prog C [.val .uint, .val .uint] Δ} {b L frame : Nat}
    (r : Evm.Compiler.Compilation b F P) {base : Nat → Fin Evm.W}
    {snapshot : Solidity.State C [.val .uint, .val .uint]} {machine : Evm.Machine}
    (input : r.Input L frame base snapshot machine) (value : PrimTy.uint.Denote) (s : V2.State) :
    ∃ words : Nat → Fin Evm.W,
    let entered : V2.State := { s with data := ⟨s.data.stack,
      EntryRelocation.memory snapshot (NumericMemory.bytes words)⟩ }
    let code := encode (WordWrite.code 192 ++ WordRead.code 160)
    let initial := entered.withControl ⟨0, [Scalar.encodeValue .uint value]⟩
    let stored := WordWrite.result entered 34 192 (Scalar.encodeValue .uint value) []
    let final := stored.withControl ⟨68, [Scalar.encodeValue .uint (snapshot.env.get (.there .here))]⟩
    checkedAdvance 4 code initial = some (final, none) ∧
      LocalFrame.recoverLocal snapshot .here 192 final = some (snapshot.setLocal .here value) ∧
      ∀ observation : ByteObservation,
        ObservesBytes code initial observation ↔ ObservesBytes code final observation := by
  obtain ⟨words, result⟩ :=
    Backend.Passes.Bytes.FullMachine.V2.LocalInputStoreRead.recover r input
      .here (.there .here) value [] [] s 192 160 [] (by decide) (by decide) (by decide)
  refine ⟨words, ?_⟩
  simpa only [List.nil_append, List.append_nil, List.length_nil, Nat.zero_add] using result

#print axioms input_available
#print axioms same_local
#print axioms other_local

end Solidity.Examples.Backend.BytesFullMachine.LocalInputStoreRead
