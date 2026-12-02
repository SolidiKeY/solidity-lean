import Solidity.Backend.Passes.Bytes.FullMachine.LocalFrame

/-! Compiler-input images composed with checked primitive local store/read.
The entry below replaces byte memory by the relocated numeric extension derived
from Input. It is not arbitrary raw-byte entry or the emitted compiler program.
Symbolic/heap representation and global fit/entry/output linkage remain open. -/
namespace Solidity.Backend.Passes.Bytes.FullMachine.V2.LocalInputStoreRead

/-- Store a runtime primitive and read any primitive local from the updated frame.
Input supplies all initial images; the caller supplies neither images nor a
numeric extension. Both executed coordinates and capacity remain component
obligations, not restrictions on the compiler's accepted domain. Static code
contains addresses only. Equal and distinct local indices are both permitted. -/
theorem recover {C : Contract} {Γ Δ : Ctx} {F : Evm.Frag Γ}
    {P : Solidity.Prog C Γ Δ} {b L frame : Nat}
    (r : Evm.Compiler.Compilation b F P) {base : Nat → Fin Evm.W}
    {snapshot : Solidity.State C Γ} {machine : Evm.Machine}
    (input : r.Input L frame base snapshot machine) {p q : PrimTy}
    (i : Idx Γ (.val p)) (j : Idx Γ (.val q)) (value : p.Denote)
    (before after : List UInt8) (s : State)
    (destination selected : Scalar.Word) (tail : Scalar.Stack)
    (writeCoordinate : destination.toNat = 160 + 32 * Evm.lvl 0 i)
    (readCoordinate : selected.toNat = 160 + 32 * Evm.lvl 0 j)
    (capacity : tail.length + 2 ≤ 1024) :
    ∃ words : Nat → Fin Evm.W,
    let entered : State := { s with data := ⟨s.data.stack,
      EntryRelocation.memory snapshot (NumericMemory.bytes words)⟩ }
    let code := before ++ (encode (WordWrite.code destination ++ WordRead.code selected) ++ after)
    let initial := entered.withControl ⟨before.length, Scalar.encodeValue p value :: tail⟩
    let stored := WordWrite.result entered (before.length + 34) destination
      (Scalar.encodeValue p value) tail
    let final := stored.withControl ⟨before.length + 68,
      Scalar.encodeValue q ((snapshot.setLocal i value).env.get j) :: tail⟩
    checkedAdvance 4 code initial = some (final, none) ∧
      LocalFrame.recoverLocal snapshot i destination final = some (snapshot.setLocal i value) ∧
      ∀ observation : ByteObservation,
        ObservesBytes code initial observation ↔ ObservesBytes code final observation := by
  obtain ⟨words, images⟩ := NumericMemory.input_images r input
  refine ⟨words, ?_⟩
  exact LocalFrame.recoverLocal_store_read snapshot i j value before after
    { s with data := ⟨s.data.stack,
      EntryRelocation.memory snapshot (NumericMemory.bytes words)⟩ }
    destination selected tail (fun k => (images k).2) writeCoordinate readCoordinate capacity

#print axioms recover

end Solidity.Backend.Passes.Bytes.FullMachine.V2.LocalInputStoreRead
