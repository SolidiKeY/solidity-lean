import Solidity.Tools.DifferentialObservationV2
import Solidity.Tools.Upstream
import Solidity.Tools.DifferentialObservationV2.ReadCorrespondence
import Solidity.Tools.DifferentialObservationV2.StateWire
import Solidity.Typing.Reachability
import Solidity.Typing.Fits

/-! Kernel controls over actual fuelled execution. These are intrinsic controls,
not bilateral compiler agreement or JSON codec roundtrip theorems. -/
namespace Solidity.Examples.DifferentialObservationV2
open Solidity.Tools.DifferentialObservationV2

private def C : Contract :=
  { vars := [("ticks", .prim .uint), ("scratch", .prim .uint)],
    transientRoots := ["scratch"] }

private def ticks : Loc C [] (.prim .uint) := .root "ticks" (by rfl)
private def scratch : Loc C [] (.prim .uint) := .root "scratch" (by rfl)
private def one : Val C [] .uint := .simple (.lit 1 (by decide))
private def bump : Prog C [] [] :=
  .cons (.assign ticks (.val (.binop .add (by rfl) (by rfl) (.read ticks) one))) .nil

private def initial : State C [] :=
  { storage := .cons (.prim ⟨0, by decide⟩) (.cons (.prim ⟨9, by decide⟩) .nil),
    H := [], heap := Heap.empty, env := (),
    net := [(⟨7, by decide⟩, 11)], selfBalance := ⟨13, by decide⟩,
    tx := { msgSender := ⟨7, by decide⟩, selfAddress := ⟨19, by decide⟩, msgValue := ⟨3, by decide⟩, timestamp := ⟨23, by decide⟩ } }

private def readWord (s : State C []) (l : Loc C [] (.prim .uint)) : TRes Int :=
  (Val.evalT s (.read l)).map (fun n => n.1)

private def first := captureRun initial "bump" bump
private def second : Option (StepCapture C) :=
  first.committed.map (fun s => captureRun s "bump" bump)

example : first.committed.map (fun s => readWord s ticks) = some (.ok 1) := rfl
example : (second.bind (·.committed)).map (fun s => readWord s ticks) = some (.ok 2) := rfl

-- The stored raw success is an actual Out, not an expected return-byte row.
example : first.actual.isOk = true := by decide
example : first.actual = Prog.runF 1000 bump initial.transactionEntry :=
  captureRun_actual _ _ _
private def expectedSuccess : State C [] :=
  { initial.transactionEntry with
    storage := .cons (.prim ⟨1, by decide⟩) (.cons (.prim ⟨0, by decide⟩) .nil) }
example : first.committed = some expectedSuccess.glob :=
  nextState_ok initial.transactionEntry (⟨expectedSuccess, List.prefix_refl _⟩ : Out C [] [])
example : first.RegularCallCoherent := captureRun_coherent _ _ _

-- Transaction entry clears a genuine nonzero transient cell; rollback is to
-- this entered state, never a fabricated failed intermediate state or before.
example : readWord initial scratch = .ok 9 := rfl
example : readWord first.entered scratch = .ok 0 := rfl

private def writeRevert : Prog C [] [] :=
  .cons (.assign ticks (.val (.simple (.lit 99 (by decide))))) (.cons .revert .nil)
private def reverted := captureRun initial "write-revert" writeRevert

example : reverted.actual = .error .revert := rfl
example : reverted.committed = some initial.transactionEntry :=
  StepCapture.rollback reverted (captureRun_coherent _ _ _) (.inl rfl)
example : reverted.committed.map (fun s => readWord s ticks) = some (.ok 0) := rfl
example : reverted.committed.map (·.net) = some initial.net := rfl
example : reverted.committed.map (·.tx) = some initial.tx := rfl
example : reverted.committed.map (·.selfBalance) = some initial.selfBalance := rfl

-- A later failure cannot erase an earlier transaction's successful update.
private def afterFailure : Option (State C []) :=
  first.committed.bind (fun s => (captureRun s "write-revert" writeRevert).committed)
example : afterFailure = first.committed :=
  nextState_revert (H := []) (Γ := []) (first.committed.getD initial)
example : afterFailure.map (fun s => readWord s ticks) = some (.ok 1) := rfl
example : first.committed.map (·.net) = some initial.net := rfl
example : first.committed.map (·.tx) = some initial.tx := rfl

private def payload : Prog C [] [] :=
  .cons (.revertData [.bytes [0, 1, 255, 0]]) .nil
example : (captureRun initial "payload" payload).actual =
    .error (.revertWith [0, 1, 255, 0]) := rfl
example : (captureRun initial "payload" payload).committed =
    some initial.transactionEntry :=
  nextState_revertWith (H := []) (Γ := []) initial.transactionEntry [0, 1, 255, 0]

private def exhausted : Prog C [] [] := .cons .assumeFalse .nil
example : (captureRun initial "exhausted" exhausted).actual = .error .exhausted := rfl
example : (captureRun initial "exhausted" exhausted).committed = none :=
  (nextState_incomplete (H := []) (Γ := []) initial.transactionEntry).2.2

-- This fuelled loop's raw divergence tag is not an exhaustion tag. A zero-fuel
-- control avoids changing the producer's fixed 1000 fuel or any proof budget.
private def loopForever : Prog C [] [] :=
  .cons (.loop .auto (.simple (.bool true)) .nil) .nil
example : Prog.runF 0 loopForever initial.transactionEntry = .error .diverge := rfl
example : nextState initial.transactionEntry
    (Prog.runF 0 loopForever initial.transactionEntry) = none := rfl

/- Range-erased codec controls. These do not claim a JSON or full-State codec. -/
example (p : PrimTy) (v : p.Denote) :
    Codec.decodePrim p (Codec.encodePrim p v) = some v := Codec.decodePrim_encodePrim p v

example : Codec.decodePrim .uint (.bool true) = none := rfl
example : Codec.decodePrim .int (.uint 7) = none := rfl
example : Codec.decodePrim .uint (.uint (-1)) = none := rfl
example : Codec.decodePrim .uint (.uint (2 ^ 256)) = none := by decide +kernel
example : Codec.decodePrim .int (.int (2 ^ 255)) = none := by decide +kernel
example : Codec.decodePrim .int (.int (-(2 ^ 255) - 1)) = none := by decide +kernel
example : Codec.decodeResult (.ok [7, -1, 9]) = none := rfl
example : Codec.decodeResult (.panic (2 ^ 256)) = none := by decide +kernel

private def duplicateKey : Semantics.ExtKey :=
  ⟨⟨7, by decide⟩, "probe", [.bool true, .uint ⟨7, by decide⟩, .int ⟨-9, by decide⟩]⟩

private def externalVariants : List Semantics.ExtResult :=
  [.ok [⟨0, by decide⟩, ⟨17, by decide⟩], .error [0, 255, 1],
    .panic ⟨17, by decide⟩, .other [255, 0]]

private def duplicateTx : TTx :=
  { msgSender := ⟨7, by decide⟩, selfAddress := ⟨19, by decide⟩,
    msgValue := ⟨3, by decide⟩, timestamp := ⟨23, by decide⟩,
    ext := externalVariants.map fun r => (duplicateKey, r) }

example : (Codec.encodeKey duplicateKey).args = [.bool true, .uint 7, .int (-9)] := rfl
example : (Codec.encodeTx duplicateTx).ext.length = 4 := rfl
example : Codec.decodeTx (Codec.encodeTx duplicateTx) = some duplicateTx :=
  Codec.decodeTx_encodeTx duplicateTx
example : Codec.decodeTx { (Codec.encodeTx duplicateTx) with timestamp := -1 } = none := rfl
example : Codec.decodeKey { addr := 7, fn := "probe", args := [.uint 7, .int (2 ^ 255)] } = none := by decide +kernel

private def duplicateLedger : Ledger :=
  [(⟨7, by decide⟩, -11), (⟨7, by decide⟩, 13), (⟨19, by decide⟩, -(2 ^ 300))]

example : Codec.encodeLedger duplicateLedger = [(7, -11), (7, 13), (19, -(2 ^ 300))] := rfl
example : Codec.decodeLedger (Codec.encodeLedger duplicateLedger) = some duplicateLedger :=
  Codec.decodeLedger_encodeLedger duplicateLedger
example : Codec.decodeLedger [(7, -11), (-1, 13)] = none := rfl

end Solidity.Examples.DifferentialObservationV2

namespace Solidity.Examples.DifferentialObservationV2.StorageCodecControls
open Solidity Solidity.Tools.DifferentialObservationV2.Codec
open StorageCodec

private def word (n : Int) (h : PrimTy.uint.inRange n = true) : SVal (.prim .uint) :=
  .prim ⟨n, h⟩

private def duplicates : SMap .uint (.prim .uint) :=
  .cons ⟨7, rfl⟩ (word 11 rfl) (.cons ⟨7, rfl⟩ (word 13 rfl) .nil)
private def mapping : SVal (.ref (.mapping .uint (.prim .uint))) :=
  .map duplicates (word 19 rfl)
private def retained : SVal (.ref (.array (.ref (.mapping .uint (.prim .uint))))) :=
  .array (.cons mapping .nil) (.cons mapping (.cons mapping .nil)) (by decide +kernel)

example : encodeEntries duplicates =
    .cons (.uint 7) (.prim (.uint 11)) (.cons (.uint 7) (.prim (.uint 13)) .nil) := rfl
example : encodeValue mapping = .map (encodeEntries duplicates) (.prim (.uint 19)) := rfl
example : encodeValue retained = .array 1 (.cons (encodeValue mapping) .nil)
    (.cons (encodeValue mapping) (.cons (encodeValue mapping) .nil)) := rfl
example : decodeValue (encodeValue retained) _ = some retained := decodeValue_encode retained
example : decodeFields (.cons (.prim (.uint 3)) .nil) [] = none := rfl
example : decodeFields .nil [("x", .prim .uint)] = none := rfl
example : decodeValue (.fixed (.cons (.prim (.uint 3)) .nil))
    (.ref (.fixed (.prim .uint) 2)) = none := rfl
example : decodeValue (.array 2 (.cons (.prim (.uint 3)) .nil) .nil)
    (.ref (.array (.prim .uint))) = none := rfl
example : decodeValue (.map (.cons (.bool true) (.prim (.uint 3)) .nil) (.prim (.uint 0)))
    (.ref (.mapping .uint (.prim .uint))) = none := rfl
example : decodeValue (.array 0 .nil (.cons (.prim (.uint (-1))) .nil))
    (.ref (.array (.prim .uint))) = none := rfl
example : decodeValue (.array (2 ^ 256) .nil .nil) (.ref (.array (.prim .uint))) = none := by
  simp only [decodeValue, Nat.lt_irrefl, dite_false]
end Solidity.Examples.DifferentialObservationV2.StorageCodecControls

namespace Solidity.Examples.DifferentialObservationV2.MemoryCodecControls
open Solidity Solidity.Tools.DifferentialObservationV2.Codec

private def R : RefTy := .array (.prim .uint)
private def H : HTy := [R, R]
private def first : HRef H R := ⟨0, rfl⟩
private def second : HRef H R := ⟨1, rfl⟩

example : encodeMemoryValue (.ref R) first = .reference 0 := rfl
example : encodeMemoryValue (.ref R) second = .reference 1 := rfl
example : decodeMemoryValue H (.ref R) (encodeMemoryValue (.ref R) second) = some second :=
  decodeMemoryValue_encode (.ref R) second
example : decodeList (decodeMemoryValue H (.ref R)) [.reference 0, .reference 0, .reference 1] =
    some [first, first, second] := rfl
example : decodeMemoryValue H (.ref R) (.reference 2) = none := rfl
example : decodeMemoryValue H (.ref (.array (.prim .int))) (.reference 0) = none := rfl
example : decodeMemoryValue H (.prim .uint) (.reference 0) = none := rfl
example : decodeMemoryValue H (.ref R) (.primitive (.uint 0)) = none := rfl
example : decodeMemoryValue H (.prim .uint) (.primitive (.uint (-1))) = none := rfl

example : decodeMemoryFields H [("x", .ref R), ("x", .ref R)]
    [.reference 1, .reference 1] = some (second, second, ()) := rfl
example : decodeMemoryFields H [("x", .ref R)] [] = none := rfl
example : decodeMemoryFields H [] [.reference 0] = none := rfl
example : decodeMemoryFields H [("x", .prim .uint), ("y", .ref R)]
    [.reference 0, .primitive (.uint 3)] = none := rfl

example (fs : List (Name × Ty)) (v : MFields H fs) :
    decodeMemoryFields H fs (encodeMemoryFields fs v) = some v :=
  decodeMemoryFields_encode fs v

end Solidity.Examples.DifferentialObservationV2.MemoryCodecControls

namespace Solidity.Examples.DifferentialObservationV2.HeapCodecControls
open Solidity Solidity.Tools.DifferentialObservationV2.Codec

private def R : RefTy := .array (.prim .uint)
private def H : HTy := [R, R, .array (.ref R), .fixed (.prim .uint) 2]
private def a : HRef H R := ⟨0, rfl⟩
private def b : HRef H R := ⟨1, rfl⟩
private def heap : Heap H :=
  (⟨[⟨3, by decide⟩], by decide⟩,
   ⟨[⟨9, by decide⟩], by decide⟩,
   ⟨[a, a, b], by decide⟩,
   ⟨[⟨4, by decide⟩, ⟨5, by decide⟩], rfl⟩, ())

-- Two distinct leaf objects, shared IDs and a fixed object all survive.
example : encodeHeap H heap =
    [.array [.primitive (.uint 3)], .array [.primitive (.uint 9)],
     .array [.reference 0, .reference 0, .reference 1],
     .fixed [.primitive (.uint 4), .primitive (.uint 5)]] := rfl
example : decodeHeap H (encodeHeap H heap) = some heap := decodeHeap_encode H heap
example (H : HTy) (heap : Heap H) : decodeHeap H (encodeHeap H heap) = some heap :=
  decodeHeap_encode H heap
example (H : HTy) (R : RefTy) (v : MObj H R) :
    decodeMemoryObject H R (encodeMemoryObject R v) = some v := decodeMemoryObject_encode R v
example (H : HTy) (Rs : List RefTy) (vs : Objs H Rs) :
    decodeObjects H Rs (encodeObjects Rs vs) = some vs := decodeObjects_encode Rs vs

-- Object count, shape, length and slot validity are checked independently.
example : decodeHeap H [] = none := rfl
example : decodeHeap [] [.array []] = none := rfl
example : decodeMemoryObject H R (.fixed [.primitive (.uint 3)]) = none := rfl
example : decodeMemoryObject H (.fixed (.prim .uint) 2)
    (.fixed [.primitive (.uint 3)]) = none := rfl
example : decodeMemoryObject H (.array (.ref R)) (.array [.reference 4]) = none := rfl
example : decodeMemoryObject H (.array (.ref R)) (.array [.reference 2]) = none := rfl
example : decodeMemoryObject H R (.array [.primitive (.uint (-1))]) = none := rfl
example : decodeMemoryObject H (.mapping .uint (.prim .uint)) (.array []) = none := rfl
-- Changing a leaf changes the full capture even without a reference from another object.
example : encodeHeap [R] (⟨[⟨3, by decide⟩], by decide⟩, ()) ≠
    encodeHeap [R] (⟨[⟨9, by decide⟩], by decide⟩, ()) := by decide

end Solidity.Examples.DifferentialObservationV2.HeapCodecControls

namespace Solidity.Examples.DifferentialObservationV2.StateCodecControls
open Solidity Solidity.Tools.DifferentialObservationV2.Codec

private def R : RefTy := .array (.prim .uint)
private def C : Contract := { vars := [("xs", .ref R)] }
private def root : SRef C (.ref R) := ⟨"xs", rfl, .nil⟩
private def H : HTy := [R]
private def ref : HRef H R := ⟨0, rfl⟩
private def storage : Storage C :=
  .cons (.array (.cons (.prim ⟨3, by decide⟩) .nil)
    (.cons (.prim ⟨7, by decide⟩) .nil) (by decide)) .nil
private def ledger : Ledger := [(⟨1, by decide⟩, -8), (⟨1, by decide⟩, 12)]
private def Γ : Ctx := [.val .int, .alias R, .alias R, .mem R, .mem R, .old, .oldNet, .kint]
private def state : State C Γ :=
  { storage, H, heap := (⟨[⟨6, by decide⟩], by decide⟩, ()),
    env := (⟨-4, by decide⟩, some root, none, some ref, none, storage, ledger, -1000, ()),
    net := ledger, selfBalance := ⟨13, by decide⟩,
    tx := { msgSender := ⟨11, by decide⟩, selfAddress := ⟨19, by decide⟩, msgValue := ⟨5, by decide⟩, timestamp := ⟨23, by decide⟩ } }

example (C : Contract) (Γ : Ctx) (s : State C Γ) :
    decodeState C Γ (encodeState s) = some s := decodeState_encode s
example : decodeState C Γ (encodeState state) = some state := decodeState_encode state
example : (encodeState state).locals =
    [.value (.int (-4)), .alias (some ⟨"xs", .ref R, .nil⟩), .alias none,
     .memory (some (.reference 0)), .memory none, .old (StorageCodec.encodeFields storage),
     .oldNet [(1, -8), (1, 12)], .kint (-1000)] := rfl
example : (decodeState C Γ (encodeState state)).map (fun s => s.tx.timestamp.val) = some 23 := rfl
example : decodeState C Γ {encodeState state with selfBalance := -1} = none := rfl
example : decodeState C Γ {encodeState state with locals := []} = none := rfl
example : decodeState C Γ {encodeState state with objects := []} = none := rfl
example : decodeEnvironment C H [] [.kint 0] = none := rfl
example : decodeLocal C H (.alias R) (.memory none) = none := rfl
example : decodeLocal C H (.mem R) (.memory (some (.reference 1))) = none := rfl
example : decodeLocal C H (.alias R) (.alias none) = some none := rfl
example : decodeLocal C H (.mem R) (.memory none) = some none := rfl

-- A typed alias can point past live/fixed bounds; later reads decide failure.
private def pastEnd : Path (.ref (.fixed (.prim .uint) 1)) (.prim .uint) :=
  .atF ⟨9, by decide⟩ .nil
example : decodePath (encodePath pastEnd) _ _ = some pastEnd := decodePath_encode pastEnd
example : decodePath (.atF (.uint 9) .nil) (.ref (.fixed (.prim .uint) 1)) (.prim .uint) =
    some pastEnd := rfl
private def maxIndex : PrimTy.uint.Denote := ⟨115792089237316195423570985008687907853269984665640564039457584007913129639935, by decide⟩
private def far : Path (.ref R) (.prim .uint) := .at maxIndex .nil
example : decodePath (encodePath far) _ _ = some far := decodePath_encode far
private def member : Path (.ref (.struct "Token")) (.prim .uint) := .field (f := "value") rfl .nil
example : decodePath (encodePath member) _ _ = some member := decodePath_encode member
private def signedKey : Path (.ref (.mapping .int (.prim .bool))) (.prim .bool) :=
  .key ⟨-3, by decide⟩ .nil
private def boolKey : Path (.ref (.mapping .bool (.prim .uint))) (.prim .uint) := .key true .nil
example : decodePath (encodePath signedKey) _ _ = some signedKey := decodePath_encode signedKey
example : decodePath (encodePath boolKey) _ _ = some boolKey := decodePath_encode boolKey
example : decodeReference C (.ref R) (encodeReference root) = some root := decodeReference_encode root
example : decodeReference C (.ref R) ⟨"absent", .ref R, .nil⟩ = none := rfl
example : decodeReference C (.ref R) ⟨"xs", .prim .uint, .nil⟩ = none := rfl
example : decodePath (.field "absent" (.prim .uint) .nil) (.ref (.struct "Token")) (.prim .uint) = none := rfl
example : decodePath (.field "value" (.prim .bool) .nil) (.ref (.struct "Token")) (.prim .bool) = none := rfl
example : decodePath .nil (.prim .uint) (.prim .int) = none := rfl
example : decodePath (.at (.uint 9) .nil) (.ref (.fixed (.prim .uint) 1)) (.prim .uint) = none := rfl
example : decodePath (.atF (.uint 9) .nil) (.ref R) (.prim .uint) = none := rfl
example : decodePath (.at (.uint (-1)) .nil) (.ref R) (.prim .uint) = none := rfl
example : decodePath (.key (.uint 1) .nil) (.ref (.mapping .bool (.prim .uint))) (.prim .uint) = none := rfl
example : decodePath (.key (.uint (-1)) .nil) (.ref (.mapping .uint (.prim .uint))) (.prim .uint) = none := rfl

end Solidity.Examples.DifferentialObservationV2.StateCodecControls

namespace Solidity.Examples.DifferentialObservationV2.OutcomeCodecControls
open Solidity Solidity.Tools.DifferentialObservationV2 Solidity.Tools.DifferentialObservationV2.Codec

example : decodeByte 0 = some 0 := rfl
example : decodeByte 255 = some 255 := rfl
example : decodeByte 256 = none := rfl
example : decodeHalt (.revertWith [0, 255, 0]) = some (.revertWith [0, 255, 0]) := rfl
example : decodeHalt (.revertWith [0, 256, 0]) = none := rfl
example : encodeHalt .revert ≠ encodeHalt (.revertWith []) := by decide
example : decodeHalt (.revertWith []) = some (.revertWith []) := rfl
example : decodeHalt .panic = some .panic := rfl
example : decodeHalt .exhausted = some .exhausted := rfl
example : decodeHalt .diverge = some .diverge := rfl
example (h : THalt) : decodeHalt (encodeHalt h) = some h := decodeHalt_encode h
example (C : Contract) (H : HTy) (Γ : Ctx) (o : TRes (Out C H Γ)) :
    decodeOutcome C H Γ (encodeOutcome o) = some o := decodeOutcome_encode o
example (C : Contract) (c : StepCapture C) : decodeCapture C (encodeCapture c) = some c :=
  decodeCapture_encode c

private def C : Contract := { vars := [] }
private def R : RefTy := .array (.prim .uint)
private def grown : State C [.kint] :=
  { storage := .nil, H := [R], heap := (⟨[], by decide⟩, ()), env := (42, ()) }
private def out : Out C [] [.kint] := ⟨grown, List.nil_prefix⟩
private def captured : StepCapture C :=
  { before := State.init C, entered := State.init C, outCtx := [.kint],
    origin := .interpreter 1000 "growth-control", actual := .ok out, committed := some grown.glob }
example : decodeOutcome C [] [.kint] (encodeOutcome (.ok out)) = some (.ok out) := rfl
-- Changing the entry heap or output context must not fabricate extension evidence.
example : decodeOutcome C [.struct "Token"] [.kint] (encodeOutcome (.ok out)) = none := rfl
example : decodeOutcome C [R] [] (.ok (encodeState (State.init C))) = none := rfl
example : decodeOutcome C [] [] (encodeOutcome (.ok out)) = none := rfl
example : (decodeCapture C (encodeCapture captured)).map (·.outCtx) = some [.kint] := rfl
example : (decodeCapture C (encodeCapture captured)).map (·.origin) =
    some (.interpreter 1000 "growth-control") := rfl
example : decodeCapture C {encodeCapture captured with outCtx := []} = none := rfl
-- Dispatch tags are retained data; these tests do not certify guard producers.
example : (encodeCapture {captured with origin := .scalarRangeGuard}).origin = .scalarRangeGuard := rfl
example : (encodeCapture {captured with origin := .nonpayableConstructorGuard}).origin =
    .nonpayableConstructorGuard := rfl

end Solidity.Examples.DifferentialObservationV2.OutcomeCodecControls

namespace Solidity.Examples.DifferentialObservationV2
open Solidity.Tools.DifferentialObservationV2 Solidity.Tools.DifferentialObservationV2.Codec

-- Exercise encoding of the actual existing interpreter captures, not replacement evaluation.
example : decodeCapture C (encodeCapture first) = some first := decodeCapture_encode first
example : decodeCapture C (encodeCapture reverted) = some reverted := decodeCapture_encode reverted
example : decodeCapture C (encodeCapture (captureRun initial "payload" payload)) =
    some (captureRun initial "payload" payload) := decodeCapture_encode _
example : (encodeCapture (captureRun initial "payload" payload)).actual =
    .error (.revertWith [0, 1, 255, 0]) := rfl
example : (encodeCapture (captureRun initial "exhausted" exhausted)).actual = .error .exhausted := rfl
example : (encodeCapture (captureRun initial "exhausted" exhausted)).committed = none := rfl

end Solidity.Examples.DifferentialObservationV2

namespace Solidity.Examples.DifferentialObservationV2.DecimalWireControls
open Solidity.Tools.DifferentialObservationV2.Codec.DecimalWire

example (n : Nat) : decodeNat (encodeNat n) = some n := decodeNat_encode n
example (z : Int) : decodeInt (encodeInt z) = some z := decodeInt_encode z
example (s : String) (n : Nat) : decodeNat s = some n ↔ encodeNat n = s := decodeNat_iff s n
example (s : String) (z : Int) : decodeInt s = some z ↔ encodeInt z = s := decodeInt_iff s z
private theorem encZero : encodeNat 0 = "0" := by
  unfold encodeNat; rw [digitsReverse]; rfl
private theorem encOne : encodeNat 1 = "1" := by
  unfold encodeNat; rw [digitsReverse]; rfl
private theorem encTen : encodeNat 10 = "10" := by
  unfold encodeNat
  rw [digitsReverse]
  change String.mk (((⟨0, by decide⟩ : Digit) :: digitsReverse 1).reverse.map encodeDigit) = "10"
  rw [digitsReverse]; rfl
example : encodeNat 0 = "0" := encZero
example : encodeNat 10 = "10" := encTen
example : encodeInt (-10) = "-10" := by
  change String.mk ('-' :: (encodeNat 10).toList) = "-10"
  rw [encTen]; rfl
example : decodeInt "0" = some 0 := by
  have h : encodeInt 0 = "0" := encZero
  rw [← h]; exact decodeInt_encode 0
example : decodeInt "-1" = some (-1) := by
  have h : encodeInt (-1) = "-1" := by
    change String.mk ('-' :: (encodeNat 1).toList) = "-1"
    rw [encOne]; rfl
  rw [← h]; exact decodeInt_encode (-1)
example : decodeNat "" = none := by
  change (if encodeNat 0 = "" then some 0 else none) = none
  rw [encZero]; rfl
private theorem leadingZero : decodeNat "01" = none := by
  change (if encodeNat 1 = "01" then some 1 else none) = none
  rw [encOne]; rfl
example : decodeNat "01" = none := leadingZero
example : decodeNat "+1" = none := by decide
example : decodeNat "-1" = none := by decide
example : decodeInt "-0" = none := by
  change decodeInt (String.mk ('-' :: ['0'])) = none
  rw [decodeInt_minus]
  have h : decodeNat "0" = some 0 := by rw [← encZero]; exact decodeNat_encode 0
  change (decodeNat "0").bind _ = none
  rw [h]; change (if encodeNat 0 = "-0" then some (0 : Int) else none) = none
  rw [encZero]; rfl
example : decodeInt "-01" = none := by
  change decodeInt (String.mk ('-' :: ['0', '1'])) = none
  rw [decodeInt_minus]
  change (decodeNat "01").bind _ = none
  rw [leadingZero]; rfl
example : decodeInt "+1" = none := by decide
example : decodeInt " 1" = none := by decide
example : decodeInt "1\n" = none := by decide
example : decodeInt "1.0" = none := by decide
example : decodeInt "1e0" = none := by decide
example : decodeInt "١" = none := by decide
example : decodeInt "１" = none := by decide

-- Executable controls above machine-number range; the arbitrary-size inverse is proved above.
/-- info: "18446744073709551616" -/
#guard_msgs in
#eval encodeNat 18446744073709551616
/-- info: some 18446744073709551616 -/
#guard_msgs in
#eval decodeNat "18446744073709551616"
/-- info: "-115792089237316195423570985008687907853269984665640564039457584007913129639936" -/
#guard_msgs in
#eval encodeInt (-115792089237316195423570985008687907853269984665640564039457584007913129639936)
/-- info: some (-115792089237316195423570985008687907853269984665640564039457584007913129639936) -/
#guard_msgs in
#eval decodeInt "-115792089237316195423570985008687907853269984665640564039457584007913129639936"

end Solidity.Examples.DifferentialObservationV2.DecimalWireControls

namespace Solidity.Examples.DifferentialObservationV2.HexWireControls
open Solidity.Tools.DifferentialObservationV2.Codec.HexWire

example (bs : List UInt8) : decodeBytes (encodeBytes bs) = some bs := decodeBytes_encode bs
example (s : String) (bs : List UInt8) : decodeBytes s = some bs ↔ encodeBytes bs = s :=
  decodeBytes_iff s bs
example : encodeBytes [] = "0x" := rfl
example : decodeBytes "0x" = some [] := rfl
example : encodeBytes [0, 1, 15, 16, 255, 0] = "0x00010f10ff00" := rfl
example : decodeBytes "0x00010f10ff00" = some [0, 1, 15, 16, 255, 0] := rfl
example : encodeBytes [0, 1] ≠ encodeBytes [1] := by decide
example : encodeBytes [1, 0] ≠ encodeBytes [0, 1] := by decide
example : decodeBytes "" = none := rfl
example : decodeBytes "00" = none := rfl
example : decodeBytes "0X00" = none := rfl
example : decodeBytes "0x0" = none := rfl
example : decodeBytes "0x000" = none := rfl
example : decodeBytes "0xFF" = none := rfl
example : decodeBytes "0xfF" = none := rfl
example : decodeBytes "0xgg" = none := rfl
example : decodeBytes "0x00 " = none := rfl
example : decodeBytes " 0x00" = none := rfl
example : decodeBytes "0x00\n" = none := rfl
example : decodeBytes "0x-1" = none := rfl
example : decodeBytes "0xＦＦ" = none := rfl

-- Executable exhaustive alphabet control; the arbitrary-list theorem above is kernel checked.
/-- info: true -/
#guard_msgs in
#eval let bytes := (List.range 256).map UInt8.ofNat
      decodeBytes (encodeBytes bytes) == some bytes

end Solidity.Examples.DifferentialObservationV2.HexWireControls

namespace Solidity.Examples.DifferentialObservationV2.JsonAtomControls
open Solidity.Tools.DifferentialObservationV2.Codec.JsonWire

example (n : Nat) : decodeNat (encodeNat n) = some n := decodeNat_encode n
example (z : Int) : decodeInt (encodeInt z) = some z := decodeInt_encode z
example (bs : List UInt8) : decodeBytes (encodeBytes bs) = some bs := decodeBytes_encode bs
example (j : Lean.Json) (n : Nat) : decodeNat j = some n ↔ encodeNat n = j := decodeNat_iff j n
example (j : Lean.Json) (z : Int) : decodeInt j = some z ↔ encodeInt z = j := decodeInt_iff j z
example (j : Lean.Json) (bs : List UInt8) : decodeBytes j = some bs ↔ encodeBytes bs = j :=
  decodeBytes_iff j bs
example (xs : List Int) : decodeArray decodeInt (encodeArray encodeInt xs) = some xs :=
  decodeArray_encode _ _ decodeInt_encode xs
example (xs : List (List UInt8)) : decodeArray decodeBytes (encodeArray encodeBytes xs) = some xs :=
  decodeArray_encode _ _ decodeBytes_encode xs

-- JSON numbers never substitute for the prescribed decimal/hex strings.
example : decodeNat (.num 1) = none := rfl
example : decodeInt (.num 1) = none := rfl
example : decodeBytes (.num 0) = none := rfl
example : decodeInt (.bool true) = none := rfl
example : decodeNat .null = none := rfl
example : decodeBytes (.arr #[]) = none := rfl
example : decodeBytes (.str "0x00ff00") = some [0, 255, 0] := rfl
example : decodeBytes (.str "0xFF") = none := rfl
example : decodeArray decodeBytes (.str "0x") = none := rfl
-- Arrays retain duplicates and reject a malformed middle element without skipping it.
example : encodeArray encodeBytes [[0], [255], [0]] =
    .arr #[.str "0x00", .str "0xff", .str "0x00"] := rfl
example : decodeArray decodeBytes (.arr #[.str "0x00", .str "0xff", .str "0x00"]) =
    some [[0], [255], [0]] := rfl
example : decodeArray decodeBytes (.arr #[.str "0x00", .num 1, .str "0xff"]) = none := rfl

/-- info: none -/
#guard_msgs in
#eval decodeNat (.str "01")
/-- info: none -/
#guard_msgs in
#eval decodeInt (.str "-0")
/-- info: some 18446744073709551616 -/
#guard_msgs in
#eval decodeNat (.str "18446744073709551616")

end Solidity.Examples.DifferentialObservationV2.JsonAtomControls

namespace Solidity.Examples.DifferentialObservationV2
open Solidity.Tools.DifferentialObservationV2

private def bumpCall : RegularCallSpec C := ⟨[], "bump", bump⟩
private def revertCall : RegularCallSpec C := ⟨[], "write-revert", writeRevert⟩
private def payloadCall : RegularCallSpec C := ⟨[], "payload", payload⟩
private def exhaustedCall : RegularCallSpec C := ⟨[], "exhausted", exhausted⟩
private def twiceCaptured := captureRegularCalls initial [bumpCall, bumpCall]
private def rollbackCaptured := captureRegularCalls initial [bumpCall, revertCall, bumpCall]
private def stoppedCaptured := captureRegularCalls initial [bumpCall, exhaustedCall, bumpCall]

example (C : Contract) (s : State C []) (calls : List (RegularCallSpec C)) :
    FaithfulRegularTrace s calls (captureRegularCalls s calls) := captureRegularCalls_faithful s calls
example (C : Contract) (s : State C []) (calls : List (RegularCallSpec C)) :
    (captureRegularCalls s calls).reached.length + (captureRegularCalls s calls).remaining.length =
      calls.length := captureRegularCalls_partition s calls
example : (captureRegularCalls initial []).continuation = some initial := rfl
example : twiceCaptured.reached.map (fun c => c.committed.map (fun s => readWord s ticks)) =
    [some (.ok 1), some (.ok 2)] := rfl
example : twiceCaptured.remaining = [] := rfl
example : twiceCaptured.continuation.map (fun s => readWord s ticks) = some (.ok 2) := rfl
-- A reverted update preserves the first committed update; the third call runs on that state.
example : rollbackCaptured.reached.map (fun c => c.committed.map (fun s => readWord s ticks)) =
    [some (.ok 1), some (.ok 1), some (.ok 2)] := rfl
example : rollbackCaptured.continuation.map (fun s => readWord s ticks) = some (.ok 2) := rfl
example : (captureRegularCalls initial [payloadCall, bumpCall]).continuation.map
    (fun s => readWord s ticks) = some (.ok 1) := rfl
example : (captureRegularCalls initial [payloadCall, bumpCall]).reached.head?.map
    (fun c => Codec.encodeOutcome c.actual) = some (.error (.revertWith [0, 1, 255, 0])) := rfl
-- Incomplete execution is recorded once and the exact successor remains unexecuted.
example : stoppedCaptured.reached.length = 2 := rfl
example : stoppedCaptured.remaining.map (·.identity) = ["bump"] := rfl
example : stoppedCaptured.continuation = none := rfl
example : stoppedCaptured.reached.head?.bind (fun c => c.committed.map (fun s => readWord s ticks)) =
    some (.ok 1) := rfl
example : (captureRegularCalls initial [exhaustedCall, bumpCall]).reached.length = 1 := rfl
example : (captureRegularCalls initial [exhaustedCall, bumpCall]).remaining.map (·.identity) = ["bump"] := rfl

end Solidity.Examples.DifferentialObservationV2

namespace Solidity.Examples.DifferentialObservationV2.Sha256Controls
open Solidity.Tools.Upstream

-- FIPS 180-4 / NIST test vectors: empty, one block, and the two-block 56-byte message
-- whose padding crosses a block boundary.
#guard Sha256.hex "".toUTF8 == "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
#guard Sha256.hex "abc".toUTF8 == "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
#guard Sha256.hex "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8 ==
  "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
-- A one-byte change changes the digest: the manifest binding cannot ignore content.
#guard Sha256.hex "abd".toUTF8 != Sha256.hex "abc".toUTF8
-- A 1000-byte (16-block) message, cross-checked with Node `createHash('sha256')`.
#guard Sha256.hex (String.mk (List.replicate 1000 'a')).toUTF8 ==
  "41edece42d63e8d9bf515a9ba6932e1c20cbc9f5a5d134645adb5db1b9737ea3"
-- Every message length mod 64 (around both padding boundaries) yields a 32-byte digest.
#guard (List.range 130).all fun n => (Sha256.hex (ByteArray.mk (Array.replicate n 0))).length == 64

end Solidity.Examples.DifferentialObservationV2.Sha256Controls

namespace Solidity.Examples.DifferentialObservationV2.ContextControls
open Solidity Solidity.Tools.Upstream

-- df2-state-relation/1.0.0 §0.2. The legacy route is pinned: `replay` is `replayWith`
-- at the exact pre-profile sender literal, so `#upstream_batch` output is unchanged.
example (C : Contract) (rows : List Frontend.ImportRow) (data : Lean.Json) :
    replay C rows data = replayWith legacySender C rows data := replay_eq_replayWith C rows data
example (a : Nat) : (replayTx legacySender a).msgSender =
    PrimTy.ofIntD .uint 103164821458651970696730694074090566015747358738 := rfl
-- The profile sender is the reference caller 0x12 repeated 20 times (computed independently).
example : referenceSender = 103164821458651970696730694074090566093359944210 := rfl
example : (replayTx referenceSender 0).msgSender.1 =
    103164821458651970696730694074090566093359944210 := by decide
-- The two routes really differ in the sender and in nothing else of the transaction.
example : (replayTx referenceSender 0).msgSender.1 ≠ (replayTx legacySender 0).msgSender.1 := by
  decide
example (a : Nat) : (replayTx referenceSender a).selfAddress = (replayTx legacySender a).selfAddress ∧
    (replayTx referenceSender a).msgValue = (replayTx legacySender a).msgValue ∧
    (replayTx referenceSender a).timestamp = (replayTx legacySender a).timestamp ∧
    (replayTx referenceSender a).ext = (replayTx legacySender a).ext := ⟨rfl, rfl, rfl, rfl⟩
example : referenceProfile = "df2-context/reference-1" := rfl

end Solidity.Examples.DifferentialObservationV2.ContextControls

/-! Layout controls: hand-built contracts whose expected slots and offsets follow
solc's packing rules (the opt-in real test in `state-observation.test.mjs`
compares imported contracts with solc's `storageLayout`). -/
namespace Solidity.Examples.DifferentialObservationV2.LayoutControls

open Solidity.Tools.DifferentialObservationV2.Layout

/-- `uint8 a; uint16 b; bool c; address d; uint256 e; int8 g; uint8[] xs;
uint8[3] fx; mapping(uint8 => uint16) m; int16 last;` -/
def packedC : Contract :=
  { vars := [("a", .prim .uint), ("b", .prim .uint), ("c", .prim .bool), ("d", .prim .uint),
      ("e", .prim .uint), ("g", .prim .int), ("xs", .ref (.array (.prim .uint))),
      ("fx", .ref (.fixed (.prim .uint) 3)), ("m", .ref (.mapping .uint (.prim .uint))),
      ("last", .prim .int)],
    widths := [("a", 8), ("b", 16), ("d#address", 20), ("g", 8), ("xs[]", 8), ("fx[]", 8),
      ("m{}", 8), ("m[]", 16), ("last", 16)] }

#guard (packedLayout packedC).map (·.map fun e => (e.label, e.slot, e.offset, e.bytes)) ==
  some [("a", 0, 0, 1), ("b", 0, 1, 2), ("c", 0, 3, 1), ("d", 0, 4, 20), ("e", 1, 0, 32),
    ("g", 2, 0, 1), ("xs", 3, 0, 32), ("fx", 4, 0, 32), ("m", 5, 0, 32), ("last", 6, 0, 2)]

/- `struct Packed { uint8 a; int16 b; uint c; uint8[] xs; }` (the table's). -/
#guard (memberLayout "Packed").map (·.map fun e => (e.label, e.slot, e.offset, e.bytes)) ==
  some [("a", 0, 0, 1), ("b", 0, 1, 2), ("c", 1, 0, 32), ("xs", 2, 0, 32)]

#guard (memberLayout "S{x:uint8;y:uint;z:bool}").map (·.map fun e => (e.slot, e.offset)) ==
  some [(0, 0), (1, 0), (2, 0)]

/- A word-wide value never packs; `uint16[17]` takes two slots; a struct array
takes its members' slots per element; `bool[40]` takes two. -/
#guard (shape depth [("w[]", 16)] "w" (.ref (.fixed (.prim .uint) 17))).map (·.1) == some (.slots 2)
#guard (shape depth [] "f" (.ref (.fixed (.prim .bool) 40))).map (·.1) == some (.slots 2)
#guard (shape depth [] "ss" (.ref (.fixed (.ref (.struct "S{x:uint8;y:uint;z:bool}")) 2))).map (·.1) ==
  some (.slots 6)

/- An unknown struct, an empty fixed array, a width solc has no type of: no layout. -/
#guard (shape depth [] "u" (.ref (.struct "NoSuchStruct"))).isNone
#guard (shape depth [("v#enum", 1)] "v" (.prim .uint)).map (·.1) == some (.value 1)
-- The type tree carries what a slot total hides: an enum array's one-byte base,
-- a mapping's key and value.
#guard (shape depth [("es[]#enum", 1)] "es" (.ref (.array (.prim .uint)))).map (·.2.compress) ==
  some "{\"base\":{\"bytes\":\"1\",\"encoding\":\"inplace\"},\"bytes\":\"32\",\"encoding\":\"dynamic_array\"}"
#guard ((packedLayout packedC).map (·.map (·.type.compress))).map (·.drop 8 |>.take 1) ==
  some ["{\"bytes\":\"32\",\"encoding\":\"mapping\",\"key\":{\"bytes\":\"1\",\"encoding\":\"inplace\"},\"value\":{\"bytes\":\"2\",\"encoding\":\"inplace\"}}"]
#guard (shape depth [] "z" (.ref (.fixed (.prim .uint) 0))).isNone
#guard (shape depth [("x", 12)] "x" (.prim .uint)).isNone

/- Dynamic `uint16[]` element 17: slot `keccak(p) + 1`, offset 2; a word-wide one
takes its own slot; a three-slot struct element starts at `3·i`. -/
#guard elementLayout (.value 2) 17 == (1, 2)
#guard elementLayout (.value 32) 5 == (5, 0)
#guard elementLayout (.slots 3) 4 == (12, 0)
#guard typeBytes (.slots 3) == 96

end Solidity.Examples.DifferentialObservationV2.LayoutControls

/-! Boundary wire controls (§4): exact bytes of small wires, and the round trip. -/
namespace Solidity.Examples.DifferentialObservationV2.BoundaryWireControls

open Solidity.Tools.DifferentialObservationV2.Codec
open Solidity.Tools.DifferentialObservationV2.Codec.StateWire
open Solidity.Tools.DifferentialObservationV2.Codec.StorageCodec

#guard (encodePrimitive (.int (-5))).compress == "{\"fields\":[\"-5\"],\"tag\":\"int\"}"
#guard (encodePrimitive (.bool true)).compress == "{\"fields\":[true],\"tag\":\"bool\"}"

/-- `uint8 a = 7; mapping(uint => bool) m` with one entry, sender 0x12, one ledger row. -/
def sample : Boundary :=
  ⟨.cons (.prim (.uint 7)) (.cons (.map (.cons (.uint 3) (.prim (.bool true)) .nil) (.prim (.bool false))) .nil),
   [(18, -2)], 0, ⟨18, 0, 0, 0, [(⟨1, "f()", []⟩, .error [0xab])]⟩⟩

#guard (encodeBoundary sample).compress ==
  "{\"fields\":[[{\"fields\":[{\"fields\":[\"7\"],\"tag\":\"uint\"}],\"tag\":\"prim\"}," ++
  "{\"fields\":[[{\"fields\":[{\"fields\":[\"3\"],\"tag\":\"uint\"},{\"fields\":[{\"fields\":[true]," ++
  "\"tag\":\"bool\"}],\"tag\":\"prim\"}],\"tag\":\"entry\"}],{\"fields\":[{\"fields\":[false]," ++
  "\"tag\":\"bool\"}],\"tag\":\"prim\"}],\"tag\":\"map\"}],[{\"fields\":[\"18\",\"-2\"],\"tag\":\"net\"}]," ++
  "\"0\",{\"fields\":[\"18\",\"0\",\"0\",\"0\",[{\"fields\":[{\"fields\":[\"1\",\"f()\",[]],\"tag\":\"key\"}," ++
  "{\"fields\":[\"0xab\"],\"tag\":\"error\"}],\"tag\":\"external\"}]],\"tag\":\"tx\"}],\"tag\":\"boundary\"}"

-- Different values give different wires: a map default, an entry order, a shadow.
#guard (encodeValue (.map .nil (.prim (.bool false)))).compress !=
  (encodeValue (.map .nil (.prim (.bool true)))).compress
#guard (encodeValue (.array 1 (.cons (.prim (.uint 1)) .nil) .nil)).compress !=
  (encodeValue (.array 1 (.cons (.prim (.uint 1)) .nil) (.cons (.prim (.uint 0)) .nil))).compress

example : decodeBoundary 2 (encodeBoundary sample) = some sample :=
  decodeBoundary_encode sample 2 (by decide)

/-- Every value constructor, an `int` key, a shadow, and each result kind. -/
def rich : Boundary :=
  ⟨.cons (.struct (.cons (.prim (.int (-1))) .nil))
    (.cons (.fixed (.cons (.prim (.uint 0)) (.cons (.prim (.uint 2)) .nil)))
    (.cons (.array 1 (.cons (.prim (.bool true)) .nil) (.cons (.prim (.bool true)) .nil))
    (.cons (.map (.cons (.int (-3)) (.struct .nil) .nil) (.struct .nil)) .nil))),
   [], 5, ⟨1, 2, 0, 3, [(⟨4, "g(uint8)", [.uint 9]⟩, .ok [1, 2]),
     (⟨4, "h()", []⟩, .panic 17), (⟨4, "\"q\"", []⟩, .other [])]⟩⟩

#guard (encodeBoundary rich).compress ==
  "{\"fields\":[[{\"fields\":[[{\"fields\":[{\"fields\":[\"-1\"],\"tag\":\"int\"}],\"tag\":\"prim\"}]],\"tag\":" ++
  "\"struct\"},{\"fields\":[[{\"fields\":[{\"fields\":[\"0\"],\"tag\":\"uint\"}],\"tag\":\"prim\"},{\"fields\":" ++
  "[{\"fields\":[\"2\"],\"tag\":\"uint\"}],\"tag\":\"prim\"}]],\"tag\":\"fixed\"},{\"fields\":[\"1\",[{\"fields\"" ++
  ":[{\"fields\":[true],\"tag\":\"bool\"}],\"tag\":\"prim\"}],[{\"fields\":[{\"fields\":[true],\"tag\":\"boo" ++
  "l\"}],\"tag\":\"prim\"}]],\"tag\":\"array\"},{\"fields\":[[{\"fields\":[{\"fields\":[\"-3\"],\"tag\":\"int\"}" ++
  ",{\"fields\":[[]],\"tag\":\"struct\"}],\"tag\":\"entry\"}],{\"fields\":[[]],\"tag\":\"struct\"}],\"tag\":\"" ++
  "map\"}],[],\"5\",{\"fields\":[\"1\",\"2\",\"0\",\"3\",[{\"fields\":[{\"fields\":[\"4\",\"g(uint8)\",[{\"fields" ++
  "\":[\"9\"],\"tag\":\"uint\"}]],\"tag\":\"key\"},{\"fields\":[[\"1\",\"2\"]],\"tag\":\"ok\"}],\"tag\":\"external\"" ++
  "},{\"fields\":[{\"fields\":[\"4\",\"h()\",[]],\"tag\":\"key\"},{\"fields\":[\"17\"],\"tag\":\"panic\"}],\"tag" ++
  "\":\"external\"},{\"fields\":[{\"fields\":[\"4\",\"\\\"q\\\"\",[]],\"tag\":\"key\"},{\"fields\":[\"0x\"],\"tag\":" ++
  "\"other\"}],\"tag\":\"external\"}]],\"tag\":\"tx\"}],\"tag\":\"boundary\"}"

-- Through text: `compress` then `Json.parse` reorders object trees; reading by key
-- still recovers the boundary (compared by its wire).
#guard ((Lean.Json.parse (encodeBoundary rich).compress).toOption.bind (decodeBoundary 3)).map
  (encodeBoundary · |>.compress) == some (encodeBoundary rich).compress
#guard ((Lean.Json.parse (encodeBoundary sample).compress).toOption.bind (decodeBoundary 2)).map
  (encodeBoundary · |>.compress) == some (encodeBoundary sample).compress
-- Distinct boundaries have distinct wires.
example (a b : Boundary) (h : encodeBoundary a = encodeBoundary b) : a = b :=
  encodeBoundary_injective a b h
-- Fuel below the nesting reads nothing.
#guard ((Lean.Json.parse (encodeBoundary rich).compress).toOption.bind (decodeBoundary 1)).isNone
#guard (decodeBoundary 3 (tagged "boundary" [])).isNone

-- The observer's wire of a deployed state decodes (all defaults: zero words, empty arrays).
#guard ((decodeBoundary 4 (boundarySnap LayoutControls.packedC
  (State.deploy LayoutControls.packedC
    (Solidity.Tools.Upstream.replayTx Solidity.Tools.Upstream.referenceSender 0)))).map
  fun b => (b.tx.msgSender, b.selfBalance)) == some ((Solidity.Tools.Upstream.referenceSender : Int), 0)

-- The observer is opt-in: without one, the replay is the unchanged route.
example (C : Contract) (rows : List Frontend.ImportRow) (data : Lean.Json) :
    Solidity.Tools.Upstream.replayWith Solidity.Tools.Upstream.referenceSender C rows data =
      Solidity.Tools.Upstream.replayCore Solidity.Tools.Upstream.referenceSender C none rows data := rfl

-- R4's immutables wire: an exact pinned string (the JS reader parses the same one), and
-- the parsed text decodes back by key.
private def immutables : List Immutable := [⟨12, "uint8", 7⟩, ⟨15, "int16", -2⟩, ⟨21, "bool", 1⟩]

#guard (encodeImmutables immutables).compress ==
  "[{\"fields\":[\"12\",\"uint8\",\"7\"],\"tag\":\"immutable\"},{\"fields\":[\"15\",\"int16\",\"-2\"],\"tag\":\"immutable\"},{\"fields\":[\"21\",\"bool\",\"1\"],\"tag\":\"immutable\"}]"
#guard ((Lean.Json.parse (encodeImmutables immutables).compress).toOption.bind decodeImmutables) == some immutables
example : decodeImmutables (encodeImmutables immutables) = some immutables := decodeImmutables_encode _

end Solidity.Examples.DifferentialObservationV2.BoundaryWireControls

/-! R7 (a) controls: the read-correspondence premises are jointly satisfiable on a
concrete packed slot, so the theorem is not vacuous. Solidity:
`uint8 a = 7; int16 b = -2; mapping(uint256 => uint8) m;` (slot 0 holds `a` at offset 0
and `b` at offset 1; `m[5]` is absent, at a stand-in slot apart from slot 0, where solc
would use keccak256(pad(5) ‖ pad(1))). -/
namespace Solidity.Examples.DifferentialObservationV2.ReadCorrespondenceControls
open Solidity.Tools.DifferentialObservationV2.ReadCorrespondence

-- solc's bytes: two's complement for `int16 -2`, big-endian for `uint8 7`, and back.
#guard Scalar.enc (.int 2) (-2) == [255, 254] && Scalar.dec (.int 2) [255, 254] == -2
#guard Scalar.enc (.uint 1) 7 == [7] && Scalar.enc .bool 1 == [1]
#guard Scalar.dec (.int 2) [0, 0] == 0 && Scalar.dec (.int 2) [127, 255] == 32767

-- An encoding fills exactly its type's bytes, so an obligation's size is the type's.
example (s : Scalar) (v : Int) : (s.enc v).length = s.bytes := Scalar.enc_length s v

private inductive Path where
  | a | b | m5
  deriving DecidableEq

private def scalar : Path → Scalar
  | .a => .uint 1 | .b => .int 2 | .m5 => .uint 1

-- Cell positions: `a` at 31 (offset 0), `b` at 29-30 (offset 1); `m[5]` in slot 77.
private def place : Path → Nat × Nat
  | .a => (0, 31) | .b => (0, 29) | .m5 => (77, 31)

private def find : Path → Option Int
  | .a => some 7 | .b => some (-2) | .m5 => none

private def world : World := fun s i =>
  if s = 0 then (if i = 31 then 7 else if i = 29 then 255 else if i = 30 then 254 else 0) else 0

private abbrev RLoc := Solidity.Tools.DifferentialObservationV2.ReadCorrespondence.Loc

private def obs : List (RLoc × List Nat) := [((⟨0, 31, 1⟩ : RLoc), [7]), ((⟨0, 29, 2⟩ : RLoc), [255, 254])]

private theorem r1 : R1 world obs := by
  intro o h; simp [obs] at h; rcases h with rfl | rfl <;> decide

private theorem r2 : R2 world obs := by
  intro s i h
  simp only [world] at h
  split at h
  · subst_vars
    split at h
    · exact ⟨((⟨0, 31, 1⟩ : RLoc), [7]), List.Mem.head _, rfl, by dsimp only; omega, by dsimp only; omega⟩
    · split at h
      · exact ⟨((⟨0, 29, 2⟩ : RLoc), [255, 254]), List.Mem.tail _ (List.Mem.head _), rfl, by dsimp only; omega, by dsimp only; omega⟩
      · split at h
        · exact ⟨((⟨0, 29, 2⟩ : RLoc), [255, 254]), List.Mem.tail _ (List.Mem.head _), rfl, by dsimp only; omega, by dsimp only; omega⟩
        · exact absurd rfl h
  · exact absurd rfl h

private theorem separated : KeccakSeparated (scalarPaths scalar place find) obs := by
  intro p hp o ho i _ hc
  match p, hp with
  | .m5, _ =>
    simp only [obs, List.mem_cons, List.mem_nil_iff, or_false] at ho
    rcases ho with rfl | rfl <;> exact absurd hc.1 (by simp [scalarPaths, place])

private theorem enumerated (p : Path) (v : Int) (h : find p = some v) : (scalar p).InRange v ∧
    (((place p).1, (place p).2, (scalar p).bytes), (scalar p).enc v) ∈
      obs.map (fun o => ((o.1.slot, o.1.start, o.1.size), o.2)) := by
  cases p <;> simp only [find, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    exact ⟨by simp [scalar, Scalar.InRange], by decide⟩

/-- The absent key `m[5]` reads as zero from slot 77, and `b` as `-2` from slot 0. -/
example : (scalar .m5).dec (read world ⟨77, 31, 1⟩) = 0 ∧ (scalar .b).dec (read world ⟨0, 29, 2⟩) = -2 :=
  ⟨scalarReadCorrespondence world obs scalar place find r1 r2
      enumerated separated .m5,
   scalarReadCorrespondence world obs scalar place find r1 r2
      enumerated separated .b⟩


/-! The first instantiation fragment: a `uint8` root `a = 7` at slot 0, offset 0, and a
`mapping(uint => uint8)` root at slot 1 holding `m[3] = 9`, against a world holding
exactly those bytes. Every premise is discharged, so the conclusion is not vacuous. -/

private def u (n : Int) (h : PrimTy.uint.inRange n = true := by decide) : PrimTy.uint.Denote := ⟨n, h⟩

-- The placement `packedLayout` uses: `uint8 a; uint16 b;` share slot 0, `a` at cell 31, `b` at 29.
#guard (Solidity.Tools.DifferentialObservationV2.Layout.placeAll
    [("a", .value 1, .null), ("b", .value 2, .null)] 0 0).1.map (fun e => (e.slot, entryStart e)) ==
  [(0, 31), (0, 29)]

example (e : Solidity.Tools.DifferentialObservationV2.Layout.Entry) (h : e.offset + e.bytes ≤ 32) :
    entryStart e + e.bytes ≤ 32 := entryStart_fits e h

-- Every entry `placeAll` places starts a slot or ends within it.
example (ms : List (String × Solidity.Tools.DifferentialObservationV2.Layout.Shape × Lean.Json))
    (e : Solidity.Tools.DifferentialObservationV2.Layout.Entry)
    (h : e ∈ (Solidity.Tools.DifferentialObservationV2.Layout.placeAll ms 0 0).1) :
    e.offset = 0 ∨ e.offset + e.bytes ≤ 32 :=
  placeAll_fits ms 0 0 e h

private def rootA : Root := .value (p := .uint) (.uint 1) (.prim (u 7)) 0 31

private def rootM : Root :=
  .mapping (K := .uint) (p := .uint) (.uint 1) (.map (.cons (u 3) (.prim (u 9)) .nil) (.prim (u 0))) 1

-- A stand-in for keccak256, injective on the 64-byte inputs and clear of slots 0 and 1.
private def toyHash (bs : List Nat) : Nat := 2 + unbe bs

private def slotM (k : PrimTy.uint.Denote) : Nat := toyHash (keyWord k ++ be 32 1)

private theorem slotM_eq (k : PrimTy.uint.Denote) : slotM k = 2 + (k.1.toNat * 256 ^ 32 + 1) := by
  have hk := k.2
  simp only [PrimTy.inRange, decide_eq_true_eq] at hk
  have hm : PrimTy.key k % ((2 ^ 256 : Nat) : Int) = k.1 :=
    Int.emod_eq_of_lt hk.1 (show k.1 < ((2 ^ 256 : Nat) : Int) by omega)
  have hb : k.1.toNat < 256 ^ 32 := by
    have : (256 : Nat) ^ 32 = 2 ^ 256 := by decide
    omega
  simp only [slotM, toyHash, keyWord, unbe_append_all, be_length, hm]
  rw [unbe_be 32 k.1.toNat hb, unbe_be 32 1 (by decide)]

private theorem slotM_ne_zero (k : PrimTy.uint.Denote) : slotM k ≠ 0 := by
  rw [slotM_eq]; omega

private def fragmentWorld : World := fun s i =>
  if s = 0 ∧ i = 31 then 7 else if s = slotM (u 3) ∧ i = 31 then 9 else 0

private abbrev fragmentObs : List (RLoc × List Nat) := obligations toyHash [rootA, rootM]

private theorem fragmentObs_eq : fragmentObs = [((⟨0, 31, 1⟩ : RLoc), [7]), ((⟨slotM (u 3), 31, 1⟩ : RLoc), [9])] := by
  decide +kernel

private theorem fragment_r1 : R1 fragmentWorld fragmentObs := by
  rw [fragmentObs_eq]; intro o h
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl
  · simp [Solidity.Tools.DifferentialObservationV2.ReadCorrespondence.read, fragmentWorld]
  · simp [Solidity.Tools.DifferentialObservationV2.ReadCorrespondence.read, fragmentWorld, slotM_ne_zero]

private theorem fragment_r2 : R2 fragmentWorld fragmentObs := by
  rw [fragmentObs_eq]; intro s i h
  simp only [fragmentWorld] at h
  split at h
  · rename_i c; obtain ⟨rfl, rfl⟩ := c
    exact ⟨((⟨0, 31, 1⟩ : RLoc), [7]), List.mem_cons_self, rfl, Nat.le_refl _, Nat.lt_succ_self _⟩
  · split at h
    · rename_i c
      exact ⟨((⟨slotM (u 3), 31, 1⟩ : RLoc), [9]), List.mem_cons.mpr (.inr (List.mem_singleton.mpr rfl)),
        c.1.symm, by dsimp only; omega, by dsimp only; omega⟩
    · exact absurd rfl h

private theorem fragment_ks : KeccakSeparated (fragmentPaths toyHash [rootA, rootM]) fragmentObs := by
  rw [fragmentObs_eq]
  intro ⟨⟨r, k⟩, hr⟩ hw o ho i _ hc
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl
  · simp [fragmentPaths, scalarPaths, rootA, Root.written] at hw
  · have hk : k ≠ u 3 := by
      rintro rfl
      simp [fragmentPaths, scalarPaths, rootM, Root.written, SMap.toList_cons, SMap.toList_nil,
        Semantics.lookupBy] at hw
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at ho
    simp only [fragmentPaths, scalarPaths, Root.place, rootM, Loc.Covers] at hc
    have hs : toyHash (keyWord k ++ be 32 1) = slotM k := rfl
    rw [hs, slotM_eq] at hc
    rcases ho with rfl | rfl
    · exact absurd hc.1 (by dsimp only; omega)
    · rw [slotM_eq] at hc
      apply hk; apply Subtype.ext
      have := k.2; have h3 : (u 3).1 = 3 := rfl
      simp only [PrimTy.inRange, decide_eq_true_eq] at this
      have := hc.1; simp only [h3] at this ⊢; omega

private theorem fragment_ir : InRanges [rootA, rootM] := by
  intro r hr k v hw
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl
  · simp only [rootA, Root.written, Option.some.injEq] at hw; subst hw
    exact ⟨by decide, by decide⟩
  · simp only [rootM, Root.written, SMap.toList_cons, SMap.toList_nil, Semantics.lookupBy] at hw
    split at hw
    · simp only [Option.map_some, Option.some.injEq] at hw; subst hw
      exact ⟨by decide, by decide⟩
    · simp at hw

private theorem fragment_dz : DefaultsZero [rootA, rootM] := by
  intro r hr k hw
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl
  · simp [rootA, Root.written] at hw
  · simp only [rootM, Root.written, SMap.toList_cons, SMap.toList_nil, Semantics.lookupBy] at hw
    simp only [rootM, Root.find, SVal.find_key, SMap.toList_cons, SMap.toList_nil, Semantics.lookupBy]
    split at hw
    · simp at hw
    · rename_i h; simp only [h, ↓reduceIte]; rfl

/-- R7 for the fragment, discharged: `m[3]` reads 9 from its hashed slot and the absent
`m[5]` reads 0 from its own. -/
example : Scalar.dec (.uint 1) (read fragmentWorld ⟨slotM (u 3), 31, 1⟩) = 9 ∧
    Scalar.dec (.uint 1) (read fragmentWorld ⟨slotM (u 5), 31, 1⟩) = 0 := by
  have h3 := fragmentReadCorrespondence toyHash [rootA, rootM] fragmentWorld fragment_r1 fragment_r2
    fragment_ks fragment_ir fragment_dz ⟨⟨rootM, u 3⟩, by simp⟩
  have h5 := fragmentReadCorrespondence toyHash [rootA, rootM] fragmentWorld fragment_r1 fragment_r2
    fragment_ks fragment_ir fragment_dz ⟨⟨rootM, u 5⟩, by simp⟩
  have e3 : (rootM.find (u 3)).getD 0 = 9 := by decide +kernel
  have e5 : (rootM.find (u 5)).getD 0 = 0 := by decide +kernel
  simp only [rootM, Root.scalar, Root.place] at h3 h5 e3 e5
  rw [e3] at h3; rw [e5] at h5
  exact ⟨h3, h5⟩

/-! The second fragment: the roots of `uint8 a; int16 s; mapping(uint8 => uint16) m;
uint8[] xs;` holding `a = 7`, `s = -2`, `m[3] = 9`, from its storage and `packedLayout`
(`xs`, an array, is left out). -/

private def fragC : Contract :=
  { vars := [("a", .prim .uint), ("s", .prim .int), ("m", .ref (.mapping .uint (.prim .uint))),
      ("xs", .ref (.array (.prim .uint)))],
    widths := [("a", 8), ("s", 16), ("m{}", 8), ("m[]", 16), ("xs[]", 8)] }

private def fragStorage : Storage fragC :=
  .cons (.prim (u 7)) (.cons (.prim (p := .int) ⟨-2, by decide⟩)
    (.cons (.map (.cons (u 3) (.prim (u 9)) .nil) (.prim (u 0))) (.cons (.array .nil .nil (by decide)) .nil)))

private def describe : Root → Scalar × Nat × Nat
  | .value s _ slot start => (s, slot, start)
  | .mapping s _ slot => (s, slot, 32)

-- `a` at cell 31 and `s` at cells 29-30 of slot 0; `m` at slot 1 with `uint16` values.
#guard (contractRoots fragC fragStorage).map describe == [(.uint 1, 0, 31), (.int 2, 0, 29), (.uint 2, 1, 32)]

-- A `bytes4`-keyed mapping is left out: its key hashes left-aligned, not as a number.
#guard (rootOf [("k{}#bytes", 4)] [⟨"k", 3, 0, 32, .null⟩] "k" (.ref (.mapping .uint (.prim .uint)))
  (.map .nil (.prim (u 0)))).isNone

#guard obligations toyHash (contractRoots fragC fragStorage) ==
  [((⟨0, 31, 1⟩ : RLoc), [7]), ((⟨0, 29, 2⟩ : RLoc), [255, 254]),
   ((⟨toyHash (keyWord (K := .uint) (u 3) ++ be 32 1), 30, 2⟩ : RLoc), [0, 9])]

-- Widths give the scalar: an address 20 bytes, an enum one, a missing row a word; a
-- `bytesN` is not a number.
#guard [scalarOf [("d#address", 20)] "d" .uint, scalarOf [("e#enum", 1)] "e" .uint,
  scalarOf [] "w" .int, scalarOf [("b#bytes", 4)] "b" .uint] ==
  [some (.uint 20), some (.uint 1), some (.int 32), none]

example (w : List (Name × Nat)) (path : String) (p : PrimTy) (s : Scalar) (h : scalarOf w path p = some s) :
    Solidity.Tools.DifferentialObservationV2.Layout.valueBytes w path p = some s.bytes :=
  scalarOf_bytes w path p s h

-- An entry that does not hold the scalar's bytes leaves the root out.
#guard (rootOf [("a", 8)] [⟨"a", 0, 0, 2, .null⟩] "a" (.prim .uint) (.prim (u 7))).isNone
#guard (rootOf [("a", 8)] [⟨"a", 0, 32, 1, .null⟩] "a" (.prim .uint) (.prim (u 7))).isNone

-- `bool c; address d; uint8-backed enum e;` keep their roots: 1, 20 and 1 bytes in slot 0.
private def scalarsC : Contract :=
  { vars := [("c", .prim .bool), ("d", .prim .uint), ("e", .prim .uint)],
    widths := [("d#address", 20), ("e#enum", 1)] }

#guard (contractRoots scalarsC (.cons (.prim true) (.cons (.prim (u 5)) (.cons (.prim (u 2)) .nil)))).map describe ==
  [(.bool, 0, 31), (.uint 20, 0, 11), (.uint 1, 0, 10)]

/-- On `packedLayout`'s own entries the slot check keeps every persistent value member
with a scalar form. -/
example (C : Contract) (es : List Solidity.Tools.DifferentialObservationV2.Layout.Entry)
    (hes : Solidity.Tools.DifferentialObservationV2.Layout.packedLayout C = some es) (x : Name) (p : PrimTy)
    (v : SVal (.prim p)) (s : Scalar)
    (hx : Semantics.lookupBy x (C.vars.filter fun (v : Name × Ty) => !C.transientRoots.contains v.1) =
      some (.prim p))
    (hs : scalarOf C.widths x p = some s) : (rootOf C.widths es x (.prim p) v).isSome :=
  rootOf_prim_isSome C es hes x p v s hx hs

-- `uint8 z; Packed p;` with `struct Packed { uint8 a; int16 b; uint c; uint8[] xs; }`: the
-- struct starts slot 1, its value members are roots there by `memberLayout` (`xs`, an
-- array, is left out).
private def structC : Contract :=
  { vars := [("z", .prim .uint), ("p", .ref (.struct "Packed"))], widths := [("z", 8)] }

private def structSt : Storage structC :=
  .cons (.prim (u 1)) (.cons (.struct (.cons (.prim (u 7)) (.cons (.prim (p := .int) ⟨-2, by decide⟩)
    (.cons (.prim (u 9)) (.cons (.array .nil .nil (by decide)) .nil))))) .nil)

#guard (contractRoots structC structSt).map describe ==
  [(.uint 1, 0, 31), (.uint 1, 1, 31), (.int 2, 1, 29), (.uint 32, 2, 0)]

#guard obligations toyHash (contractRoots structC structSt) ==
  [((⟨0, 31, 1⟩ : RLoc), [1]), ((⟨1, 31, 1⟩ : RLoc), [7]), ((⟨1, 29, 2⟩ : RLoc), [255, 254]),
   ((⟨2, 0, 32⟩ : RLoc), (List.range 31).map (fun _ => 0) ++ [9])]

-- A mapping member hashes with its struct's slot, and a nested struct's members shift
-- twice: `uint n0; W w; WithSub ws;` with `struct W { mapping(uint => uint) k; uint n; }`
-- and `struct WithSub { uint a; Sub sub; }`, `struct Sub { uint x; uint y; }`.
private def nestC : Contract :=
  { vars := [("n0", .prim .uint), ("w", .ref (.struct "W{k:mapping(uint=>uint);n:uint}")),
      ("ws", .ref (.struct "WithSub"))] }

private def nestSt : Storage nestC :=
  .cons (.prim (u 1))
    (.cons (.struct (.cons (.map (.cons (u 3) (.prim (u 9)) .nil) (.prim (u 0))) (.cons (.prim (u 4)) .nil)))
    (.cons (.struct (.cons (.prim (u 5)) (.cons (.struct (.cons (.prim (u 6)) (.cons (.prim (u 7)) .nil))) .nil)))
    .nil))

-- `n0` slot 0; `w.k` slot 1 (a mapping), `w.n` slot 2; `ws.a` slot 3, `ws.sub.x` 4, `ws.sub.y` 5.
#guard (contractRoots nestC nestSt).map describe ==
  [(.uint 32, 0, 0), (.uint 32, 1, 32), (.uint 32, 2, 0), (.uint 32, 3, 0), (.uint 32, 4, 0), (.uint 32, 5, 0)]

-- `w.k[3]` sits at `hash (3 ‖ 1)`: the struct's slot 1, not the member's relative slot 0.
#guard (obligations toyHash (contractRoots nestC nestSt)).map (·.1) ==
  [(⟨0, 0, 32⟩ : RLoc), ⟨toyHash (keyWord (K := .uint) (u 3) ++ be 32 1), 0, 32⟩, ⟨2, 0, 32⟩, ⟨3, 0, 32⟩,
   ⟨4, 0, 32⟩, ⟨5, 0, 32⟩]

-- Fixed arrays of values: `uint8[3] fx; uint16[3] w; int8[2] g;` pack their elements from
-- their own slots: `fx` at cells 31, 30, 29 of slot 0; `w` at 30, 28, 26 of slot 1;
-- `g` at 31, 30 of slot 2 (-1 as [255]).
private def fixedC : Contract :=
  { vars := [("fx", .ref (.fixed (.prim .uint) 3)), ("w", .ref (.fixed (.prim .uint) 3)),
      ("g", .ref (.fixed (.prim .int) 2))],
    widths := [("fx[]", 8), ("w[]", 16), ("g[]", 8)] }

private def fixedSt : Storage fixedC :=
  .cons (.fixed (.cons (.prim (u 1)) (.cons (.prim (u 2)) (.cons (.prim (u 3)) .nil))))
    (.cons (.fixed (.cons (.prim (u 4)) (.cons (.prim (u 5)) (.cons (.prim (u 6)) .nil))))
    (.cons (.fixed (.cons (.prim (p := .int) ⟨-1, by decide⟩) (.cons (.prim (p := .int) ⟨2, by decide⟩) .nil)))
    .nil))

#guard (contractRoots fixedC fixedSt).map describe ==
  [(.uint 1, 0, 31), (.uint 1, 0, 30), (.uint 1, 0, 29), (.uint 2, 1, 30), (.uint 2, 1, 28), (.uint 2, 1, 26),
   (.int 1, 2, 31), (.int 1, 2, 30)]

#guard (obligations toyHash (contractRoots fixedC fixedSt)).map (·.2) ==
  [[1], [2], [3], [0, 4], [0, 5], [0, 6], [255], [2]]

-- The layout's own element rule agrees: `elementLayout` puts `uint16` element 2 at
-- slot 0, offset 4 (cell 26 above).
#guard Solidity.Tools.DifferentialObservationV2.Layout.elementLayout (.value 2) 2 == (0, 4)

-- Elements wrap to the next slot: `uint128[3] h;` puts two per slot (cells 16, 0, then 16
-- of the next); `uint24[1] t;` leaves bytes unused (10 per slot) and starts at cell 29.
private def wrapC : Contract :=
  { vars := [("h", .ref (.fixed (.prim .uint) 3)), ("t", .ref (.fixed (.prim .uint) 1))],
    widths := [("h[]", 128), ("t[]", 24)] }

private def wrapSt : Storage wrapC :=
  .cons (.fixed (.cons (.prim (u 1)) (.cons (.prim (u 2)) (.cons (.prim (u 3)) .nil))))
    (.cons (.fixed (.cons (.prim (u 4)) .nil)) .nil)

#guard (contractRoots wrapC wrapSt).map describe ==
  [(.uint 16, 0, 16), (.uint 16, 0, 0), (.uint 16, 1, 16), (.uint 3, 2, 29)]

/-- Every root of a contract's storage lies within one slot. -/
example (C : Contract) (st : Storage C) (r : Root) (h : r ∈ contractRoots C st) : r.Fits :=
  contractRoots_fits C st r h

-- Without width rows every value is word-wide: `uint256`, `int256`, `bool`.
private def wordC : Contract :=
  { vars := [("x", .prim .uint), ("y", .prim .int), ("b", .prim .bool)], widths := [] }

private def wordSt : Storage wordC :=
  .cons (.prim (u 7)) (.cons (.prim (p := .int) ⟨-2, by decide⟩) (.cons (.prim false) .nil))

#guard (contractRoots wordC wordSt).map (fun r => (describe r).1) ==
  [wordScalar .uint, wordScalar .int, wordScalar .bool]

/-- The contract's roots are word-wide, so `InRanges` holds for them outright. -/
example : InRanges (contractRoots wordC wordSt) :=
  inRanges_of_word _ (by
    rw [show contractRoots wordC wordSt =
      [.value (wordScalar .uint) (.prim (u 7)) 0 0, .value (p := .int) (wordScalar .int) (.prim ⟨-2, by decide⟩) 1 0,
       .value (p := .bool) (wordScalar .bool) (.prim false) 2 31] from rfl]
    intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> rfl)

/-- An address root (20 bytes) is not word-wide: `InRanges` stays a premise for it. -/
example : ¬ (Root.value (p := .uint) (.uint 20) (.prim (u 5)) 0 11).Word := by
  simp [Root.Word, wordScalar, numScalar]

/-- Word-wide roots discharge `InRanges` from their types: here an `int256` holding -2
and a `mapping(uint => int)` root. -/
example : InRanges [Root.value (p := .int) (wordScalar .int) (.prim ⟨-2, by decide⟩) 1 0,
    Root.mapping (K := .uint) (p := .int) (wordScalar .int)
      (.map (.cons (u 3) (.prim ⟨-5, by decide⟩) .nil) (.prim ⟨0, by decide⟩)) 2] :=
  inRanges_of_word _ (by
    intro r hr
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
    rcases hr with rfl | rfl <;> rfl)

/-! Canonical storage discharges `DefaultsZero`: every mapping default is its type's. -/

private theorem rootOf_dflt (w : List (Name × Nat)) (es : List Solidity.Tools.DifferentialObservationV2.Layout.Entry)
    (x : Name) : (T : Ty) → (v : SVal T) → v.Canon → ∀ r ∈ rootOf w es x T v, r.DfltDefault
  | .prim p, v, _, r, h => by
    simp only [rootOf, Option.mem_def, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨e, -, s, -, h⟩ := h
    split at h
    · simp only [pure, Option.some.injEq] at h; subst h; trivial
    · cases h
  | .ref (.mapping K (.prim p)), v, hv, r, h => by
    simp only [rootOf, Option.mem_def, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨e, -, _, -, s, -, h⟩ := h
    simp only [pure, Option.some.injEq] at h; subst h
    cases v with
    | map m d =>
      simp only [SVal.Canon, SVal.All_map] at hv
      exact hv.1.2
  | .ref (.mapping _ (.ref _)), _, _, _, h => by simp [rootOf] at h
  | .ref (.array _), _, _, _, h => by simp [rootOf] at h
  | .ref (.fixed _ _), _, _, _, h => by simp [rootOf] at h
  | .ref (.struct _), _, _, _, h => by simp [rootOf] at h

private theorem shift_dflt (b : Nat) (r : Root) (h : r.DfltDefault) : (r.shift b).DfltDefault := by
  cases r with
  | value => trivial
  | mapping s v slot => cases v; exact h

private theorem elemRoots_dflt {p : PrimTy} (s : Scalar) (slot : Nat) :
    ∀ (i : Nat) (ys : List (SVal (.prim p))), ∀ r ∈ elemRoots s slot i ys, r.DfltDefault
  | _, [], r, h => by simp [elemRoots] at h
  | i, y :: ys, r, h => by
    simp only [elemRoots, List.mem_cons] at h
    rcases h with rfl | h
    · trivial
    · exact elemRoots_dflt s slot (i + 1) ys r h

mutual
private theorem rootsOfVal_dflt (w : List (Name × Nat)) (es : List Solidity.Tools.DifferentialObservationV2.Layout.Entry)
    (x : Name) : (T : Ty) → (v : SVal T) → v.Canon → ∀ r ∈ rootsOfVal w es x T v, r.DfltDefault
  | _, @SVal.struct s fs, hv, r, h => by
    simp only [rootsOfVal] at h
    rw [SVal.Canon, SVal.All_struct] at hv
    split at h
    · rename_i e ms _ _
      obtain ⟨r', h', rfl⟩ := List.mem_map.mp h
      exact shift_dflt _ _ (rootsOfFields_dflt _ ms fs hv r' h')
    · simp at h
  | _, .prim v, hv, r, h => rootOf_dflt w es x _ _ hv r (by simpa [rootsOfVal] using h)
  | _, .array e sh hn, hv, r, h => rootOf_dflt w es x _ _ hv r (by simpa [rootsOfVal] using h)
  | _, @SVal.fixed (.prim p) _ xs, _, r, h => by
    simp only [rootsOfVal] at h
    split at h
    · rename_i e s _ _
      exact elemRoots_dflt s e.slot 0 xs.toList r h
    · simp at h
  | _, @SVal.fixed (.ref _) _ e, hv, r, h => rootOf_dflt w es x _ _ hv r (by simpa [rootsOfVal] using h)
  | _, .map m d, hv, r, h => rootOf_dflt w es x _ _ hv r (by simpa [rootsOfVal] using h)

private theorem rootsOfFields_dflt (w : List (Name × Nat)) (es : List Solidity.Tools.DifferentialObservationV2.Layout.Entry) :
    {fs : List (Name × Ty)} → (x : SFields fs) → x.All canonH → ∀ r ∈ rootsOfFields w es x, r.DfltDefault
  | _, .nil, _, r, h => by simp [rootsOfFields] at h
  | _, @SFields.cons y T _ v rest, hx, r, h => by
    rw [SFields.All_cons] at hx
    simp only [rootsOfFields, List.mem_append] at h
    rcases h with h | h
    · exact rootsOfVal_dflt w es y T v hx.1 r h
    · exact rootsOfFields_dflt w es rest hx.2 r h
end

/-- On canonical storage (a run invariant, `canonInv`; every reachable storage is, by
`reachable_canon`), a contract's fragment roots
satisfy `DefaultsZero`. -/
theorem contractRoots_defaultsZero (C : Contract) (st : Storage C) (h : st.Canon) :
    DefaultsZero (contractRoots C st) := by
  apply defaultsZero_of_dflt
  unfold contractRoots
  split
  · exact rootsOfFields_dflt _ _ st h
  · simp

/-- Every storage a run of `fragC` reaches satisfies `DefaultsZero`, the initial one included. -/
example (st : Storage fragC) (h : Reachable fragC st) : DefaultsZero (contractRoots fragC st) :=
  contractRoots_defaultsZero fragC st (reachable_canon h)

example : DefaultsZero (contractRoots fragC (Storage.init fragC)) :=
  contractRoots_defaultsZero fragC _ Storage.init_canon

/-- The premise is not vacuous: a mapping whose default is 1 fails `DefaultsZero`. -/
example : ¬ DefaultsZero [Root.mapping (K := .uint) (p := .uint) (.uint 1) (.map .nil (.prim (u 1))) 1] :=
  fun h => by
    have := h _ List.mem_cons_self (u 0) (by simp [Root.written, SMap.toList_nil, Semantics.lookupBy])
    simp [Root.find, SVal.find_key, SMap.toList_nil, Semantics.lookupBy, SVal.find_nil, primInt,
      PrimTy.key, u] at this

-- A top-level `uint8[] xs` at slot 0 holding [1, 2] with a shadow [3] past the end: its
-- length 2 at slot 0, its elements packed from `hash (0)` at cells 31, 30 and 29. (A
-- nonzero shadow is not tight storage; it shows the shadow slot gets a root.)
private def dynC : Contract :=
  { vars := [("xs", .ref (.array (.prim .uint)))], widths := [("xs[]", 8)] }

private def dynSt : Storage dynC :=
  .cons (.array (.cons (.prim (u 1)) (.cons (.prim (u 2)) .nil)) (.cons (.prim (u 3)) .nil) (by decide)) .nil

#guard (contractDynRoots toyHash dynC dynSt).map describe ==
  [(.uint 32, 0, 0), (.uint 1, toyHash (be 32 0), 31), (.uint 1, toyHash (be 32 0), 30),
   (.uint 1, toyHash (be 32 0), 29)]

#guard (obligations toyHash (contractDynRoots toyHash dynC dynSt)).map (·.2) ==
  [(List.range 31).map (fun _ => 0) ++ [2], [1], [2], [3]]

-- `contractRoots` leaves the dynamic array out; the two lists together cover it.
#guard (contractRoots dynC dynSt).isEmpty

/-- R7 for a contract's value, mapping, struct, fixed-array and top-level dynamic-array
roots together. -/
example (C : Contract) (st : Storage C) (H : List Nat → Nat) (W : World)
    (r1 : R1 W (obligations H (contractRoots C st ++ contractDynRoots H C st)))
    (r2 : R2 W (obligations H (contractRoots C st ++ contractDynRoots H C st)))
    (ks : KeccakSeparated (fragmentPaths H (contractRoots C st ++ contractDynRoots H C st))
      (obligations H (contractRoots C st ++ contractDynRoots H C st)))
    (ir : InRanges (contractRoots C st ++ contractDynRoots H C st)) (hc : st.Canon)
    (p : FPath (contractRoots C st ++ contractDynRoots H C st)) :
    p.1.1.scalar.dec (read W ⟨(p.1.1.place H p.1.2).1, (p.1.1.place H p.1.2).2, p.1.1.scalar.bytes⟩) =
      (p.1.1.find p.1.2).getD 0 := by
  refine fragmentReadCorrespondence H _ W r1 r2 ks ir ?_ p
  have hA : ∀ r ∈ contractRoots C st, r.DfltDefault := by
    unfold contractRoots; split
    · exact rootsOfFields_dflt _ _ st hc
    · simp
  apply defaultsZero_of_dflt
  intro r hr
  rcases List.mem_append.mp hr with hr | hr
  · exact hA r hr
  · exact contractDynRoots_dflt H C st r hr

example (H : List Nat → Nat) (C : Contract) (st : Storage C) (r : Root) (h : r ∈ contractDynRoots H C st) :
    r.Fits := contractDynRoots_fits H C st r h

-- `fx`'s data (uint8 at slot 0, as in `fixedSt`): `.atF 1` reads 2, and every element root
-- over this data is such a read (by agreement of data; `contractRoots_member` and `rootsOfVal_fixed_read` below
-- state the member link).
example : (SVal.fixed (.cons (.prim (u 1)) (.cons (.prim (u 2)) (.cons (.prim (u 3)) .nil)))).find
    (.atF (u 1) .nil) = some (.prim (u 2)) :=
  fixed_find_elem _ 1 _ (by simp [SVec.toList]) _

example (r : Root) (h : r ∈ elemRoots (.uint 1) 0 0
    (SVec.toList (.cons (.prim (u 1)) (.cons (.prim (u 2)) (.cons (.prim (u 3)) .nil))))) :
    ∃ (j : Nat) (hj : PrimTy.uint.inRange (j : Int) = true) (y : SVal (.prim .uint)),
      (SVal.fixed (.cons (.prim (u 1)) (.cons (.prim (u 2)) (.cons (.prim (u 3)) .nil)))).find
        (.atF ⟨(j : Int), hj⟩ .nil) = some y ∧
      r = .value (.uint 1) y (0 + j / (32 / 1)) (32 - j % (32 / 1) * 1 - 1) :=
  fixed_roots_read _ _ _ (by decide) r h

-- `dynSt`'s data (live [1, 2], shadow [3]): `SVal.find` at `.at 2` reads the shadow slot, 3
-- (Solidity's `xs[2]` would revert, since the length is 2).
example : (SVal.array (.cons (.prim (u 1)) (.cons (.prim (u 2)) .nil)) (.cons (.prim (u 3)) .nil)
    (by decide)).find (.at (u 2) .nil) = some (.prim (u 3)) :=
  array_find_elem _ _ _ 2 _ (by simp [SVec.toList, SList.toList]) _

-- A separate array (live [1], shadow [3]) at a free slot: every element root is a `.at` read.
example (s : Scalar) (slot : Nat) (r : Root)
    (h : r ∈ elemRoots s slot 0 ((SVec.cons (.prim (u 1)) .nil).toList ++ (SList.cons (.prim (u 3)) .nil).toList)) :
    ∃ (j : Nat) (hj : PrimTy.uint.inRange (j : Int) = true) (y : SVal (.prim .uint)),
      (SVal.array (.cons (.prim (u 1)) .nil) (.cons (.prim (u 3)) .nil) (by decide)).find
        (.at ⟨(j : Int), hj⟩ .nil) = some y ∧
      r = .value s y (slot + j / (32 / s.bytes)) (32 - j % (32 / s.bytes) * s.bytes - s.bytes) :=
  array_roots_read s slot _ _ _ (by simp [SList.toList]) r h

-- Every root of `dynSt` is a `DynMember` (a `dynRoots` root of a member holding an array).
example (r : Root) (h : r ∈ contractDynRoots toyHash dynC dynSt) :
    DynMember toyHash dynC.widths
      ((Solidity.Tools.DifferentialObservationV2.Layout.packedLayout dynC).getD []) dynSt r := by
  obtain ⟨x, p, n, xs, sh, hn, hx, hg, es, e, s, hes, he, hs, hr⟩ :=
    contractDynRoots_member toyHash dynC dynSt r h
  rw [hes]
  exact ⟨x, p, n, xs, sh, hn, hx, hg, e, s, he, hs, hr⟩

-- Every root of `fixedSt` is a `FieldMember`: one of `rootsOfVal`'s roots at a member's value.
example (r : Root) (h : r ∈ contractRoots fixedC fixedSt) :
    ∃ es, Solidity.Tools.DifferentialObservationV2.Layout.packedLayout fixedC = some es ∧
      FieldMember fixedC.widths es fixedSt r :=
  contractRoots_member fixedC fixedSt r h

-- `fx`'s value: under any layout `es`, its roots are `.atF` reads of it.
example (es : List Solidity.Tools.DifferentialObservationV2.Layout.Entry) (r : Root)
    (h : r ∈ rootsOfVal fixedC.widths es "fx" _
      (SVal.fixed (.cons (.prim (u 1)) (.cons (.prim (u 2)) (.cons (.prim (u 3)) .nil))))) :
    ∃ e s, es.find? (·.label == "fx") = some e ∧ scalarOf fixedC.widths ("fx" ++ "[]") .uint = some s ∧
      ∃ (j : Nat) (hj : PrimTy.uint.inRange (j : Int) = true) (y : SVal (.prim .uint)),
        (SVal.fixed (.cons (.prim (u 1)) (.cons (.prim (u 2)) (.cons (.prim (u 3)) .nil)))).find
          (.atF ⟨(j : Int), hj⟩ .nil) = some y ∧
        r = .value s y (e.slot + j / (32 / s.bytes)) (32 - j % (32 / s.bytes) * s.bytes - s.bytes) :=
  rootsOfVal_fixed_read _ _ _ _ (by decide) r h

-- `wordSt`'s `x` (7): under any layout `es`, its root holds 7 at `x`'s entry's slot.
example (es : List Solidity.Tools.DifferentialObservationV2.Layout.Entry) (r : Root)
    (h : r ∈ rootsOfVal wordC.widths es "x" (.prim .uint) (.prim (u 7))) :
    ∃ e s, es.find? (·.label == "x") = some e ∧ scalarOf wordC.widths "x" .uint = some s ∧
      r = .value s (.prim (u 7)) e.slot (entryStart e) :=
  rootsOfVal_prim _ _ _ _ r h

-- A root of a `Packed` struct value is a member's root, shifted to the struct's slot, at the
-- value `SVal.find` reads at that member's `.field` (any layout `es`).
example (es : List Solidity.Tools.DifferentialObservationV2.Layout.Entry)
    (fs : SFields (Semantics.structDef "Packed")) (r : Root)
    (h : r ∈ rootsOfVal structC.widths es "p" _ (SVal.struct fs)) :
    ∃ e ms r', es.find? (·.label == "p") = some e ∧
      Solidity.Tools.DifferentialObservationV2.Layout.memberLayout "Packed" = some ms ∧
      r = r'.shift e.slot ∧
      ∃ (f : Name) (T : Ty) (hf : Semantics.lookupBy f (Semantics.structDef "Packed") = some T)
        (v : SVal T), (SVal.struct fs).find (.field hf .nil) = some v ∧
        r' ∈ rootsOfVal (Semantics.structWidths "Packed") ms f T v :=
  rootsOfVal_struct_member _ _ _ fs r h

-- `fragC`'s `m` (uint8 keys, uint16 values): under any layout `es`, its root is `m` itself at
-- its entry's slot, with the `uint16` scalar.
example (es : List Solidity.Tools.DifferentialObservationV2.Layout.Entry)
    (v : SVal (.ref (.mapping .uint (.prim .uint)))) (r : Root)
    (h : r ∈ rootsOfVal fragC.widths es "m" _ v) :
    ∃ e, es.find? (·.label == "m") = some e ∧ r = .mapping (.uint 2) v e.slot := by
  obtain ⟨e, s, he, _, hs, rfl⟩ := rootsOfVal_mapping _ _ _ v r h
  have : s = .uint 2 := by
    simp [fragC, scalarOf, Semantics.lookupBy] at hs; exact hs.symm
  exact ⟨e, he, by rw [this]⟩

private theorem lookupBy_mem' {f : Name} {T : Ty} :
    ∀ {l : List (Name × Ty)}, Semantics.lookupBy f l = some T → (f, T) ∈ l
  | [], h => by simp [Semantics.lookupBy] at h
  | (g, U) :: l, h => by
    simp only [Semantics.lookupBy] at h
    split at h
    · subst_vars; simp_all
    · exact List.mem_cons_of_mem _ (lookupBy_mem' h)

/-- Every root of a contract's fragment carries the value `SVal.find` reads in some root
variable at some path (values only, not places), for a contract whose fixed arrays fit
(`FixedFits`, `Typing/Fits.lean`). -/
theorem contractRoots_read_of_fixedFits (C : Contract) (hC : FixedFits C) (st : Storage C)
    (r : Root) (h : r ∈ contractRoots C st) :
    ∃ (f : Name) (T : Ty) (hf : Semantics.lookupBy f C.vars = some T),
      ReadIn (SFields.get st hf) r :=
  contractRoots_read C st (fun f T hf => hC (f, T) (lookupBy_mem' hf)) r h

private theorem fixedC_bounded (f : Name) (T : Ty)
    (hf : Semantics.lookupBy f fixedC.vars = some T) : FixedBounded T := by
  intro E n q
  simp only [fixedC, Semantics.lookupBy] at hf
  split at hf
  · cases hf; cases q with
    | nil => decide
    | atF _ q => cases q
  split at hf
  · cases hf; cases q with
    | nil => decide
    | atF _ q => cases q
  split at hf
  · cases hf; cases q with
    | nil => decide
    | atF _ q => cases q
  simp at hf

-- `fixedC` fits (`fx`, `w`, `g` hold 3, 3 and 2 elements), so every root of `fixedSt` carries
-- the value of a read of one of its members (values only).
example (r : Root) (h : r ∈ contractRoots fixedC fixedSt) :
    ∃ (f : Name) (T : Ty) (hf : Semantics.lookupBy f fixedC.vars = some T),
      ReadIn (SFields.get fixedSt hf) r :=
  contractRoots_read fixedC fixedSt fixedC_bounded r h

-- `uint8 z; Packed p;` with `p.xs = [5]`: the array inside the struct gets its length word
-- at the struct's slot plus `xs`'s, and its element from `hash` of that absolute slot.
private def deepSt : Storage structC :=
  .cons (.prim (u 1)) (.cons (.struct (.cons (.prim (u 7)) (.cons (.prim (p := .int) ⟨-2, by decide⟩)
    (.cons (.prim (u 9)) (.cons (.array (.cons (.prim (u 5)) .nil) .nil (by decide)) .nil))))) .nil)

-- `p` at slot 1 puts `xs` (member slot 2) at slot 3; `toyHash (be 32 3)` is 5.
#guard (deepDynRoots toyHash structC deepSt).map describe ==
  [(.uint 32, 3, 0), (.uint 1, 5, 31)]

-- On top-level arrays it gives `contractDynRoots`'s roots.
#guard (deepDynRoots toyHash dynC dynSt).map describe ==
  (contractDynRoots toyHash dynC dynSt).map describe
#guard toyHash (be 32 3) == 5

-- The top-level `contractDynRoots` leaves the struct's array out.
#guard (contractDynRoots toyHash structC deepSt).isEmpty

example : ∀ r ∈ deepDynRoots toyHash structC deepSt, r.Fits := deepDynRoots_fits _ _ _

-- Each root of `deepSt`'s `p.xs` is a `dynRoots` root of an array read in a root variable.
example (r : Root) (h : r ∈ deepDynRoots toyHash structC deepSt) :
    ∃ (f : Name) (T : Ty) (hf : Semantics.lookupBy f structC.vars = some T),
      DynIn toyHash (SFields.get deepSt hf) r :=
  deepDynRoots_read _ _ _ r h
example : DefaultsZero (deepDynRoots toyHash structC structSt) :=
  defaultsZero_of_dflt _ (deepDynRoots_dflt _ _ _)

/-- On bounded storage (every reachable storage, `reachable_bnd`), every root of
`deepDynRoots`, inside structs too, is the length word or a `.at` read of a dynamic value
array that `SVal.find` reads in some root variable at some path, at some `slot` and
scalar `s` not tied here to the layout. -/
theorem deepDynRoots_read_of_bnd (H : List Nat → Nat) (C : Contract) (st : Storage C)
    (hb : st.Bnd) (r : Root) (h : r ∈ deepDynRoots H C st) :
    ∃ (f : Name) (T : Ty) (hf : Semantics.lookupBy f C.vars = some T)
      (p : PrimTy) (n : Nat) (xs : SVec (.prim p) n) (sh : SList (.prim p)) (hn : n < 2 ^ 256)
      (P : Solidity.Path T (.ref (.array (.prim p)))) (s : Scalar) (slot : Nat),
      (SFields.get st hf).find P = some (SVal.array xs sh hn) ∧
      ((∃ hn' : PrimTy.uint.inRange (n : Int) = true,
          r = .value (p := .uint) (.uint 32) (.prim ⟨n, hn'⟩) slot 0) ∨
        ∃ (j : Nat) (hj : PrimTy.uint.inRange (j : Int) = true) (y : SVal (.prim p)),
          (SVal.array xs sh hn).find (.at ⟨(j : Int), hj⟩ .nil) = some y ∧
          r = .value s y (H (be 32 slot) + j / (32 / s.bytes))
            (32 - j % (32 / s.bytes) * s.bytes - s.bytes)) := by
  obtain ⟨f, T, hf, p, n, xs, sh, hn, P, s, slot, hP, hr⟩ := deepDynRoots_read H C st r h
  have hb' := SVal.find_all P (SFields.all_get hf hb) hP
  rw [SVal.All_array] at hb'
  exact ⟨f, T, hf, p, n, xs, sh, hn, P, s, slot, hP, dynRoots_read H s slot xs sh hn hb'.1 r hr⟩

/-- On bounded storage (`bndH`; every reachable storage is, by `reachable_bnd`), every root of a
contract's top-level dynamic value arrays is the length word of a root variable `x` holding
the array, or a `.at` read of it: `dynRoots_read`'s premise `hlen` is `bndH`'s condition. -/
theorem contractDynRoots_read_of_bnd (H : List Nat → Nat) (C : Contract) (st : Storage C)
    (hb : st.Bnd) (r : Root) (h : r ∈ contractDynRoots H C st) :
    ∃ (x : Name) (p : PrimTy) (n : Nat) (xs : SVec (.prim p) n) (sh : SList (.prim p))
      (hn : n < 2 ^ 256) (hx : Semantics.lookupBy x C.vars = some (.ref (.array (.prim p)))),
      SFields.get st hx = SVal.array xs sh hn ∧
      ∃ es e s, Solidity.Tools.DifferentialObservationV2.Layout.packedLayout C = some es ∧
        es.find? (·.label == x) = some e ∧ scalarOf C.widths (x ++ "[]") p = some s ∧
        ((∃ hn' : PrimTy.uint.inRange (n : Int) = true,
            r = .value (p := .uint) (.uint 32) (.prim ⟨n, hn'⟩) e.slot 0) ∨
          ∃ (j : Nat) (hj : PrimTy.uint.inRange (j : Int) = true) (y : SVal (.prim p)),
            (SVal.array xs sh hn).find (.at ⟨(j : Int), hj⟩ .nil) = some y ∧
            r = .value s y (H (be 32 e.slot) + j / (32 / s.bytes))
              (32 - j % (32 / s.bytes) * s.bytes - s.bytes)) := by
  obtain ⟨x, p, n, xs, sh, hn, hx, hg, es, e, s, hes, he, hs, hr⟩ :=
    contractDynRoots_member H C st r h
  have hb' := SFields.all_get hx hb
  rw [hg, SVal.All_array] at hb'
  exact ⟨x, p, n, xs, sh, hn, hx, hg, es, e, s, hes, he, hs,
    dynRoots_read H s e.slot xs sh hn hb'.1 r hr⟩

-- `dynSt` is bounded (live 2 plus shadow 1 is below `2^256`), so `contractDynRoots_read_of_bnd`
-- applies to it; this control keeps only that each root's member is `xs`.
private theorem dynSt_bnd : dynSt.Bnd := by
  show SFields.All bndH dynSt
  simp only [dynSt, SFields.All_cons, SFields.All_nil, SVal.All_array]
  exact ⟨⟨by simp [bndH, SList.length, SList.toList], by simp [SVec.All_cons, SVec.All_nil, SVal.All_prim],
    by simp [SList.All_cons, SList.All_nil, SVal.All_prim]⟩, trivial⟩

example (r : Root) (h : r ∈ contractDynRoots toyHash dynC dynSt) :
    ∃ (x : Name) (p : PrimTy) (n : Nat) (xs : SVec (.prim p) n) (sh : SList (.prim p))
      (hn : n < 2 ^ 256) (hx : Semantics.lookupBy x dynC.vars = some (.ref (.array (.prim p)))),
      SFields.get dynSt hx = SVal.array xs sh hn ∧ x = "xs" :=
  have ⟨x, p, n, xs, sh, hn, hx, hg, _⟩ := contractDynRoots_read_of_bnd toyHash dynC dynSt dynSt_bnd r h
  ⟨x, p, n, xs, sh, hn, hx, hg, by
    simp only [dynC, Semantics.lookupBy] at hx; split at hx <;> simp_all⟩

-- `dynSt`'s data (live [1, 2], shadow [3]) at slot 0: each root is the length word 2 or a
-- `.at` read from `toyHash (be 32 0)`.
example (r : Root) (h : r ∈ dynRoots toyHash (.uint 1) 0 2 (by decide)
    ((SVec.cons (.prim (u 1)) (.cons (.prim (u 2)) .nil)).toList ++ (SList.cons (.prim (u 3)) .nil).toList)) :
    (∃ hn' : PrimTy.uint.inRange ((2 : Nat) : Int) = true,
        r = .value (p := .uint) (.uint 32) (.prim ⟨(2 : Nat), hn'⟩) 0 0) ∨
      ∃ (j : Nat) (hj : PrimTy.uint.inRange (j : Int) = true) (y : SVal (.prim .uint)),
        (SVal.array (.cons (.prim (u 1)) (.cons (.prim (u 2)) .nil)) (.cons (.prim (u 3)) .nil)
          (by decide)).find (.at ⟨(j : Int), hj⟩ .nil) = some y ∧
        r = .value (.uint 1) y (toyHash (be 32 0) + j / (32 / 1)) (32 - j % (32 / 1) * 1 - 1) :=
  dynRoots_read toyHash (.uint 1) 0 _ _ _ (by simp [SList.toList]) r h

/-- R7 for a contract's fragment roots, from R1, R2 and the stated premises. -/
example (C : Contract) (st : Storage C) (H : List Nat → Nat) (W : World)
    (r1 : R1 W (obligations H (contractRoots C st))) (r2 : R2 W (obligations H (contractRoots C st)))
    (ks : KeccakSeparated (fragmentPaths H (contractRoots C st)) (obligations H (contractRoots C st)))
    (ir : InRanges (contractRoots C st)) (dz : DefaultsZero (contractRoots C st))
    (p : FPath (contractRoots C st)) :
    p.1.1.scalar.dec (read W ⟨(p.1.1.place H p.1.2).1, (p.1.1.place H p.1.2).2, p.1.1.scalar.bytes⟩) =
      (p.1.1.find p.1.2).getD 0 :=
  fragmentReadCorrespondence H _ W r1 r2 ks ir dz p

end Solidity.Examples.DifferentialObservationV2.ReadCorrespondenceControls
