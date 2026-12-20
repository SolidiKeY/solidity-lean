import Solidity.Semantics.ExecutionObservation
import Solidity.Semantics.RunFuel
import Lean.Data.Json.Basic

/-! Actual intrinsic results and the approved transaction continuation policy.
These carriers do not certify compiler correspondence or complete wire capture.
Identity strings require the separate importer/source binding at the producer. -/
namespace Solidity.Tools.DifferentialObservationV2

inductive DispatchOrigin where
  | scalarRangeGuard
  | nonpayableConstructorGuard
  | interpreter (fuel : Nat) (programIdentity : String)
  deriving Repr, DecidableEq

/-- An error carries no intermediate state. Only ordinary reverts have a
certified continuation; generic panic, divergence and exhaustion remain distinct
raw results with no certified next state under this replay profile. -/
def nextState {C H Γ} (entered : State C []) :
    TRes (Out C H Γ) → Option (State C [])
  | .ok o => some o.st.glob
  | .error .revert => some entered
  | .error (.revertWith _) => some entered
  | .error .panic | .error .diverge | .error .exhausted => none

structure StepCapture (C : Contract) where
  before : State C []
  entered : State C []
  outCtx : Ctx
  origin : DispatchOrigin
  actual : TRes (Out C entered.H outCtx)
  committed : Option (State C [])

/-- Carrier fields alone are not evidence of a faithful producer. This checks
regular-call entry/continuation linkage only, not constructor entry, origin
or program-identity authentication. -/
def StepCapture.RegularCallCoherent {C} (c : StepCapture C) : Prop :=
  c.entered = c.before.transactionEntry ∧ c.committed = nextState c.entered c.actual

/-- Retain the result of the existing interpreter, including its full Out and
heap-extension evidence, using the existing observation operation. Fuel remains
1000 exactly as in the actual Upstream route. This helper is for the regular
external-call interpreter branch only. Constructor entry and dispatch guards
require their own faithful producers; they must not use this reset implicitly.
No new evaluator is introduced. -/
def captureRun {C Γ} (before : State C []) (programIdentity : String)
    (program : Prog C [] Γ) : StepCapture C :=
  let entered := before.transactionEntry
  let actual := (ExecutionObservation.observe (Prog.runF 1000 program entered)).result
  { before, entered, outCtx := Γ, origin := .interpreter 1000 programIdentity,
    actual, committed := nextState entered actual }

theorem captureRun_coherent {C Γ} (before : State C []) (id : String)
    (program : Prog C [] Γ) : (captureRun before id program).RegularCallCoherent := ⟨rfl, rfl⟩

theorem captureRun_actual {C Γ} (before : State C []) (id : String)
    (program : Prog C [] Γ) :
    (captureRun before id program).actual = Prog.runF 1000 program before.transactionEntry := rfl

/-- Successful continuation retains all global fields, not just return bytes. -/
theorem nextState_ok {C H Γ} (entered : State C []) (out : Out C H Γ) :
    nextState entered (.ok out) = some out.st.glob := rfl

/-- Revert restores the complete entered state, including context and ledger. -/
theorem nextState_revert {C H Γ} (entered : State C []) :
    nextState entered (.error .revert : TRes (Out C H Γ)) = some entered := rfl

theorem nextState_revertWith {C H Γ} (entered : State C []) (data : List UInt8) :
    nextState entered (.error (.revertWith data) : TRes (Out C H Γ)) = some entered := rfl

/-- No certified continuation is confused with a successful rollback. -/
theorem nextState_incomplete {C H Γ} (entered : State C []) :
    nextState entered (.error .panic : TRes (Out C H Γ)) = none ∧
    nextState entered (.error .diverge : TRes (Out C H Γ)) = none ∧
    nextState entered (.error .exhausted : TRes (Out C H Γ)) = none := ⟨rfl, rfl, rfl⟩

/-- A coherent capture cannot invent a failed intermediate state as its
continuation, even if its raw result contains arbitrary failure payload bytes. -/
theorem StepCapture.rollback {C} (c : StepCapture C) (h : c.RegularCallCoherent)
    (failed : c.actual = .error .revert ∨ ∃ data, c.actual = .error (.revertWith data)) :
    c.committed = some c.entered := by
  rw [h.2]
  rcases failed with hr | ⟨data, hr⟩
  · rw [hr]; rfl
  · rw [hr]; rfl

/-- An already elaborated regular call. Import/source and identity authentication are external.
This helper does not perform constructor, dispatch-guard or transaction-context preparation. -/
structure RegularCallSpec (C : Contract) where
  outCtx : Ctx
  identity : String
  program : Prog C [] outCtx

def captureRegularCall {C} (before : State C []) (call : RegularCallSpec C) : StepCapture C :=
  captureRun before call.identity call.program

/-- The reached prefix and exact unexecuted suffix are retained separately. -/
structure RegularSequenceCapture (C : Contract) where
  reached : List (StepCapture C)
  remaining : List (RegularCallSpec C)
  continuation : Option (State C [])

/-- Reuse the actual fixed-fuel interpreter capture. Revert may continue; unavailable
continuation stops without dropping, executing or counting the remaining requested calls. -/
def captureRegularCalls {C} (before : State C []) : List (RegularCallSpec C) → RegularSequenceCapture C
  | [] => ⟨[], [], some before⟩
  | call :: calls =>
    let captured := captureRegularCall before call
    match captured.committed with
    | none => ⟨[captured], calls, none⟩
    | some next =>
      let rest := captureRegularCalls next calls
      ⟨captured :: rest.reached, rest.remaining, rest.continuation⟩

/-- Each reached element is exactly the requested interpreter invocation at the state
committed by its predecessor. This certifies the helper, not imported execution provenance. -/
inductive FaithfulRegularTrace {C : Contract} :
    State C [] → List (RegularCallSpec C) → RegularSequenceCapture C → Prop
  | done (before) : FaithfulRegularTrace before [] ⟨[], [], some before⟩
  | stopped (before) (call) (calls)
      (halted : (captureRegularCall before call).committed = none) :
      FaithfulRegularTrace before (call :: calls) ⟨[captureRegularCall before call], calls, none⟩
  | continued (before) (call) (calls) (next) (rest)
      (committed : (captureRegularCall before call).committed = some next)
      (following : FaithfulRegularTrace next calls rest) :
      FaithfulRegularTrace before (call :: calls)
        ⟨captureRegularCall before call :: rest.reached, rest.remaining, rest.continuation⟩

theorem captureRegularCalls_faithful {C} (before : State C []) (calls : List (RegularCallSpec C)) :
    FaithfulRegularTrace before calls (captureRegularCalls before calls) := by
  induction calls generalizing before with
  | nil => exact .done before
  | cons call calls ih =>
    cases h : (captureRegularCall before call).committed with
    | none => simpa only [captureRegularCalls, h] using FaithfulRegularTrace.stopped before call calls h
    | some next =>
      simpa only [captureRegularCalls, h] using
        FaithfulRegularTrace.continued before call calls next (captureRegularCalls next calls) h (ih next)

/-- Reached includes the final incomplete attempt; remaining excludes it and earns no credit. -/
theorem captureRegularCalls_partition {C} (before : State C []) (calls : List (RegularCallSpec C)) :
    (captureRegularCalls before calls).reached.length +
      (captureRegularCalls before calls).remaining.length = calls.length := by
  induction calls generalizing before with
  | nil => rfl
  | cons call calls ih =>
    cases h : (captureRegularCall before call).committed with
    | none => simp only [captureRegularCalls, h, List.length_cons, List.length_nil]; omega
    | some next =>
      simp only [captureRegularCalls, h, List.length_cons]
      have counted := ih next
      omega

/-! Range-erased data prerequisites for the complete state codec. These are not
JSON bytes or a structure hiding an original typed State. The eventual wire
layer needs separate proofs; the raw codecs below do not establish wire parsing. -/
namespace Codec
open Semantics

inductive Primitive where
  | bool (value : Bool)
  | uint (value : Int)
  | int (value : Int)
  deriving Repr, DecidableEq

def encodePrim : (p : PrimTy) → p.Denote → Primitive
  | .bool, v => .bool v
  | .uint, v => .uint v.1
  | .int, v => .int v.1

def decodePrim : (p : PrimTy) → Primitive → Option p.Denote
  | .bool, .bool v => some v
  | .uint, .uint v => PrimTy.ofInt? .uint v
  | .int, .int v => PrimTy.ofInt? .int v
  | _, _ => none

theorem decodePrim_encodePrim (p : PrimTy) (v : p.Denote) :
    decodePrim p (encodePrim p v) = some v := by
  cases p with
  | bool => rfl
  | uint => simp only [decodePrim, encodePrim, PrimTy.ofInt?, v.property, ↓reduceDIte,
      Option.some.injEq]; exact Subtype.ext rfl
  | int => simp only [decodePrim, encodePrim, PrimTy.ofInt?, v.property, ↓reduceDIte,
      Option.some.injEq]; exact Subtype.ext rfl

def encodeCall : CallValue → Primitive
  | .bool v => .bool v
  | .uint v => .uint v.1
  | .int v => .int v.1

def decodeCall : Primitive → Option CallValue
  | .bool v => some (.bool v)
  | .uint v => (PrimTy.ofInt? .uint v).map CallValue.uint
  | .int v => (PrimTy.ofInt? .int v).map CallValue.int

theorem decodeCall_encodeCall (v : CallValue) : decodeCall (encodeCall v) = some v := by
  cases v with
  | bool v => rfl
  | uint v => simp only [decodeCall, encodeCall, PrimTy.ofInt?, v.property, ↓reduceDIte,
      Option.map_some, Option.some.injEq, CallValue.uint.injEq]; exact Subtype.ext rfl
  | int v => simp only [decodeCall, encodeCall, PrimTy.ofInt?, v.property, ↓reduceDIte,
      Option.map_some, Option.some.injEq, CallValue.int.injEq]; exact Subtype.ext rfl

/-- Ordered decoding: no lookup normalization, sorting, deduplication or fuel. -/
def decodeList (decode : α → Option β) : List α → Option (List β)
  | [] => some []
  | x :: xs => do
    let v ← decode x
    let vs ← decodeList decode xs
    pure (v :: vs)

theorem decodeList_map (encode : α → β) (decode : β → Option α)
    (inverse : ∀ a, decode (encode a) = some a) (xs : List α) :
    decodeList decode (xs.map encode) = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, decodeList, inverse, ih, Option.pure_def,
      Option.bind_eq_bind, Option.bind_some]

def decodeWord (n : Int) : Option Word := PrimTy.ofInt? .uint n

theorem decodeWord_value (w : Word) : decodeWord w.1 = some w := by
  simp only [decodeWord, PrimTy.ofInt?, w.property, ↓reduceDIte, Option.some.injEq]
  exact Subtype.ext rfl

structure Key where
  addr : Int
  fn : String
  args : List Primitive
  deriving Repr, DecidableEq

def encodeKey (k : ExtKey) : Key := ⟨k.addr.1, k.fn, k.args.map encodeCall⟩

def decodeKey (k : Key) : Option ExtKey := do
  let addr ← decodeWord k.addr
  let args ← decodeList decodeCall k.args
  pure ⟨addr, k.fn, args⟩

theorem decodeKey_encodeKey (k : ExtKey) : decodeKey (encodeKey k) = some k := by
  cases k
  simp only [decodeKey, encodeKey, decodeWord_value,
      decodeList_map encodeCall decodeCall decodeCall_encodeCall, Option.pure_def,
      Option.bind_eq_bind, Option.bind_some]

inductive Result where
  | ok (words : List Int)
  | error (bytes : List UInt8)
  | panic (word : Int)
  | other (bytes : List UInt8)
  deriving Repr, DecidableEq

def encodeResult : ExtResult → Result
  | .ok ws => .ok (ws.map Subtype.val)
  | .error bs => .error bs
  | .panic w => .panic w.1
  | .other bs => .other bs

def decodeResult : Result → Option ExtResult
  | .ok ws => (decodeList decodeWord ws).map ExtResult.ok
  | .error bs => some (.error bs)
  | .panic w => (decodeWord w).map ExtResult.panic
  | .other bs => some (.other bs)

theorem decodeResult_encodeResult (r : ExtResult) :
    decodeResult (encodeResult r) = some r := by
  cases r with
  | ok ws =>
    rw [encodeResult, decodeResult, decodeList_map Subtype.val decodeWord decodeWord_value]
    rfl
  | error bs => rfl
  | panic w => simp only [decodeResult, encodeResult, decodeWord_value, Option.map_some]
  | other bs => rfl

def encodeExternal (e : ExtKey × ExtResult) : Key × Result :=
  (encodeKey e.1, encodeResult e.2)

def decodeExternal (e : Key × Result) : Option (ExtKey × ExtResult) := do
  let k ← decodeKey e.1
  let r ← decodeResult e.2
  pure (k, r)

theorem decodeExternal_encodeExternal (e : ExtKey × ExtResult) :
    decodeExternal (encodeExternal e) = some e := by
  cases e
  simp only [decodeExternal, encodeExternal, decodeKey_encodeKey, decodeResult_encodeResult,
      Option.pure_def, Option.bind_eq_bind, Option.bind_some]

structure Transaction where
  msgSender : Int
  selfAddress : Int
  msgValue : Int
  timestamp : Int
  ext : List (Key × Result)
  deriving Repr, DecidableEq

def encodeTx (t : TTx) : Transaction :=
  ⟨t.msgSender.1, t.selfAddress.1, t.msgValue.1, t.timestamp.1, t.ext.map encodeExternal⟩

def decodeTx (t : Transaction) : Option TTx := do
  let sender ← decodeWord t.msgSender
  let self ← decodeWord t.selfAddress
  let value ← decodeWord t.msgValue
  let timestamp ← decodeWord t.timestamp
  let ext ← decodeList decodeExternal t.ext
  pure ⟨sender, self, value, timestamp, ext⟩

/-- No empty-ext, unique-key, or generated-program premise. -/
theorem decodeTx_encodeTx (t : TTx) : decodeTx (encodeTx t) = some t := by
  cases t
  simp only [decodeTx, encodeTx, decodeWord_value,
      decodeList_map encodeExternal decodeExternal decodeExternal_encodeExternal, Option.pure_def,
      Option.bind_eq_bind, Option.bind_some]

def encodeLedger (l : Ledger) : List (Int × Int) := Ledger.entries l

def decodeLedgerEntry (e : Int × Int) : Option (PrimTy.uint.Denote × Int) :=
  (decodeWord e.1).map fun addr => (addr, e.2)

def decodeLedger (l : List (Int × Int)) : Option Ledger := decodeList decodeLedgerEntry l

/-- Signed amounts and duplicate addresses survive in their original order. -/
theorem decodeLedger_encodeLedger (l : Ledger) : decodeLedger (encodeLedger l) = some l := by
  apply decodeList_map (fun e => (e.1.1, e.2)) decodeLedgerEntry
  intro e
  cases e
  simp only [decodeLedgerEntry, decodeWord_value, Option.map_some]

end Codec

end Solidity.Tools.DifferentialObservationV2


namespace Solidity.Tools.DifferentialObservationV2.Codec.StorageCodec
open Semantics

/-! Untyped trees, without hidden source values. Type/contract identity remains
an explicit decoder input and still needs the producer's independent binding. -/
mutual
inductive Value where
  | prim (value : Primitive)
  | struct (fields : Fields)
  | array (length : Nat) (live : Vector) (shadow : Values)
  | fixed (live : Vector)
  | map (entries : Entries) (dflt : Value)
inductive Fields where
  | nil
  | cons (value : Value) (rest : Fields)
inductive Values where
  | nil
  | cons (value : Value) (rest : Values)
inductive Vector where
  | nil
  | cons (value : Value) (rest : Vector)
inductive Entries where
  | nil
  | cons (key : Primitive) (value : Value) (rest : Entries)
end

def encoding : Fold where
  V := fun _ => Value
  F := fun _ => Fields
  L := fun _ => Values
  W := fun _ _ => Vector
  M := fun _ _ => Entries
  prim := fun {p} v => .prim (encodePrim p v)
  struct := fun _ fs => .struct fs
  array := fun {_E} {n} _ _ _ live shadow => .array n live shadow
  fixed := fun _ live => .fixed live
  map := fun _ _ entries dflt => .map entries dflt
  fnil := .nil
  fcons := fun _ _ v rest => .cons v rest
  lnil := .nil
  lcons := fun _ _ v rest => .cons v rest
  wnil := .nil
  wcons := fun _ _ v rest => .cons v rest
  mnil := .nil
  mcons := fun {K} {_U} key _ _ v rest => .cons (encodePrim K key) v rest

def encodeValue {T} (v : SVal T) : Value := v.fold encoding
def encodeFields {fs} (v : SFields fs) : Fields := v.fold encoding
def encodeValues {T} (v : SList T) : Values := v.fold encoding
def encodeVector {T n} (v : SVec T n) : Vector := v.fold encoding
def encodeEntries {K T} (v : SMap K T) : Entries := v.fold encoding

/-! Recursion descends the supplied raw tree, including struct fields and
mapping defaults. It does not impose a new depth/fuel bound or normalize keys. -/
mutual
def decodeValue : Value → (T : Ty) → Option (SVal T)
  | .prim v, .prim p => (decodePrim p v).map SVal.prim
  | .struct fs, .ref (.struct s) => (decodeFields fs (structDef s)).map SVal.struct
  | .array n live shadow, .ref (.array E) =>
    if h : n < 2 ^ 256 then do
      let live ← decodeVector live E n
      let shadow ← decodeValues shadow E
      pure (.array live shadow h)
    else none
  | .fixed live, .ref (.fixed E n) => (decodeVector live E n).map SVal.fixed
  | .map entries dflt, .ref (.mapping K V) => do
    let entries ← decodeEntries entries K V
    let dflt ← decodeValue dflt V
    pure (.map entries dflt)
  | _, _ => none

def decodeFields : Fields → (fs : List (Name × Ty)) → Option (SFields fs)
  | .nil, [] => some .nil
  | .cons v rest, (_, T) :: fs => do
    let v ← decodeValue v T
    let rest ← decodeFields rest fs
    pure (.cons v rest)
  | _, _ => none

def decodeValues : Values → (T : Ty) → Option (SList T)
  | .nil, _ => some .nil
  | .cons v rest, T => do
    let v ← decodeValue v T
    let rest ← decodeValues rest T
    pure (.cons v rest)

def decodeVector : Vector → (T : Ty) → (n : Nat) → Option (SVec T n)
  | .nil, _, 0 => some .nil
  | .cons v rest, T, n + 1 => do
    let v ← decodeValue v T
    let rest ← decodeVector rest T n
    pure (.cons v rest)
  | _, _, _ => none

def decodeEntries : Entries → (K : PrimTy) → (T : Ty) → Option (SMap K T)
  | .nil, _, _ => some .nil
  | .cons k v rest, K, T => do
    let k ← decodePrim K k
    let v ← decodeValue v T
    let rest ← decodeEntries rest K T
    pure (.cons k v rest)
end

mutual
theorem decodeValue_encode : {T : Ty} → (v : SVal T) →
    decodeValue (encodeValue v) T = some v
  | _, .prim v => by
    change (decodePrim _ (encodePrim _ v)).map SVal.prim = _
    rw [decodePrim_encodePrim]; rfl
  | _, .struct fs => by
    change (decodeFields (encodeFields fs) _).map SVal.struct = _
    rw [decodeFields_encode fs]; rfl
  | _, .array live shadow h => by
    change decodeValue (.array _ (encodeVector live) (encodeValues shadow)) _ = _
    simp only [decodeValue, h, dite_true, decodeVector_encode live, decodeValues_encode shadow,
      Option.pure_def, Option.bind_eq_bind, Option.bind_some]
  | _, .fixed live => by
    change (decodeVector (encodeVector live) _ _).map SVal.fixed = _
    rw [decodeVector_encode live]; rfl
  | _, .map entries dflt => by
    change decodeValue (.map (encodeEntries entries) (encodeValue dflt)) _ = _
    simp only [decodeValue, decodeEntries_encode entries, decodeValue_encode dflt,
      Option.pure_def, Option.bind_eq_bind, Option.bind_some]

theorem decodeFields_encode : {fs : List (Name × Ty)} → (v : SFields fs) →
    decodeFields (encodeFields v) fs = some v
  | _, .nil => rfl
  | _, .cons v rest => by
    change decodeFields (.cons (encodeValue v) (encodeFields rest)) _ = _
    simp only [decodeFields, decodeValue_encode v, decodeFields_encode rest,
      Option.pure_def, Option.bind_eq_bind, Option.bind_some]

theorem decodeValues_encode : {T : Ty} → (v : SList T) →
    decodeValues (encodeValues v) T = some v
  | _, .nil => rfl
  | _, .cons v rest => by
    change decodeValues (.cons (encodeValue v) (encodeValues rest)) _ = _
    simp only [decodeValues, decodeValue_encode v, decodeValues_encode rest,
      Option.pure_def, Option.bind_eq_bind, Option.bind_some]

theorem decodeVector_encode : {T : Ty} → {n : Nat} → (v : SVec T n) →
    decodeVector (encodeVector v) T n = some v
  | _, _, .nil => rfl
  | _, _, .cons v rest => by
    change decodeVector (.cons (encodeValue v) (encodeVector rest)) _ _ = _
    simp only [decodeVector, decodeValue_encode v, decodeVector_encode rest,
      Option.pure_def, Option.bind_eq_bind, Option.bind_some]

theorem decodeEntries_encode : {K : PrimTy} → {T : Ty} → (v : SMap K T) →
    decodeEntries (encodeEntries v) K T = some v
  | _, _, .nil => rfl
  | _, _, .cons k v rest => by
    change decodeEntries (.cons (encodePrim _ k) (encodeValue v) (encodeEntries rest)) _ _ = _
    simp only [decodeEntries, decodePrim_encodePrim _ k, decodeValue_encode v, decodeEntries_encode rest,
      Option.pure_def, Option.bind_eq_bind, Option.bind_some]
end

end Solidity.Tools.DifferentialObservationV2.Codec.StorageCodec

namespace Solidity.Tools.DifferentialObservationV2.Codec

/-- References remain identities, rather than copies of their current referents.
Heap typing and type identities still require the producer's separate binding. -/
inductive MemoryValue where
  | primitive (value : Primitive)
  | reference (id : Nat)
  deriving Repr, DecidableEq

def encodeMemoryValue {H : HTy} : (T : Ty) → MVal H T → MemoryValue
  | .prim p, v => .primitive (encodePrim p v)
  | .ref _, r => .reference r.id

def decodeMemoryValue (H : HTy) : (T : Ty) → MemoryValue → Option (MVal H T)
  | .prim p, .primitive v => decodePrim p v
  | .ref R, .reference id => HRef.ofId? H R id
  | _, _ => none

/-- This covers arbitrary valid references, including shared and repeated IDs. -/
theorem decodeMemoryValue_encode {H : HTy} (T : Ty) (v : MVal H T) :
    decodeMemoryValue H T (encodeMemoryValue T v) = some v := by
  cases T with
  | prim p => exact decodePrim_encodePrim p v
  | ref R => simp only [decodeMemoryValue, encodeMemoryValue, HRef.ofId?, v.get?, dite_true]; cases v; rfl

/-- Struct fields retain declaration order and reference identities; no field is omitted. -/
def encodeMemoryFields {H : HTy} : (fs : List (Name × Ty)) → MFields H fs → List MemoryValue
  | [], _ => []
  | (_, T) :: fs, v => encodeMemoryValue T v.1 :: encodeMemoryFields fs v.2

def decodeMemoryFields (H : HTy) : (fs : List (Name × Ty)) → List MemoryValue → Option (MFields H fs)
  | [], [] => some ()
  | (_, T) :: fs, v :: vs => do
    let v ← decodeMemoryValue H T v
    let vs ← decodeMemoryFields H fs vs
    pure (v, vs)
  | _, _ => none

/-- Reconstruction requires no uniqueness premise on field names or reference IDs. -/
theorem decodeMemoryFields_encode {H : HTy} : (fs : List (Name × Ty)) → (v : MFields H fs) →
    decodeMemoryFields H fs (encodeMemoryFields fs v) = some v
  | [], () => rfl
  | (_, T) :: fs, (v, vs) => by
    simp only [encodeMemoryFields, decodeMemoryFields, decodeMemoryValue_encode,
      decodeMemoryFields_encode fs vs, Option.pure_def, Option.bind_eq_bind, Option.bind_some]

/-- Object tags retain shape; slots contain IDs rather than recursively copied objects. -/
inductive MemoryObject where
  | fields (values : List MemoryValue)
  | array (values : List MemoryValue)
  | fixed (values : List MemoryValue)
  deriving Repr, DecidableEq

def encodeMemoryObject {H : HTy} : (R : RefTy) → MObj H R → MemoryObject
  | .struct s, v => .fields (encodeMemoryFields (Semantics.structDef s) v)
  | .array T, v => .array (v.val.map (encodeMemoryValue T))
  | .fixed T _, v => .fixed (v.val.map (encodeMemoryValue T))
  | .mapping _ _, v => v.elim

def decodeMemoryObject (H : HTy) : (R : RefTy) → MemoryObject → Option (MObj H R)
  | .struct s, .fields vs => decodeMemoryFields H (Semantics.structDef s) vs
  | .array T, .array vs => do
    let vs ← decodeList (decodeMemoryValue H T) vs
    if h : vs.length < 2 ^ 256 then some ⟨vs, h⟩ else none
  | .fixed T n, .fixed vs => do
    let vs ← decodeList (decodeMemoryValue H T) vs
    if h : vs.length = n then some ⟨vs, h⟩ else none
  | _, _ => none

/-- Every intrinsic object reconstructs, including its exact order and sharing.
Mapping objects are already Empty in MObj; storage mappings remain supported separately. -/
theorem decodeMemoryObject_encode {H : HTy} : (R : RefTy) → (v : MObj H R) →
    decodeMemoryObject H R (encodeMemoryObject R v) = some v
  | .struct s, v => decodeMemoryFields_encode (Semantics.structDef s) v
  | .array T, ⟨vs, h⟩ => by
    simp only [encodeMemoryObject, decodeMemoryObject,
      decodeList_map (encodeMemoryValue T) (decodeMemoryValue H T) (decodeMemoryValue_encode T),
      Option.bind_eq_bind, Option.bind_some, h, dite_true]
  | .fixed T n, ⟨vs, h⟩ => by
    simp only [encodeMemoryObject, decodeMemoryObject,
      decodeList_map (encodeMemoryValue T) (decodeMemoryValue H T) (decodeMemoryValue_encode T),
      Option.bind_eq_bind, Option.bind_some, h, dite_true]
  | .mapping _ _, v => v.elim

/-- Preserve every object in identity order, including objects not reachable from locals. -/
def encodeObjects {H : HTy} : (Rs : List RefTy) → Objs H Rs → List MemoryObject
  | [], _ => []
  | R :: Rs, vs => encodeMemoryObject R vs.1 :: encodeObjects Rs vs.2

def decodeObjects (H : HTy) : (Rs : List RefTy) → List MemoryObject → Option (Objs H Rs)
  | [], [] => some ()
  | R :: Rs, v :: vs => do
    let v ← decodeMemoryObject H R v
    let vs ← decodeObjects H Rs vs
    pure (v, vs)
  | _, _ => none

/-- No reachability or distinct-content premise restricts full heap reconstruction. -/
theorem decodeObjects_encode {H : HTy} : (Rs : List RefTy) → (v : Objs H Rs) →
    decodeObjects H Rs (encodeObjects Rs v) = some v
  | [], () => rfl
  | R :: Rs, (v, vs) => by
    simp only [encodeObjects, decodeObjects, decodeMemoryObject_encode,
      decodeObjects_encode Rs vs, Option.pure_def, Option.bind_eq_bind, Option.bind_some]

def encodeHeap (H : HTy) (heap : Heap H) : List MemoryObject := encodeObjects H heap

def decodeHeap (H : HTy) (objects : List MemoryObject) : Option (Heap H) := decodeObjects H H objects

/-- The complete typed heap, not just its reachable projection, is reconstructed. -/
theorem decodeHeap_encode (H : HTy) (heap : Heap H) :
    decodeHeap H (encodeHeap H heap) = some heap := decodeObjects_encode H heap

/-- Untrusted storage-path data retains dynamic/fixed tags and exact key kinds. -/
inductive StoragePath where
  | nil
  | field (name : Name) (memberType : Ty) (tail : StoragePath)
  | at (index : Primitive) (tail : StoragePath)
  | atF (index : Primitive) (tail : StoragePath)
  | key (value : Primitive) (tail : StoragePath)
  deriving Repr, DecidableEq

def encodePath : {T U : Ty} → Path T U → StoragePath
  | _, _, .nil => .nil
  | _, _, @Path.field _ f T _ _ p => .field f T (encodePath p)
  | _, _, .at i p => .at (encodePrim .uint i) (encodePath p)
  | _, _, .atF i p => .atF (encodePrim .uint i) (encodePath p)
  | _, _, @Path.key K _ _ k p => .key (encodePrim K k) (encodePath p)

/-- Decode only the intrinsic Path conditions. Array indices are unchecked by Path. -/
def decodePath : StoragePath → (T U : Ty) → Option (Path T U)
  | .nil, T, U => if h : T = U then some (h ▸ Path.nil) else none
  | .field f V tail, .ref (.struct s), U =>
    if h : Semantics.lookupBy f (Semantics.structDef s) = some V then
      (decodePath tail V U).map (Path.field h)
    else none
  | .at i tail, .ref (.array E), U => do
    let i ← decodePrim .uint i
    let p ← decodePath tail E U
    pure (.at i p)
  | .atF i tail, .ref (.fixed E _), U => do
    let i ← decodePrim .uint i
    let p ← decodePath tail E U
    pure (.atF i p)
  | .key k tail, .ref (.mapping K V), U => do
    let k ← decodePrim K k
    let p ← decodePath tail V U
    pure (.key k p)
  | _, _, _ => none

/-- Every path reconstructs, including paths whose later storage access fails. -/
theorem decodePath_encode {T U : Ty} (p : Path T U) :
    decodePath (encodePath p) T U = some p := by
  induction p with
  | nil => simp only [encodePath, decodePath, dite_true]
  | field h p ih => simp only [encodePath, decodePath, h, dite_true, ih, Option.map_some]
  | «at» i p ih => simp only [encodePath, decodePath, decodePrim_encodePrim, ih,
      Option.pure_def, Option.bind_eq_bind, Option.bind_some]
  | atF i p ih => simp only [encodePath, decodePath, decodePrim_encodePrim, ih,
      Option.pure_def, Option.bind_eq_bind, Option.bind_some]
  | key k p ih => simp only [encodePath, decodePath, decodePrim_encodePrim, ih,
      Option.pure_def, Option.bind_eq_bind, Option.bind_some]

/-- Explicit root/type identity; proofs and the original typed reference are not payloads. -/
structure StorageReference where
  root : Name
  rootType : Ty
  path : StoragePath
  deriving Repr, DecidableEq

def encodeReference {C : Contract} {U : Ty} (r : SRef C U) : StorageReference :=
  ⟨r.root, r.ty, encodePath r.path⟩

def decodeReference (C : Contract) (U : Ty) (r : StorageReference) : Option (SRef C U) :=
  if h : C.rootType r.root = some r.rootType then
    (decodePath r.path r.rootType U).map (fun p => ⟨r.root, h, p⟩)
  else none

/-- Root names, root types and every path segment survive reconstruction. -/
theorem decodeReference_encode {C : Contract} {U : Ty} (r : SRef C U) :
    decodeReference C U (encodeReference r) = some r := by
  cases r with
  | mk root h p =>
    simp only [encodeReference, decodeReference, h, dite_true, decodePath_encode, Option.map_some]

def decodeOptional (decode : α → Option β) : Option α → Option (Option β)
  | none => some none
  | some a => (decode a).map some

theorem decodeOptional_map (encode : α → β) (decode : β → Option α)
    (inverse : ∀ a, decode (encode a) = some a) (v : Option α) :
    decodeOptional decode (v.map encode) = some v := by
  cases v with
  | none => rfl
  | some a => simp only [Option.map_some, decodeOptional, inverse]

/-- Every local kind is retained, including unset references and saved whole worlds. -/
inductive LocalValue where
  | value (value : Primitive)
  | alias (value : Option StorageReference)
  | memory (value : Option MemoryValue)
  | old (value : StorageCodec.Fields)
  | oldNet (value : List (Int × Int))
  | kint (value : Int)

def encodeLocal {C : Contract} {H : HTy} : (t : LTy) → t.TDenote C H → LocalValue
  | .val p, v => .value (encodePrim p v)
  | .alias _, v => .alias (v.map encodeReference)
  | .mem R, v => .memory (v.map (encodeMemoryValue (.ref R)))
  | .old, v => .old (StorageCodec.encodeFields v)
  | .oldNet, v => .oldNet (encodeLedger v)
  | .kint, v => .kint v

def decodeLocal (C : Contract) (H : HTy) : (t : LTy) → LocalValue → Option (t.TDenote C H)
  | .val p, .value v => decodePrim p v
  | .alias R, .alias v => decodeOptional (decodeReference C (.ref R)) v
  | .mem R, .memory v => decodeOptional (decodeMemoryValue H (.ref R)) v
  | .old, .old v => StorageCodec.decodeFields v C.vars
  | .oldNet, .oldNet v => decodeLedger v
  | .kint, .kint v => some v
  | _, _ => none

/-- Reconstruction covers arbitrary locals, not just initialized generated-program locals. -/
theorem decodeLocal_encode {C : Contract} {H : HTy} (t : LTy) (v : t.TDenote C H) :
    decodeLocal C H t (encodeLocal t v) = some v := by
  cases t with
  | val p => exact decodePrim_encodePrim p v
  | alias R => exact decodeOptional_map _ _ decodeReference_encode v
  | mem R => exact decodeOptional_map _ _ (decodeMemoryValue_encode (.ref R)) v
  | old => exact StorageCodec.decodeFields_encode v
  | oldNet => exact decodeLedger_encodeLedger v
  | kint => rfl

def encodeEnvironment {C : Contract} {H : HTy} : (Γ : Ctx) → TEnv C H Γ → List LocalValue
  | [], _ => []
  | t :: Γ, v => encodeLocal t v.1 :: encodeEnvironment Γ v.2

def decodeEnvironment (C : Contract) (H : HTy) : (Γ : Ctx) → List LocalValue → Option (TEnv C H Γ)
  | [], [] => some ()
  | t :: Γ, v :: vs => do
    let v ← decodeLocal C H t v
    let vs ← decodeEnvironment C H Γ vs
    pure (v, vs)
  | _, _ => none

theorem decodeEnvironment_encode {C : Contract} {H : HTy} : (Γ : Ctx) → (v : TEnv C H Γ) →
    decodeEnvironment C H Γ (encodeEnvironment Γ v) = some v
  | [], () => rfl
  | t :: Γ, (v, vs) => by
    simp only [encodeEnvironment, decodeEnvironment, decodeLocal_encode,
      decodeEnvironment_encode Γ vs, Option.pure_def, Option.bind_eq_bind, Option.bind_some]

/-- Complete raw State fields. Type syntax is explicit data, not a typed-state payload.
Wire encoding and authentication of contract/context/type identities remain separate. -/
structure StateData where
  storage : StorageCodec.Fields
  heapTypes : HTy
  objects : List MemoryObject
  locals : List LocalValue
  net : List (Int × Int)
  selfBalance : Int
  tx : Transaction

def encodeState {C : Contract} {Γ : Ctx} (s : State C Γ) : StateData :=
  ⟨StorageCodec.encodeFields s.storage, s.H, encodeHeap s.H s.heap,
   encodeEnvironment Γ s.env, encodeLedger s.net, s.selfBalance.val, encodeTx s.tx⟩

def decodeState (C : Contract) (Γ : Ctx) (s : StateData) : Option (State C Γ) := do
  let storage ← StorageCodec.decodeFields s.storage C.vars
  let heap ← decodeHeap s.heapTypes s.objects
  let env ← decodeEnvironment C s.heapTypes Γ s.locals
  let net ← decodeLedger s.net
  let balance ← decodeWord s.selfBalance
  let tx ← decodeTx s.tx
  pure ⟨storage, s.heapTypes, heap, env, net, balance, tx⟩

/-- Universal full-State reconstruction, with no generated-state or well-formedness premise. -/
theorem decodeState_encode {C : Contract} {Γ : Ctx} (s : State C Γ) :
    decodeState C Γ (encodeState s) = some s := by
  cases s
  simp only [encodeState, decodeState, StorageCodec.decodeFields_encode,
    decodeHeap_encode, decodeEnvironment_encode, decodeLedger_encodeLedger,
    decodeWord_value, decodeTx_encodeTx, Option.pure_def, Option.bind_eq_bind, Option.bind_some]

/-- Bytes are range-checked before construction; no modulo reduction accepts malformed input. -/
def decodeByte (n : Nat) : Option UInt8 :=
  if n < UInt8.size then some (UInt8.ofNat n) else none

theorem decodeByte_toNat (b : UInt8) : decodeByte b.toNat = some b := by
  simp only [decodeByte, b.toNat_lt_size, if_true, UInt8.ofNat_toNat]

/-- Keep each actual halt tag, even revertWith [] versus plain revert. -/
inductive HaltData where
  | revert
  | panic
  | diverge
  | exhausted
  | revertWith (bytes : List Nat)
  deriving Repr, DecidableEq

def encodeHalt : THalt → HaltData
  | .revert => .revert
  | .panic => .panic
  | .diverge => .diverge
  | .exhausted => .exhausted
  | .revertWith bytes => .revertWith (bytes.map UInt8.toNat)

def decodeHalt : HaltData → Option THalt
  | .revert => some .revert
  | .panic => some .panic
  | .diverge => some .diverge
  | .exhausted => some .exhausted
  | .revertWith bytes => (decodeList decodeByte bytes).map THalt.revertWith

theorem decodeHalt_encode (h : THalt) : decodeHalt (encodeHalt h) = some h := by
  cases h with
  | revert | panic | diverge | exhausted => rfl
  | revertWith bytes =>
    simp only [encodeHalt, decodeHalt, decodeList_map UInt8.toNat decodeByte decodeByte_toNat,
      Option.map_some]

/-- Success carries every output-state field; errors carry exactly their available data. -/
inductive OutcomeData where
  | ok (state : StateData)
  | error (halt : HaltData)

def encodeOutcome {C : Contract} {H : HTy} {Γ : Ctx} : TRes (Out C H Γ) → OutcomeData
  | .ok o => .ok (encodeState o.st)
  | .error h => .error (encodeHalt h)

/-- Reconstruct the actual extension obligation, rather than trusting a wire assertion. -/
def decodeOutcome (C : Contract) (H : HTy) (Γ : Ctx) : OutcomeData → Option (TRes (Out C H Γ))
  | .ok data => do
    let state ← decodeState C Γ data
    if h : H <+: state.H then some (.ok ⟨state, h⟩) else none
  | .error halt => (decodeHalt halt).map Except.error

/-- Every actual outcome reconstructs under its original entry heap and output context. -/
theorem decodeOutcome_encode {C : Contract} {H : HTy} {Γ : Ctx} (o : TRes (Out C H Γ)) :
    decodeOutcome C H Γ (encodeOutcome o) = some o := by
  cases o with
  | error h => simp only [encodeOutcome, decodeOutcome, decodeHalt_encode, Option.map_some]
  | ok o =>
    cases o with
    | mk s h =>
      simp only [encodeOutcome, decodeOutcome, decodeState_encode,
        Option.bind_eq_bind, Option.bind_some, h, dite_true]

/-- Raw fields retain entry, result context, dispatch and optional continuation independently.
Decoding is reconstruction, not certification of faithful execution or continuation linkage. -/
structure CaptureData where
  before : StateData
  entered : StateData
  outCtx : Ctx
  origin : DispatchOrigin
  actual : OutcomeData
  committed : Option StateData

def encodeCapture {C : Contract} (c : StepCapture C) : CaptureData :=
  ⟨encodeState c.before, encodeState c.entered, c.outCtx, c.origin,
   encodeOutcome c.actual, c.committed.map encodeState⟩

def decodeCapture (C : Contract) (c : CaptureData) : Option (StepCapture C) := do
  let before ← decodeState C [] c.before
  let entered ← decodeState C [] c.entered
  let actual ← decodeOutcome C entered.H c.outCtx c.actual
  let committed ← decodeOptional (decodeState C []) c.committed
  pure ⟨before, entered, c.outCtx, c.origin, actual, committed⟩

/-- No regular-call-only premise hides constructor, guard or malformed-producer captures. -/
theorem decodeCapture_encode {C : Contract} (c : StepCapture C) :
    decodeCapture C (encodeCapture c) = some c := by
  cases c
  simp only [encodeCapture, decodeCapture, decodeState_encode, decodeOutcome_encode,
    decodeOptional_map encodeState (decodeState C []) decodeState_encode,
    Option.pure_def, Option.bind_eq_bind, Option.bind_some]

namespace DecimalWire

abbrev Digit := Fin 10

def encodeDigit (d : Digit) : Char := Char.ofNat (48 + d.val)

def decodeDigit (c : Char) : Option Digit :=
  if h : 48 ≤ c.toNat ∧ c.toNat < 58 then some ⟨c.toNat - 48, by omega⟩ else none

theorem decodeDigit_encode : ∀ d : Digit, decodeDigit (encodeDigit d) = some d := by decide

/-- Least-significant-first decimal digits, with a single zero for zero.
Division strictly decreases; there is no externally supplied fuel or size limit. -/
def digitsReverse (n : Nat) : List Digit :=
  if h : n < 10 then [⟨n, h⟩]
  else ⟨n % 10, Nat.mod_lt _ (by decide)⟩ :: digitsReverse (n / 10)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

def valueReverse : List Digit → Nat
  | [] => 0
  | d :: ds => d.val + 10 * valueReverse ds

theorem valueReverse_digits (n : Nat) : valueReverse (digitsReverse n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [digitsReverse]
    split
    · simp only [valueReverse, Nat.mul_zero, Nat.add_zero]
    · simp only [valueReverse]
      rw [ih (n / 10) (Nat.div_lt_self (by omega) (by decide))]
      exact Nat.mod_add_div n 10

/-- Decimal STRING encoding, not a JSON number susceptible to precision loss. -/
def encodeNat (n : Nat) : String := String.mk ((digitsReverse n).reverse.map encodeDigit)

/-- Only the unique rendered spelling is accepted; no whitespace, signs or leading-zero aliases. -/
def decodeNat (s : String) : Option Nat := do
  let ds ← decodeList decodeDigit s.toList
  let n := valueReverse ds.reverse
  if encodeNat n = s then some n else none

theorem decodeNat_encode (n : Nat) : decodeNat (encodeNat n) = some n := by
  simp only [decodeNat, encodeNat, String.toList,
    decodeList_map encodeDigit decodeDigit decodeDigit_encode, Option.bind_eq_bind,
    Option.bind_some, List.reverse_reverse, valueReverse_digits, if_true]

/-- Decoder acceptance binds the exact string, rather than a relaxed numeric interpretation. -/
theorem decodeNat_canonical {s : String} {n : Nat} (h : decodeNat s = some n) :
    encodeNat n = s := by
  cases hd : decodeList decodeDigit s.toList with
  | none => simp only [decodeNat, hd, Option.bind_eq_bind, Option.bind_none, reduceCtorEq] at h
  | some ds =>
    simp only [decodeNat, hd, Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · next canonical => cases Option.some.inj h; exact canonical
    · simp only [reduceCtorEq] at h

theorem decodeNat_iff (s : String) (n : Nat) : decodeNat s = some n ↔ encodeNat n = s :=
  ⟨decodeNat_canonical, fun h => h ▸ decodeNat_encode n⟩

def encodeInt : Int → String
  | .ofNat n => encodeNat n
  | .negSucc n => String.mk ('-' :: (encodeNat (n + 1)).toList)

private def parseInt (s : String) : Option Int :=
  match decodeNat s with
  | some n => some (.ofNat n)
  | none => match s.toList with
    | '-' :: tail => (decodeNat (String.mk tail)).map (fun n => -(Int.ofNat n))
    | _ => none

private theorem decodeNat_minus (tail : List Char) :
    decodeNat (String.mk ('-' :: tail)) = none := rfl

private theorem parseInt_encode (z : Int) : parseInt (encodeInt z) = some z := by
  cases z with
  | ofNat n => simp only [parseInt, encodeInt, decodeNat_encode]
  | negSucc n =>
    simp only [parseInt, encodeInt, decodeNat_minus, String.toList,
      decodeNat_encode, Option.map_some]
    rw [show String.mk (encodeNat (n + 1)).data = encodeNat (n + 1) by
      cases encodeNat (n + 1); rfl, decodeNat_encode]
    rfl

/-- Canonical signed decimals: in particular negative zero is never accepted. -/
def decodeInt (s : String) : Option Int := do
  let z ← parseInt s
  if encodeInt z = s then some z else none

/-- The negative branch still requires a canonical magnitude and exact signed spelling. -/
theorem decodeInt_minus (tail : List Char) :
    decodeInt (String.mk ('-' :: tail)) =
      (decodeNat (String.mk tail)).bind (fun n =>
        let z := -(Int.ofNat n)
        if encodeInt z = String.mk ('-' :: tail) then some z else none) := by
  cases h : decodeNat (String.mk tail) <;>
    simp only [decodeInt, parseInt, decodeNat_minus, String.toList, h,
      Option.map_none, Option.map_some, Option.bind_eq_bind, Option.bind_none, Option.bind_some]

theorem decodeInt_encode (z : Int) : decodeInt (encodeInt z) = some z := by
  simp only [decodeInt, parseInt_encode, Option.bind_eq_bind, Option.bind_some, if_true]

theorem decodeInt_canonical {s : String} {z : Int} (h : decodeInt s = some z) :
    encodeInt z = s := by
  cases hp : parseInt s with
  | none => simp only [decodeInt, hp, Option.bind_eq_bind, Option.bind_none, reduceCtorEq] at h
  | some v =>
    simp only [decodeInt, hp, Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · next canonical => cases Option.some.inj h; exact canonical
    · simp only [reduceCtorEq] at h

theorem decodeInt_iff (s : String) (z : Int) : decodeInt s = some z ↔ encodeInt z = s :=
  ⟨decodeInt_canonical, fun h => h ▸ decodeInt_encode z⟩

end DecimalWire

namespace HexWire

abbrev Nibble := Fin 16

def encodeNibble (n : Nibble) : Char :=
  Char.ofNat (if n.val < 10 then 48 + n.val else 87 + n.val)

def decodeNibble (c : Char) : Option Nibble :=
  if h : 48 ≤ c.toNat ∧ c.toNat < 58 then some ⟨c.toNat - 48, by omega⟩
  else if h : 97 ≤ c.toNat ∧ c.toNat < 103 then some ⟨c.toNat - 87, by omega⟩
  else none

theorem decodeNibble_encode : ∀ n : Nibble, decodeNibble (encodeNibble n) = some n := by decide

private def high (b : UInt8) : Nibble := ⟨b.toNat / 16, by
  have h := b.toNat_lt_size
  change b.toNat < 256 at h
  omega⟩
private def low (b : UInt8) : Nibble := ⟨b.toNat % 16, Nat.mod_lt _ (by decide)⟩

private theorem reassemble (b : UInt8) : UInt8.ofNat ((low b).val + 16 * (high b).val) = b := by
  change UInt8.ofNat (b.toNat % 16 + 16 * (b.toNat / 16)) = b
  rw [Nat.mod_add_div, UInt8.ofNat_toNat]

private def encodeChars : List UInt8 → List Char
  | [] => []
  | b :: bs => encodeNibble (high b) :: encodeNibble (low b) :: encodeChars bs

/-- Read exactly two lowercase hex digits per byte. Nibble bounds prevent modulo truncation. -/
private def decodeChars : List Char → Option (List UInt8)
  | [] => some []
  | hi :: lo :: tail => do
    let hi ← decodeNibble hi
    let lo ← decodeNibble lo
    let tail ← decodeChars tail
    pure (UInt8.ofNat (lo.val + 16 * hi.val) :: tail)
  | [_] => none

private theorem decodeChars_encode (bs : List UInt8) : decodeChars (encodeChars bs) = some bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [encodeChars, decodeChars, decodeNibble_encode, ih, reassemble,
      Option.pure_def, Option.bind_eq_bind, Option.bind_some]

/-- The approved byte-string format: lowercase, even-length hex with an exact 0x prefix. -/
def encodeBytes (bs : List UInt8) : String := String.mk ('0' :: 'x' :: encodeChars bs)

private def parseBytes (s : String) : Option (List UInt8) :=
  match s.toList with
  | '0' :: 'x' :: tail => decodeChars tail
  | _ => none

private theorem parseBytes_encode (bs : List UInt8) : parseBytes (encodeBytes bs) = some bs := by
  simp only [parseBytes, encodeBytes, String.toList, decodeChars_encode]

/-- Acceptance binds the exact string; no case-folding, padding, trimming or implicit prefix. -/
def decodeBytes (s : String) : Option (List UInt8) := do
  let bs ← parseBytes s
  if encodeBytes bs = s then some bs else none

theorem decodeBytes_encode (bs : List UInt8) : decodeBytes (encodeBytes bs) = some bs := by
  simp only [decodeBytes, parseBytes_encode, Option.bind_eq_bind, Option.bind_some, if_true]

theorem decodeBytes_canonical {s : String} {bs : List UInt8} (h : decodeBytes s = some bs) :
    encodeBytes bs = s := by
  cases hp : parseBytes s with
  | none => simp only [decodeBytes, hp, Option.bind_eq_bind, Option.bind_none, reduceCtorEq] at h
  | some xs =>
    simp only [decodeBytes, hp, Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · next canonical => cases Option.some.inj h; exact canonical
    · simp only [reduceCtorEq] at h

theorem decodeBytes_iff (s : String) (bs : List UInt8) : decodeBytes s = some bs ↔ encodeBytes bs = s :=
  ⟨decodeBytes_canonical, fun h => h ▸ decodeBytes_encode bs⟩

end HexWire

namespace JsonWire

/-- AST bridge only: the decimal value is a JSON string, never a JSON number. -/
def encodeNat (n : Nat) : Lean.Json := .str (DecimalWire.encodeNat n)

def decodeNat : Lean.Json → Option Nat
  | .str s => DecimalWire.decodeNat s
  | _ => none

def encodeInt (z : Int) : Lean.Json := .str (DecimalWire.encodeInt z)

def decodeInt : Lean.Json → Option Int
  | .str s => DecimalWire.decodeInt s
  | _ => none

/-- Bytes use the approved lowercase hex string at the JSON AST boundary. -/
def encodeBytes (bs : List UInt8) : Lean.Json := .str (HexWire.encodeBytes bs)

def decodeBytes : Lean.Json → Option (List UInt8)
  | .str s => HexWire.decodeBytes s
  | _ => none

theorem decodeNat_encode (n : Nat) : decodeNat (encodeNat n) = some n :=
  DecimalWire.decodeNat_encode n

theorem decodeInt_encode (z : Int) : decodeInt (encodeInt z) = some z :=
  DecimalWire.decodeInt_encode z

theorem decodeBytes_encode (bs : List UInt8) : decodeBytes (encodeBytes bs) = some bs :=
  HexWire.decodeBytes_encode bs

/-- Acceptance binds both the JSON constructor and canonical decimal spelling. -/
theorem decodeNat_iff (j : Lean.Json) (n : Nat) : decodeNat j = some n ↔ encodeNat n = j := by
  cases j <;> simp only [decodeNat, encodeNat, reduceCtorEq, Lean.Json.str.injEq, false_iff, not_false_eq_true]
  exact DecimalWire.decodeNat_iff _ _

theorem decodeInt_iff (j : Lean.Json) (z : Int) : decodeInt j = some z ↔ encodeInt z = j := by
  cases j <;> simp only [decodeInt, encodeInt, reduceCtorEq, Lean.Json.str.injEq, false_iff, not_false_eq_true]
  exact DecimalWire.decodeInt_iff _ _

theorem decodeBytes_iff (j : Lean.Json) (bs : List UInt8) : decodeBytes j = some bs ↔ encodeBytes bs = j := by
  cases j <;> simp only [decodeBytes, encodeBytes, reduceCtorEq, Lean.Json.str.injEq, false_iff, not_false_eq_true]
  exact HexWire.decodeBytes_iff _ _

/-- Ordered arrays preserve every element and duplicate; failure never skips an element. -/
def encodeArray (encode : α → Lean.Json) (xs : List α) : Lean.Json :=
  .arr (xs.map encode).toArray

def decodeArray (decode : Lean.Json → Option α) : Lean.Json → Option (List α)
  | .arr xs => decodeList decode xs.toList
  | _ => none

theorem decodeArray_encode (encode : α → Lean.Json) (decode : Lean.Json → Option α)
    (inverse : ∀ x, decode (encode x) = some x) (xs : List α) :
    decodeArray decode (encodeArray encode xs) = some xs := by
  simp only [decodeArray, encodeArray, decodeList_map encode decode inverse]

end JsonWire

end Solidity.Tools.DifferentialObservationV2.Codec

/-! ## Storage layout (relation packet `df2-state-relation/1.0.0-draft4`, L)

An independent derivation of the packed storage layout from the declared types
(`Contract.vars`) and widths (`Contract.widths`, `structWidths`) by solc's rules.
It certifies nothing alone. `checkLayoutV2` (`state-observation.mjs`) compares it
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
array's `base`, a mapping's `key` and `value`). A struct's members are compared
by `memberLayout`, not here. -/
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
      some (.slots c, typeNode (32 * c) "inplace" [("base", b)])
    | some (.slots m, b) => some (.slots (n * m), typeNode (32 * (n * m)) "inplace" [("base", b)])
    | none => none
  | fuel + 1, _, _, .ref (.struct s) =>
    match (structDef s).mapM fun (x, t) => (shape fuel (structWidths s) x t).map (x, ·) with
    | some [] => none
    | some ms => let c := (placeAll ms 0 0).2; some (.slots c, typeNode (32 * c) "inplace" [])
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

/-- The wire of one entry, as `checkLayoutV2` compares it with solc's `storageLayout`. -/
def Entry.toJson (e : Entry) : Lean.Json :=
  .mkObj [("label", .str e.label), ("slot", .str (toString e.slot)),
    ("offset", .num e.offset), ("type", e.type)]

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

/-! ## Boundary wire (relation packet `df2-state-relation/1.0.0-draft4`, §4)

The tagged JSON mirror of the Codec constructors that the relation reads at a
transaction boundary: storage, `net`, `selfBalance` and `tx`. Heap, objects and
locals are excluded by §2 (`transactionEntry` discards them) and get no wire here.
Each constructor is `{"tag":"<ctor>","fields":[...]}`; atoms are `DecimalWire` and
`HexWire` strings (a `bool` is a JSON bool, a function name a JSON string) and arrays
keep their order. `decodeBoundary` reads fields by key, so it does not depend on an
object's tree shape, and recovers every encoded boundary (`decodeBoundary_encode`).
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

def boundaryOf (s : StateData) : Boundary := ⟨s.storage, s.net, s.selfBalance, s.tx⟩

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

/-- The boundary wire of a state. -/
def boundaryWire {C : Contract} {Γ : Ctx} (s : State C Γ) : Json :=
  encodeBoundary (boundaryOf (encodeState s))

end Solidity.Tools.DifferentialObservationV2.Codec.StateWire
