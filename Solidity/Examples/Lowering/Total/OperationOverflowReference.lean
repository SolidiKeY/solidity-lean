import Solidity.Examples.Lowering.Total.OperationOverflowReference.RelatedMemoryWrites
import Solidity.Examples.Lowering.Total.OperationOverflowReference.RelatedMemoryReads
import Solidity.Examples.Lowering.Total.OperationOverflowReference.HeapRepresentation
import Solidity.Examples.Lowering.Total.OperationOverflowReference.MemoryWriteCorrespondence
import Solidity.Examples.Lowering.Total.OperationOverflowReference.DataRepresentation
import Solidity.Examples.Lowering.Total.OperationOverflowReference.MemoryWrites
import Solidity.Examples.Lowering.Total.OperationOverflowReference.MemoryElements
import Solidity.Examples.Lowering.Total.OperationOverflowReference.StoragePrimitives
import Solidity.Examples.Lowering.Total.OperationOverflowReference.StatePrimitives
import Solidity.Examples.Lowering.Total.OperationOverflowReference.RememberedRhs
import Solidity.Examples.Lowering.Total.OperationOverflowReference.Outcomes
import Solidity.Examples.Lowering.Total.OperationOverflowReference.History
import Solidity.Examples.Lowering.Total.OperationOverflowReference.StateCore
import Solidity.Examples.Lowering.Total.OperationOverflowReference.LocalFrames
import Solidity.Examples.Lowering.Total.OperationOverflowReference.HeapSpaces
import Solidity.Examples.Lowering.Total.OperationOverflowReference.Rollback
import Solidity.Examples.Lowering.Total.OperationOverflowReference.StorageUpdates
import Solidity.Examples.Lowering.Total.OperationOverflowReference.HeapUpdates
import Solidity.Examples.Lowering.Total.OperationOverflowReference.ReadViews
import Solidity.Examples.Lowering.Total.OperationOverflowReference.Aggregates
import Solidity.Examples.Lowering.Total.OperationOverflowReference.ValueConversions
import Solidity.Examples.Lowering.Total.OperationOverflowReference.Writes
import Solidity.Source.MonetaryRollback
import Solidity.Correctness.Lowering.Total.OperationOverflowReference

/-!
Controls for existing Source primitives needed by the proposed operation overlay.
These are not overlay execution laws or full-Request counterexamples. In particular,
they do not establish original Source association or production staging correspondence.
-/
namespace Solidity.Examples.Lowering.Total.OperationOverflowReference

open Solidity.Source
open Correctness.Lowering.Total.OperationOverflowReference

/-- For Solidity `x = v`, the storage write primitive needs no old-value read.
When the persistent `Storage.read` returns `none`, inserting such a read fails with the complete original
state, whereas the type-correct nonstatic write succeeds with its exact journaled state.
The premise concerns `Storage.read`, not raw `Storage.cell`: absent integer cells
read zero, so this is not a numeric missing-cell counterexample. The hypotheses
describe this primitive control, not a restriction on Request inputs. -/
theorem missingCell_write_without_read {E : Env} {Γ : RCtx}
    (F : Fr) (p : Source.SPath) (v : Source.Val E.layout (E.cellTy p)) (x : EMState E Γ)
    (hp : E.transientRoot p = false) (hs : F.static = false)
    (hm : (x.2.ex.world.accounts F.this).storage.read p = none) :
    (readCell F p).run x = (.error (.stuck "storage cell without a value"), x) ∧
    (writeAt F p v).run x =
      (.ok (), (x.1, { x.2 with ex := (x.2.ex.apply
        (.account F.this fun a => { a with storage := a.storage.set p (some v) })) })) := by
  constructor
  · unfold readCell
    rw [Hoare.run_bind]
    change ((match (if E.transientRoot p then (x.2.ex.transient.cells F.this).read p
        else (x.2.ex.world.accounts F.this).storage.read p) with
      | some v => pure v
      | none => EM.halt (.stuck "storage cell without a value")) : EM E Γ _).run x = _
    simp [hp, hm]
    rfl
  · simp [writeAt, setCell, hp, applyOp, hs, EM.modSt]
    rfl

/-- A failing Solidity callee restores the caller's local frame, but retains
all of the callee's returned global state and its exact failure payload. -/
theorem sub_failure_keeps_returned_state {E : Env} {Γ Δ : RCtx} {α : Type}
    (outer : Locals E.layout Γ) (inner returned : Locals E.layout Δ)
    (before after : St E) (body : EM E Δ α) (h : Halt)
    (run : body.run (inner, before) = (.error h, (returned, after))) :
    (EM.sub (Γ := Γ) inner body).run (outer, before) =
      (.error h, (outer, after)) := by
  simp only [EM.sub, ExceptT.run, ExceptT.mk] at *
  rw [run]

/-- A failing Solidity call followed by journal/log rollback keeps its returned
heap; restoring a saved heap is a separate call-boundary operation. -/
theorem sub_attempt_rollback_keeps_returned_heap {E : Env} {Γ Δ : RCtx} {α : Type}
    (outer : Locals E.layout Γ) (inner returned : Locals E.layout Δ)
    (before after : St E) (body : EM E Δ α) (h : Halt)
    (saved : Nat × Nat × Source.Heap E.layout)
    (run : body.run (inner, before) = (.error h, (returned, after))) :
    ((do
      let outcome ← EM.attempt (EM.sub inner body)
      rollbackTo saved
      pure outcome) : EM E Γ (Except Halt (α × Locals E.layout Δ))).run
        (outer, before) =
      (.ok (.error h), (outer, {after with
        ex := after.ex.undoN (after.ex.journal.length - saved.1),
        logs := after.logs.drop (after.logs.length - saved.2.1)})) := by
  simp only [Hoare.run_bind, MonetaryExecution.attempt_run,
    sub_failure_keeps_returned_state outer inner returned before after body h run,
    MonetaryExecution.rollback_run]
  rfl

/-- The actual placeholder evaluator rejects a mismatched retained function-local
context before zeroing return slots or resuming a modifier. This primitive control
preserves the complete input state; it adds no Request admission condition. -/
theorem placeholder_frame_mismatch {E : Env} {Γ : RCtx} {R : List STy} {k : SCtx}
    (G : Glob E) (F : Fr) (n nps : Nat) (ph : Ph E)
    (locals : Locals E.layout Γ) (x : EMState E [])
    (plan : FailureExecution.RuntimePlan) (known : Bool)
    (mismatch : x.2.fnLocals.1 ≠ ph.body.locals) :
    (execS G F (n + 1) nps (some ph) (R := R) (M := true) (k := k)
      (.placeholder rfl) locals plan known).run x =
      (.error (.stuck "placeholder frame"), x) := by
  simp only [execS, Hoare.run_bind, EM.st]
  change ((if h : x.2.fnLocals.1 = ph.body.locals then _ else _) :
    EM E [] (Source.Out E.layout Γ Γ)).run x = _
  rw [dif_neg mismatch]
  rfl

/-- Zero recursion fuel times out before placeholder lookup or frame validation.
In particular, a mismatched frame at this horizon does not produce the stuck
payload of `placeholder_frame_mismatch`. -/
theorem placeholder_zero_fuel_timeout {E : Env} {Γ : RCtx} {R : List STy} {k : SCtx}
    (G : Glob E) (F : Fr) (nps : Nat) (ph : Option (Ph E))
    (locals : Locals E.layout Γ) (x : EMState E [])
    (plan : FailureExecution.RuntimePlan) (known : Bool) :
    (execS G F 0 nps ph (R := R) (M := true) (k := k)
      (.placeholder rfl) locals plan known).run x = (.error .timeout, x) := rfl

/-- The original explicit literal conversion rejects an out-of-range constant,
with its exact payload and complete unchanged state. This is a helper control,
not a claim that the corresponding source expression passes Request admission. -/
theorem explicit_literal_256_to_u8_rejects {E : Env} {Γ : RCtx}
    (F : Fr) (n : Nat) (x : EMState E Γ) :
    (convExplicitRV F n (.int IntTy.u8) (.const (Q.ofInt 256))).run x =
      (.error (.stuck "constant explicit integer"), x) := rfl

/-- The same explicit destination type wraps an already evaluated integer.
Unlike the literal branch above, it succeeds without changing any state field. -/
theorem explicit_value_256_to_u8_wraps {E : Env} {Γ : RCtx}
    (F : Fr) (n : Nat) (x : EMState E Γ) :
    (convExplicitRV F n (.int IntTy.u8)
      (.val (intWrap IntTy.u256 256))).run x =
      (.ok (.val (intWrap IntTy.u8 0)), x) := rfl

/-- The experimental carrier retains native 256 at declared uint8, but its
partial scalar projection cannot manufacture an original uint8 value. -/
example {D : Layout} :
    Correctness.Lowering.Total.OperationOverflowReference.Candidate.project
      (.wideInt (D := D) (declared := IntTy.u8) false (intWrap IntTy.u256 256)) = none :=
  Correctness.Lowering.Total.OperationOverflowReference.Candidate.project_wide_out_of_range
    IntTy.u8 false 256 (by decide) (by decide)

/-- The same declared boundary projects its largest representable value unchanged. -/
example {D : Layout} :
    Correctness.Lowering.Total.OperationOverflowReference.Candidate.project
      (.wideInt (D := D) (declared := IntTy.u8) false (intWrap IntTy.u256 255)) =
      some (intWrap IntTy.u8 255) :=
  Correctness.Lowering.Total.OperationOverflowReference.Candidate.project_wide_in_range
    IntTy.u8 false 255 (by decide) (by decide)

/-- Ordinary Boolean values require no numeric guard or invented arithmetic. -/
example {D : Layout} :
    Correctness.Lowering.Total.OperationOverflowReference.Candidate.project
      (Correctness.Lowering.Total.OperationOverflowReference.Candidate.embed
        (Source.Val.bool (D := D) true)) = some (.bool true) :=
  Correctness.Lowering.Total.OperationOverflowReference.Candidate.project_embed _

open Correctness.Lowering.Total.OperationOverflowReference.Candidate

/-- The raw carrier preserves hex length and tuple structure, including an empty tail. -/
example {D : Layout} :
    projectR (embedR (RVal.tuple (D := D)
      (.cons (.hex (Q.ofInt 256) 2) (.cons (.strLit [0, 255]) .nil)))) =
      some (.tuple (.cons (.hex (Q.ofInt 256) 2) (.cons (.strLit [0, 255]) .nil))) :=
  projectR_embedR _

/-- A heterogeneous return spine round-trips with its types and order intact. -/
example {D : Layout} :
    projectRs (embedRs (RVals.cons (D := D) (.val (.bool true))
      (.cons (.const (Q.ofInt 3)) .nil))) =
      some (.cons (.val (.bool true)) (.cons (.const (Q.ofInt 3)) .nil)) :=
  projectRs_embedRs _

/-- A literal remains a literal: extracting a scalar preserves the exact error. -/
example {D : Layout} : get (embedR (RVal.hex (D := D) (Q.ofInt 256) 2)) =
    .error (.stuck "not a plain value") := get_embedR _

/-- Negative rational amounts follow Source's toNat behavior rather than wrapping. -/
example {D : Layout} : amount (embedR (RVal.const (D := D) (Q.ofInt (-1)))) =
    .ok 0 := amount_embedR _

/-- Pending wide integers are read without narrowing to their declared width. -/
example {D : Layout} : amount (SRVal.val (D := D)
    (.wideInt (declared := IntTy.u8) false (intWrap IntTy.u256 256))) = .ok 256 := rfl

/-- A pending value outside its declared bounds propagates projection failure
through nested tuple spines; this is not a runtime refusal or observation law. -/
example {D : Layout} : projectR (SRVal.tuple (D := D)
    (.cons (.tuple (.cons (.val (.wideInt (declared := IntTy.u8) false
      (intWrap IntTy.u256 256))) .nil)) .nil)) = none := rfl

/-- Staged UDVTs do not acquire an implicit amount-unwrapping rule. -/
example {D : Layout} {d : DeclName} (v : Candidate.SVal D (D.underlying d)) :
    amount (SRVal.val (.udvt v)) = .error (.stuck "not an amount") := rfl


/-- Original heterogeneous locals retain their types, values and order. -/
example {D : Layout} : projectLocals (embedLocals (Locals.cons (D := D)
    (.bool true) (.cons (intWrap IntTy.u8 7) .nil))) =
    some (.cons (.bool true) (.cons (intWrap IntTy.u8 7) .nil)) :=
  projectLocals_embedLocals _

/-- Parameter-vector projection preserves the original spine before installation. -/
example {D : Layout} : projectVals (embedVals (Vals.cons (D := D)
    (.bool true) (.cons (intWrap IntTy.u8 7) .nil))) =
    some (.cons (.bool true) (.cons (intWrap IntTy.u8 7) .nil)) :=
  projectVals_embedVals _

/-- Ordinary Boolean access and replacement need no numeric metadata. -/
example {D : Layout} : SLocals.get
    (embedLocals (Locals.cons (D := D) (.bool true) .nil)) .here =
    embed (.bool true) := get_embedLocals _ _

example {D : Layout} : SLocals.set
    (embedLocals (Locals.cons (D := D) (.bool true) (.cons (intWrap IntTy.u8 7) .nil)))
    .here (embed (.bool false)) =
    embedLocals (.cons (.bool false) (.cons (intWrap IntTy.u8 7) .nil)) :=
  set_embedLocals _ _ _

/-- Dropping an original scope prefix retains the exact suffix. -/
example {D : Layout} : SLocals.drop 1 (embedLocals (Locals.cons (D := D)
    (.bool true) (.cons (.bool false) .nil))) =
    embedLocals (.cons (.bool false) .nil) := drop_embedLocals _ _

/-- An incompatible suffix keeps Source's scope failure, not a projection error. -/
example {D : Layout} : SLocals.restore
    (embedLocals (Locals.cons (D := D) (.bool true) .nil)) [.int IntTy.u8] =
    .error (.stuck "scope") := restore_embedLocals _ _

/-- Installation reverses argument accumulation onto the existing locals. -/
example {D : Layout} : (embedVals (Vals.cons (D := D)
    (.bool true) (.cons (intWrap IntTy.u8 7) .nil))).onto
    (embedLocals (.cons (.bool false) .nil)) =
    embedLocals (.cons (intWrap IntTy.u8 7) (.cons (.bool true) (.cons (.bool false) .nil))) :=
  onto_embedVals _ _

/-- A typed local can retain a pending integer beyond its original declared range. -/
example {D : Layout} : SLocals.get (SLocals.set
    (SLocals.cons (D := D) (embed (.bool true)) (.cons (embed (intWrap IntTy.u8 0)) .nil))
    (.there .here) (.wideInt false (intWrap IntTy.u256 256))) (.there .here) =
    .wideInt false (intWrap IntTy.u256 256) := get_set _ _ _

/-- Whole-local projection cannot commute with every drop: the discarded pending
head may be the only unrepresentable value. No runtime refusal is inferred. -/
example {D : Layout} :
    let l : SLocals D [.int IntTy.u8, .bool] :=
      .cons (.wideInt false (intWrap IntTy.u256 256)) (.cons (embed (.bool true)) .nil)
    projectLocals l = none ∧
      projectLocals (SLocals.drop 1 l) = some (.cons (.bool true) .nil) := by
  constructor <;> rfl

/-- Restoration may discard a pending prefix without inspecting its projection. -/
example {D : Layout} : SLocals.restore
    (SLocals.cons (D := D) (.wideInt (declared := IntTy.u8) false (intWrap IntTy.u256 256))
      (.cons (embed (.bool true)) .nil)) [.bool] =
    .ok (.cons (embed (.bool true)) .nil) := rfl



/-- Empty returns use the empty tuple and empty return spine. -/
example {D : Layout} : Candidate.mkRet (D := D) [] .nil = .tuple .nil := rfl
example {D : Layout} : Candidate.unRet (D := D) [] (.tuple .nil) = .ok .nil := rfl

/-- A singleton literal is returned directly, with no tuple wrapper or conversion. -/
example {D : Layout} : Candidate.mkRet [.rational (Q.ofInt 3)]
    (embedRs (RVals.cons (D := D) (.const (Q.ofInt 3)) .nil)) =
    .const (Q.ofInt 3) := mkRet_embedRs _ _

/-- Unpacking retains the hex literal's exact value and length. -/
example {D : Layout} : Candidate.unRet [.hexConst (Q.ofInt 256) 2]
    (embedR (RVal.hex (D := D) (Q.ofInt 256) 2)) =
    .ok (.cons (.hex (Q.ofInt 256) 2) .nil) := unRet_embedR _ _

/-- A single result whose own type is a tuple stays a single tuple-valued result. -/
example {D : Layout} (vs : SRVals D τs) :
    Candidate.unRet [.tuple τs] (Candidate.mkRet [.tuple τs] (.cons (.tuple vs) .nil)) =
      .ok (.cons (.tuple vs) .nil) := Candidate.unRet_mkRet _ _

/-- Multiple heterogeneous results retain their order and pending value. -/
example {D : Layout} :
    let vs : SRVals D [.bool, .int IntTy.u8] :=
      .cons (.val (embed (.bool true)))
        (.cons (.val (.wideInt false (intWrap IntTy.u256 256))) .nil)
    Candidate.unRet [.bool, .int IntTy.u8] (Candidate.mkRet [.bool, .int IntTy.u8] vs) = .ok vs :=
  Candidate.unRet_mkRet _ _

/-- Return packaging does not use scalar projectability as an admission check. -/
example {D : Layout} :
    let v : SRVal D (.int IntTy.u8) := .val (.wideInt false (intWrap IntTy.u256 256))
    projectR v = none ∧
      Candidate.unRet [.int IntTy.u8] (Candidate.mkRet [.int IntTy.u8] (.cons v .nil)) = .ok (.cons v .nil) := by
  constructor
  · rfl
  · exact Candidate.unRet_mkRet _ _

/-- Tuple extraction retains a pending component even when projection fails. -/
example {D : Layout} :
    let vs : SRVals D [.int IntTy.u8] :=
      .cons (.val (.wideInt false (intWrap IntTy.u256 256))) .nil
    projectRs vs = none ∧ SRVal.untuple (.tuple vs) = .ok vs := by
  constructor <;> rfl

/-- Original heterogeneous tuples retain both literal and evaluated forms. -/
example {D : Layout} (q : Q) (b : Bool) :
    SRVal.untuple (embedR (RVal.tuple (D := D)
      (.cons (.const q) (.cons (.val (.bool b)) .nil)))) =
    .ok (.cons (.const q) (.cons (.val (embed (.bool b))) .nil)) := untuple_embedR _

/- Literal conversion at every helper horizon preserves the complete state.
These are not expression-evaluation fuel laws or general conversion proofs. -/
example {D : Source.Layout} (q : Source.Q) :
    implicitRational (D := D) q (.rational q) = .ok (.const q) := by
  simp only [implicitRational, dite_true]

example {D : Source.Layout} (q : Source.Q) :
    explicitRational (D := D) q (.rational q) =
      .error (.stuck "constant at a non-numeric type") := rfl

/-- Out-of-range explicit literals retain the exact error and unchanged state. -/
theorem literal_explicit_range_preserves_state {E : Source.Env} {Γ : Source.RCtx} (F : Source.Fr) (n : Nat)
    (s : Source.Locals E.layout Γ × Source.St E) :
    let (r, s') := (Source.convExplicitRV F n (.int Source.IntTy.u8)
      (.const (Source.Q.ofInt 256))).run s
    (r.map embedR, s') = (.error (.stuck "constant explicit integer"), s) :=
  explicitRational_source F n (Source.Q.ofInt 256) (.int Source.IntTy.u8) s

/-- Fractional integer conversion preserves its exact error and unchanged state. -/
theorem literal_fractional_error_preserves_state {E : Source.Env} {Γ : Source.RCtx} (F : Source.Fr) (n : Nat)
    (s : Source.Locals E.layout Γ × Source.St E) :
    let (r, s') := (Source.convRV F n (.int Source.IntTy.u8)
      (.const ⟨1, 2, by decide⟩)).run s
    (r.map embedR, s') = (.error (.stuck "fractional constant at an integer type"), s) :=
  implicitRational_source F n ⟨1, 2, by decide⟩ (.int Source.IntTy.u8) s

/-- Implicit hex identity retains both literal value and source length. -/
theorem literal_hex_identity_preserves_state {E : Source.Env} {Γ : Source.RCtx} (F : Source.Fr) (n : Nat)
    (q : Source.Q) (len : Nat) (s : Source.Locals E.layout Γ × Source.St E) :
    let (r, s') := (Source.convRV F n (.hexConst q len) (.hex q len)).run s
    (r.map embedR, s') = (.ok (.hex q len), s) := by
  simpa only [implicitHex, dif_pos rfl] using implicitHex_source F n q len (.hexConst q len) s

/-- Explicit hex conversion uses the target byte width and preserves complete state. -/
theorem literal_hex_bytes_preserves_state {E : Source.Env} {Γ : Source.RCtx} (F : Source.Fr) (n : Nat)
    (q : Source.Q) (len k : Nat) (hk : 1 ≤ k ∧ k ≤ 32)
    (s : Source.Locals E.layout Γ × Source.St E) :
    let (r, s') := (Source.convExplicitRV F n (.fixedBytes k hk) (.hex q len)).run s
    (r.map embedR, s') = (.ok (.val (embed (Source.mkBytes (n := k) (h := hk)
      (Source.natBytes k q.toInt.toNat)))), s) := explicitHex_source F n q len _ s

/-- Negative enum conversion retains the exact encoded enum panic and unchanged state. -/
theorem literal_enum_panic_preserves_state {E : Source.Env} {Γ : Source.RCtx} (F : Source.Fr) (n : Nat)
    (d : Source.DeclName) (s : Source.Locals E.layout Γ × Source.St E) :
    let (r, s') := (Source.convExplicitRV F n (.enum d)
      (.const (Source.Q.ofInt (-1)))).run s
    (r.map embedR, s') = (.error (.revert (Source.panicData .enumConv)), s) :=
  explicitRational_source F n (Source.Q.ofInt (-1)) (.enum d) s

/-- Implicit reference identity returns the same address without consulting the heap. -/
theorem memory_identity_preserves_state {E : Env} {Γ : RCtx}
    (F : Fr) (n a : Nat) (x : EMState E Γ) :
    (convRV F n (.bytes .memory)
      (.val (Source.Val.memRef (τ := .bytes .memory) rfl a))).run x =
      (.ok (.val (.memRef rfl a)), x) := rfl

/-- Both helper routes transport a memory reference without allocating or reading it.
This helper equation does not establish a successful Request for this cast. -/
theorem memory_transport_preserves_state {E : Env} {Γ : RCtx}
    (F : Fr) (n a : Nat) (x : EMState E Γ) :
    (convRV F n (.string .memory)
      (.val (Source.Val.memRef (τ := .bytes .memory) rfl a))).run x =
      (.ok (.val (.memRef rfl a)), x) ∧
    (convExplicitRV F n (.string .memory)
      (.val (Source.Val.memRef (τ := .bytes .memory) rfl a))).run x =
      (.ok (.val (.memRef rfl a)), x) := by
  constructor <;> rfl

/-- Fixed-byte conversion reads the heap and preserves the exact dangling-reference error.
The empty-heap fixture is a helper control, not a reached-Request counterexample. -/
theorem memory_bytes_missing_preserves_state {E : Env} {Γ : RCtx}
    (F : Fr) (n a : Nat) (x : EMState E Γ) :
    let y : EMState E Γ := (x.1, { x.2 with heap := .empty })
    (convExplicitRV F n (.fixedBytes 1 (by decide))
      (.val (Source.Val.memRef (τ := .bytes .memory) rfl a))).run y =
      (.error (.stuck "dangling memory reference"), y) := rfl

/-- A fixed-byte cast reads the allocated bytes using the target width, without state changes. -/
theorem memory_bytes_read_preserves_state {E : Env} {Γ : RCtx}
    (F : Fr) (n k : Nat) (hk : 1 ≤ k ∧ k ≤ 32) (bs : List UInt8) (x : EMState E Γ) :
    let h : Source.Heap E.layout := (Source.Heap.empty.alloc ⟨.bytes .memory, .bytes bs⟩).1
    let y : EMState E Γ := (x.1, { x.2 with heap := h })
    (convExplicitRV F n (.fixedBytes k hk)
      (.val (Source.Val.memRef (τ := .bytes .memory) rfl 0))).run y =
      (.ok (.val (mkBytes (n := k) (h := hk) bs)), y) := rfl

/-- Storage transport preserves the path and complete state without a storage read.
These are helper equations, not Request-admission witnesses for the cast. -/
theorem storage_transport_preserves_state {E : Env} {Γ : RCtx}
    (F : Fr) (n : Nat) (p : Source.SPath) (x : EMState E Γ) :
    (convRV F n (.string .storage)
      (.val (Source.Val.storRef (τ := .bytes .storage) rfl p))).run x =
      (.ok (.val (.storRef rfl p)), x) ∧
    (convExplicitRV F n (.string .storage)
      (.val (Source.Val.storRef (τ := .bytes .storage) rfl p))).run x =
      (.ok (.val (.storRef rfl p)), x) := by
  constructor <;> rfl

/-- Calldata fixed-byte conversion uses exactly the recorded slice and target width. -/
theorem calldata_bytes_preserves_state {E : Env} {Γ : RCtx}
    (F : Fr) (n off len k : Nat) (hk : 1 ≤ k ∧ k ≤ 32) (x : EMState E Γ) :
    (convExplicitRV F n (.fixedBytes k hk)
      (.val (Source.Val.cdRef (τ := .bytes .calldata) rfl off len))).run x =
      (.ok (.val (mkBytes (n := k) (h := hk) ((F.cd.drop off).take len))), x) := rfl

end Solidity.Examples.Lowering.Total.OperationOverflowReference
