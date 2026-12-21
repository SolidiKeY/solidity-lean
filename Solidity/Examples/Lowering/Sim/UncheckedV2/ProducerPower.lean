import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2
import Solidity.Lowering.G16.Arithmetic
import Solidity.Lowering.G16.UnsignedQuotRem
import Solidity.Lowering.V07.P12ContextExtension
import Solidity.Lowering.V07.SignedNegation
import Solidity.Syntax.Elab.UncheckedEntryV2
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat
import Solidity.Correctness.Elab.KnotStable.HoistArgumentTrace
import Solidity.Correctness.Lowering.Total.Decode.Casts
import Solidity.Correctness.Lowering.Sim.Match.CheckedOverflowV4

/-! Preliminary producer-shape and typing checks. The executable trace is not
kernel evidence of the opaque elaborator's receipt or a simulation theorem. -/
namespace Solidity.Examples.Lowering.Sim.UncheckedV2.ProducerPower
open Solidity.Correctness.Lowering.Sim.UncheckedV2
open Solidity.Lowering.V07
local instance : FreshNames := .ofPrefixes "se" "sp" "ie" "mv"

private def C : Contract := { vars := [] }
private def source : Source.Ctx := { env := ⟨[]⟩, scope := none, locals := [] }
private def L (t : Source.IntTy) : List (String × Source.STy) :=
  [("z", .int t), ("a", .int t), ("b", .int (UnsignedNarrowing.ty 8 (by decide)))]

/-- `unchecked { z = a ** b; }` is typed at every base width and sign. -/
def typed (t : Source.IntTy) : ProducerPower.Locals source (L t) t 8 (by decide) "z" "a" "b" :=
  ⟨0, 1, 2, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `unchecked { z = z ** b; }` retains the destination/base alias. -/
def aliased (t : Source.IntTy) : ProducerPower.Locals source (L t) t 8 (by decide) "z" "z" "b" :=
  ⟨0, 0, 2, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Actual Source resolution retains the signed local base and two conversions. -/
example : Source.RStmt.block (typed ⟨true, 8, by decide⟩).derivation.toR =
    convertedPowerBlock ⟨true, 8, by decide⟩ 8 (by decide) .here (.there .here)
      (.there (.there .here)) (.inr rfl) := (typed _).resolved

/-- Actual Source resolution keeps a compatible destination/base alias. -/
example : Source.RStmt.block (aliased .u256).derivation.toR =
    convertedPowerBlock .u256 8 (by decide) .here .here
      (.there (.there .here)) (.inr rfl) := (aliased _).resolved

/-- Full lowering receipt for the signed fixture, before elaboration allocates casts. -/
example : (((Solidity.Goals.Shrink.Lowering.lowerAt none (ProducerPower.raw "z" "a" "b")).run
    {funs := []}).run ([("z", .val .int 8), ("a", .val .int 8), ("b", .val .uint 8)], 7)).run {} =
      .ok ((ProducerPower.raw "z" "a" "b",
        ([("z", .val .int 8), ("a", .val .int 8), ("b", .val .uint 8)], 7)), {}) :=
  ProducerPower.lowered "z" "a" "b" {funs := []}
    ⟨([("z", .val .int 8), ("a", .val .int 8), ("b", .val .uint 8)], 7), {}⟩

/-- Execute all three actual producer stages, retaining their threaded snapshots.
The observation intentionally reports shape/counter only; it is not state agreement. -/
private def trace (p : PrimTy) (bits : Nat) : Except String (String × Nat × Nat) := do
  let locals : ECtx := [("z", .val p bits), ("a", .val p bits), ("b", .val .uint 8)]
  let sc : ElabScope := { funs := [] }
  let ((lowered, st), memo) ← lowerLoops none (ProducerPower.raw "z" "a" "b") sc (locals, 7) {}
  let ((parts, st'), _) ← elabStmtsP C lowered sc st memo
  let context := ECtx.toNCtx locals
  let ⟨output, code⟩ ← SProg.chain context.names context.ctx parts
  pure (code.toStr context.names, st'.2, output.length)

/-- info: Except.ok ("z = (a **% b) % 256;", 7, 3) -/
#guard_msgs in
#eval trace .uint 8

/-- info: Except.ok ("uint se7 = uint(a); int se8 = int((((se7 **% b) +% 128) % 256) -% 128); z = se8;", 9, 5) -/
#guard_msgs in
#eval trace .int 8

/-- info: Except.ok ("uint se7 = uint(a); int se8 = int(se7 **% b); z = se8;", 9, 5) -/
#guard_msgs in
#eval trace .int 256

/-- All three names may resolve to the same unsigned slot; resolution still
preserves the typed exponent and the two conversions. -/
example :
    let t := UnsignedNarrowing.ty 8 (by decide)
    let h : ProducerPower.Locals source (L t) t 8 (by decide) "z" "z" "z" :=
      ⟨0, 0, 0, rfl, rfl, rfl, rfl, rfl, rfl⟩
    Source.RStmt.block (ProducerPower.Locals.derivation h).toR =
      convertedPowerBlock t 8 (by decide) .here .here .here (.inr rfl) := by
  exact ProducerPower.Locals.resolved _

/-- Actual unchecked respelling preserves the all-aliased assignment order. -/
example : uncheckStmts [.assign (.name "z") (.binop .pow (.name "z") (.name "z"))] =
    .ok [.assign (.name "z") (.binop .powW (.name "z") (.name "z"))] :=
  ProducerPower.uncheck_assignment "z" "z" "z"

/-- Actual chaining keeps both signed capture slots when the destination
aliases the base. This is placement of candidate parts, not an elab receipt. -/
example :
    SProg.chain [.user "a", .user "b"] [.val .int, .val .uint]
      (ProducerPower.captureParts (K := C) [(.user "a", .val .int), (.user "b", .val .uint)]
        ⟨true, 8, by decide⟩ (.user "se7") (.user "se8") .here .here (.there .here)) =
      .ok ⟨[.val .int, .val .uint, .val .int, .val .uint],
        PowerCaptureTransport.signedPrefix 8 (.user "se7") (.user "se8") .here
          (.simple (.local .here)) (.simple (.local (.there (.there .here))))⟩ :=
  ProducerPower.capture_chain (K := C) [(.user "a", .val .int), (.user "b", .val .uint)]
    ⟨true, 8, by decide⟩ (.user "se7") (.user "se8") .here .here (.there .here)

#print axioms ProducerPower.capture_chain
#print axioms ProducerPower.Locals.capture_simulates
#print axioms ProducerPower.uncheck_assignment
#print axioms ProducerPower.lowered
#print axioms ProducerPower.Locals.resolved

/-- Kernel controls for actual preprocessing; these are not public-entry receipts. -/
example : narrowPure C true [("a", .val .uint 8)]
    (.binop .powW (.name "a") (.name "a")) =
      .ok (.binop .mod (.binop .powW (.name "a") (.name "a")) (.num 256)) :=
  ProducerPower.narrow_unsigned_local_power C _ "a" "a" 8 rfl

example : narrowPure C true [("a", .val .uint 256), ("b", .val .uint 8)]
    (.binop .powW (.name "a") (.name "b")) =
      .ok (.binop .powW (.name "a") (.name "b")) :=
  ProducerPower.narrow_unsigned_local_power C _ "a" "b" 256 rfl

example : narrowPure C true [("a", .val .int 8), ("b", .val .uint 8)]
    (.binop .powW (.name "a") (.name "b")) =
      .ok (.call "int8" [.binop .powW (.call "uint" [.name "a"]) (.name "b")]) :=
  ProducerPower.narrow_signed_local_power C _ "a" "b" 8 rfl

private def collisionEC : ECtx :=
  [("z", .val .uint 8), ("se01", .val .uint 8),
    ("se1", .val .uint 8), ("b", .val .uint 8)]
private def u8 := UnsignedNarrowing.ty 8 (by decide)
private def collisionSL : List (String × Source.STy) :=
  [("z", .int u8), ("se01", .int u8), ("se1", .int u8), ("b", .int u8)]
private def collisionTyped : ProducerPower.Locals source collisionSL u8 8 (by decide)
    "z" "se1" "b" := ⟨0, 2, 3, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Source selects the third local, while intrinsic name parsing aliases it
with the second local. Both have the same supported uint8 type. -/
theorem collision_selection :
    (source.at collisionSL).resolve "se1" = some (.loc 2) ∧
    Var.ofName "se01" = Var.ofName "se1" := ⟨rfl, rfl⟩

theorem collision_synth : synth C collisionEC.toNCtx (.name "se1") =
    .ok (.val .uint (.simple (.local (.there .here)))) := by
  rw [synth]
  rfl

private def collisionSource (st : Source.St source.env) :
    Source.EMState source.env (Source.tysOf collisionSL) :=
  (.cons (.int 0 (by decide)) (.cons (.int 2 (by decide))
    (.cons (.int 3 (by decide)) (.cons (.int 2 (by decide)) .nil))), st)

/-- The actual typed Source spelling writes 9 and preserves all other locals
and the complete global state, for either pipeline. -/
theorem collision_source (G : Source.Glob source.env) (F : Source.Fr)
    (st : Source.St source.env) :
    (Source.execS G F 20 0 none (.block collisionTyped.derivation.toR)
      (collisionSource st).1).run (.nil, st) =
      (.ok (.normal (.cons (.int 9 (by decide)) (.cons (.int 2 (by decide))
        (.cons (.int 3 (by decide)) (.cons (.int 2 (by decide)) .nil))))),
        (.nil, st)) := by
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩
  cases pipeline <;> rfl

/-- Execute the actual public pipeline. A block restores the caller context
so the observation reads its destination rather than any temporary. -/
private def collisionProbe : Except String (String × List Int × Nat × Nat) := do
  let sc : ElabScope := { funs := [] }
  let ((lowered, st), memo) ← lowerLoops none (ProducerPower.raw "z" "se1" "b")
    sc (collisionEC, 7) {}
  let ((parts, st'), _) ← elabStmtsP C lowered sc st memo
  let names := collisionEC.toNCtx
  let ⟨_, code⟩ ← SProg.chain names.names names.ctx parts
  let target : State C names.ctx :=
    ((((State.init C).push (t := .val .uint) ⟨2, by decide⟩).push
      (t := .val .uint) ⟨3, by decide⟩).push (t := .val .uint) ⟨2, by decide⟩).push
        (t := .val .uint) ⟨0, by decide⟩
  match (Prog.cons (.block code) .nil).runF 0 target with
  | .error _ => throw "target halted"
  | .ok result => pure (code.toStr [.user "z", .user "earlier", .user "base", .user "exponent"],
      [(TEnv.get .here result.st.env).val,
       (TEnv.get (.there .here) result.st.env).val,
       (TEnv.get (.there (.there .here)) result.st.env).val,
       (TEnv.get (.there (.there (.there .here))) result.st.env).val], st.2, st'.2)

-- Executable public-producer evidence, distinct from the kernel Source and lookup controls.
/-- info: Except.ok ("z = (earlier **% exponent) % 256;", [4, 2, 3, 2], 7, 7) -/
#guard_msgs in
#eval collisionProbe
#print axioms ProducerPower.local_power_type
#print axioms ProducerPower.narrow_signed_local_power
#print axioms ProducerPower.narrow_unsigned_local_power
#print axioms collision_selection
#print axioms collision_synth
#print axioms collision_source

/-- The actual transparent narrowing and checking stages select the earlier
slot for `unchecked { z = se1 ** b; }`. No emitted-program equality is assumed. -/
theorem collision_checked :
    (do
      let rhs ← narrowPure C true collisionEC (.binop .powW (.name "se1") (.name "b"))
      check C collisionEC.toNCtx .uint rhs) =
    .ok (.binop .mod rfl rfl
      (.binop .powW rfl rfl (.simple (.local (.there .here)))
        (.simple (.local (.there (.there (.there .here))))))
      (.simple (.lit 256 (by decide)))) := by
  rw [ProducerPower.narrow_unsigned_local_power C collisionEC "se1" "b" 8 rfl]
  change check C collisionEC.toNCtx .uint
    (.binop .mod (.binop .powW (.name "se1") (.name "b")) (.num 256)) = _
  simp only [check, checkVia, synth]
  rfl

private def collisionTarget : State C collisionEC.toNCtx.ctx :=
  ((((State.init C).push (t := .val .uint) ⟨2, by decide⟩).push
    (t := .val .uint) ⟨3, by decide⟩).push (t := .val .uint) ⟨2, by decide⟩).push
      (t := .val .uint) ⟨0, by decide⟩

/-- The actual narrowed-and-checked RHS computes 4 in the kernel. This
isolates the wrong operand read without claiming a public elaboration receipt. -/
theorem collision_checked_value :
    ((do
      let rhs ← narrowPure C true collisionEC (.binop .powW (.name "se1") (.name "b"))
      check C collisionEC.toNCtx .uint rhs).map (fun (v : Val C collisionEC.toNCtx.ctx .uint) => v.evalT collisionTarget)) =
    .ok (.ok ⟨4, by decide⟩) := by
  rw [collision_checked]
  rfl

#print axioms collision_checked
#print axioms collision_checked_value
#print axioms ProducerPower.lowered_receipt
#print axioms ProducerPower.source_spelling

/-- Every derivation of the destination/base alias retains both conversions,
for every supported base sign and width, even with an arbitrary output context. -/
example (t : Source.IntTy) {L' : List (String × Source.STy)}
    (D : Source.ItemsD source (L t) (ProducerPower.sourceSyntax "z" "z" "b") L') :
    L' = L t ∧ Source.RStmt.block D.toR =
      convertedPowerBlock t 8 (by decide) .here .here
        (.there (.there .here)) (.inr rfl) :=
  (aliased t).resolved_of_derivation D

/-- All three names may coincide at any supported unsigned width. The output
context and resolved slots are derived for any typing derivation. -/
example (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    {L' : List (String × Source.STy)}
    (D : Source.ItemsD source [("x", .int (UnsignedNarrowing.ty bits valid))]
      (ProducerPower.sourceSyntax "x" "x" "x") L') :
    L' = [("x", .int (UnsignedNarrowing.ty bits valid))] ∧
      Source.RStmt.block D.toR =
        convertedPowerBlock (UnsignedNarrowing.ty bits valid) bits valid
          .here .here .here (.inr rfl) := by
  let h : ProducerPower.Locals source [("x", .int (UnsignedNarrowing.ty bits valid))]
      (UnsignedNarrowing.ty bits valid) bits valid "x" "x" "x" :=
    ⟨0, 0, 0, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact h.resolved_of_derivation D

#print axioms ProducerPower.Locals.resolved_of_derivation
#print axioms ProducerPower.Locals.resolved_run
#print axioms ProducerPower.Locals.spells_request
#print axioms ProducerPower.Locals.request_source
/-- The collision counterexample needs no hoisting restriction: the actual
public hoister preserves even this context and an arbitrary memo. -/
example (scope : ElabScope) (memo : CallMemo) :
    hoist C (.binop .powW (.name "se1") (.name "b")) scope (collisionEC, 7) memo =
      .ok ((([], .binop .powW (.name "se1") (.name "b")), (collisionEC, 7)), memo) :=
  ProducerPower.hoist_wrapping_local_power C collisionEC "se1" "b" scope 7 memo

#print axioms ProducerPower.hoist_wrapping_local_power

/-- The other operand schedule also retains a base/exponent alias and arbitrary
memo contents after unsigned truncation, at every width. -/
example (width : Nat) (scope : ElabScope) (counter : Nat) (memo : CallMemo) :
    hoist { C with evalOrder := .viaIR }
        (lowBits width (.binop .powW (.name "se1") (.name "se1")))
        scope (collisionEC, counter) memo =
      .ok ((([], lowBits width (.binop .powW (.name "se1") (.name "se1"))),
        (collisionEC, counter)), memo) :=
  ProducerPower.hoist_unsigned_local_power _ collisionEC "se1" "se1" width scope counter memo

#print axioms ProducerPower.hoist_unsigned_local_power

/-- The actual public assignment hoister retains the known collision context;
this does not repair the later intrinsic selection of the wrong operand. -/
example (scope : ElabScope) (memo : CallMemo) :
    hoistStmt C (.assign (.name "z")
        (lowBits 8 (.binop .powW (.name "se1") (.name "b")))) scope (collisionEC, 7) memo =
      .ok ((([], .assign (.name "z")
        (lowBits 8 (.binop .powW (.name "se1") (.name "b")))), (collisionEC, 7)), memo) :=
  ProducerPower.hoist_unsigned_assignment C collisionEC "z" "se1" "b" 8 scope 7 memo

/-- Even unsuccessful name synthesis is included. Hoisting alone does not
claim acceptance of this assignment with no declared locals. -/
example (width : Nat) (scope : ElabScope) (counter : Nat) (memo : CallMemo) :
    hoistStmt { C with evalOrder := .viaIR } (.assign (.name "missing")
        (lowBits width (.binop .powW (.name "missing") (.name "missing"))))
        scope ([], counter) memo =
      .ok ((([], .assign (.name "missing")
        (lowBits width (.binop .powW (.name "missing") (.name "missing")))), ([], counter)), memo) :=
  ProducerPower.hoist_unsigned_assignment _ [] "missing" "missing" "missing" width scope counter memo

#print axioms ProducerPower.hoist_unsigned_assignment
/-- An aliased word/exponent is accepted at every supported signed width,
with the actual primitive cast's full state and arbitrary memo preserved. -/
example (width : Nat) (valid : width % 8 = 0 ∧ 8 ≤ width ∧ width ≤ 256)
    (scope : ElabScope) (memo : CallMemo) :
    castCapture C (tyName .int width) (.binop .powW (.name "x") (.name "x"))
        scope ([("x", .val .uint 256)], 7) memo =
      .ok ((([SStmt.of (ECtx.toNCtx [("x", .val .uint 256)])
        (.declLocal .int (.fresh "se" 7) (some (PowerCaptureTransport.signedReadback width
          (.binop .powW rfl rfl (.simple (.local .here)) (.simple (.local .here))))))],
        .name "se7"), ([("se7", .val .int width), ("x", .val .uint 256)], 8)), memo) := by
  rw [ProducerPower.capture_signed_readback C [("x", .val .uint 256)] "x" "x"
    256 width 7 [] valid rfl .here .here rfl rfl rfl rfl scope memo]
  rfl

/-- The same actual cast refuses a fresh-name collision instead of silently
assuming that capture allocation succeeds. -/
example (width : Nat) (valid : width % 8 = 0 ∧ 8 ≤ width ∧ width ≤ 256)
    (scope : ElabScope) (memo : CallMemo) :
    castCapture C (tyName .int width) (.binop .powW (.name "se7") (.name "se7"))
        scope ([("se7", .val .uint 256)], 7) memo =
      .error "se7 is already declared, or names a state variable" := by
  rw [ProducerPower.capture_signed_readback C [("se7", .val .uint 256)] "se7" "se7"
    256 width 7 [] valid rfl .here .here rfl rfl rfl rfl scope memo]
  rfl

#print axioms ProducerPower.word_power_checks
#print axioms ProducerPower.signed_power_check
#print axioms ProducerPower.capture_signed_readback
/-- A noncanonical exponent spelling can select the newly captured base.
The checked readback retains that actual collision instead of shifting its slot. -/
example (width : Nat) (valid : width % 8 = 0 ∧ 8 ≤ width ∧ width ≤ 256)
    (scope : ElabScope) (memo : CallMemo) :
    castCapture C (tyName .int width) (.binop .powW (.name "se7") (.name "se07"))
        scope ([("se7", .val .uint 256), ("se07", .val .uint 8)], 8) memo =
      .ok ((([SStmt.of (ECtx.toNCtx [("se7", .val .uint 256), ("se07", .val .uint 8)])
        (.declLocal .int (.fresh "se" 8) (some (PowerCaptureTransport.signedReadback width
          (.binop .powW rfl rfl (.simple (.local .here)) (.simple (.local .here))))))],
        .name "se8"), ([("se8", .val .int width), ("se7", .val .uint 256),
          ("se07", .val .uint 8)], 9)), memo) := by
  have h := ProducerPower.capture_signed_after_word C [("se07", .val .uint 8)] "se07"
    width 7 valid .here rfl rfl scope memo
  simpa only [show toString (Var.fresh "se" 7) = "se7" from rfl,
    show 7 + 1 = 8 from rfl] using h

/-- The actual two primitive casts retain two declarations and both allocations,
for every supported signed width and arbitrary memo. -/
example (width : Nat) (valid : width % 8 = 0 ∧ 8 ≤ width ∧ width ≤ 256)
    (scope : ElabScope) (memo : CallMemo) :
    ((do
      let (P, u) ← castCapture C "uint" (.name "a")
      let (Q, z) ← castCapture C (tyName .int width) (.binop .powW u (.name "b"))
      pure (P ++ Q, z) : ElabM (SProg C × RawExpr))
        scope ([("a", .val .int width), ("b", .val .uint 8)], 7) memo).map
        (fun (((code, result), st), m) => ((code.length, result), st, m)) =
      .ok ((2, .name "se8"), ([("se8", .val .int width), ("se7", .val .uint 256),
        ("a", .val .int width), ("b", .val .uint 8)], 9), memo) := by
  rw [ProducerPower.capture_pair_run C [("a", .val .int width), ("b", .val .uint 8)]
    "a" "b" width 7 [] valid rfl .here rfl rfl (.there .here) rfl rfl scope memo]
  rfl

/-- First-capture freshness refusal is preserved by the sequential action. -/
example (scope : ElabScope) (memo : CallMemo) :
    (do
      let (P, u) ← castCapture C "uint" (.name "se7")
      let (Q, z) ← castCapture C (tyName .int 8) (.binop .powW u (.name "b"))
      pure (P ++ Q, z) : ElabM (SProg C × RawExpr))
        scope ([("se7", .val .int 8), ("b", .val .uint 8)], 7) memo =
      .error "se7 is already declared, or names a state variable" := by
  rw [ProducerPower.capture_pair_run C [("se7", .val .int 8), ("b", .val .uint 8)]
    "se7" "b" 8 7 [] (by decide) rfl .here rfl rfl (.there .here) rfl rfl scope memo]
  rfl

/-- Second-capture freshness refusal follows a successful first allocation. -/
example (scope : ElabScope) (memo : CallMemo) :
    (do
      let (P, u) ← castCapture C "uint" (.name "a")
      let (Q, z) ← castCapture C (tyName .int 8) (.binop .powW u (.name "se8"))
      pure (P ++ Q, z) : ElabM (SProg C × RawExpr))
        scope ([("a", .val .int 8), ("se8", .val .uint 8)], 7) memo =
      .error "se8 is already declared, or names a state variable" := by
  rw [ProducerPower.capture_pair_run C [("a", .val .int 8), ("se8", .val .uint 8)]
    "a" "se8" 8 7 [] (by decide) rfl .here rfl rfl (.there .here) rfl rfl scope memo]
  rfl

#print axioms ProducerPower.capture_signed_after_word
#print axioms ProducerPower.capture_pair_run
#print axioms ProducerPower.capture_pair_chain
/-- Narrow writeback reaches the original destination with both captures retained. -/
example (rc : ElabRec C) (scope : ElabScope) (memo : CallMemo) :
    let after : ECtx := [("se8", .val .int 8), ("se7", .val .uint 256), ("z", .val .int 8)]
    elabStmt1With C rc (.assign (.name "z") (.name "se8")) scope (after, 9) memo =
      .ok (([SStmt.of after.toNCtx (.assignLocal (.there (.there .here))
        (.simple (.local .here)))], (after, 9)), memo) := by
  dsimp only
  rw [ProducerPower.writeback_after_signed_captures C [("z", .val .int 8)]
    "z" "se7" "se8" 8 8 9 [] rfl rfl rfl .here rfl rfl rc scope memo]
  rfl

/-- A raw-distinct destination can select the latest signed capture. -/
example (rc : ElabRec C) (scope : ElabScope) (memo : CallMemo) :
    let after : ECtx := [("se8", .val .int 8), ("se7", .val .uint 256), ("se08", .val .int 8)]
    elabStmt1With C rc (.assign (.name "se08") (.name "se8")) scope (after, 9) memo =
      .ok (([SStmt.of after.toNCtx (.assignLocal .here (.simple (.local .here)))],
        (after, 9)), memo) := by
  dsimp only
  rw [ProducerPower.writeback_after_signed_captures C [("se08", .val .int 8)]
    "se08" "se7" "se8" 8 8 9 [] rfl rfl rfl .here rfl rfl rc scope memo]
  rfl

/-- A parsed collision with the first capture retains the exact type refusal. -/
example (rc : ElabRec C) (scope : ElabScope) (memo : CallMemo) :
    elabStmt1With C rc (.assign (.name "se07") (.name "se8")) scope
      ([("se8", .val .int 8), ("se7", .val .uint 256), ("se07", .val .int 8)], 9) memo =
      .error "a int where a uint is expected" := by
  rw [ProducerPower.writeback_after_signed_captures C [("se07", .val .int 8)]
    "se07" "se7" "se8" 8 8 9 [] rfl rfl rfl .here rfl rfl rc scope memo]
  rfl

/-- Width refusal precedes the parsed unsigned-destination collision. -/
example (rc : ElabRec C) (scope : ElabScope) (memo : CallMemo) :
    elabStmt1With C rc (.assign (.name "se07") (.name "se8")) scope
      ([("se8", .val .int 16), ("se7", .val .uint 256), ("se07", .val .int 8)], 9) memo =
      .error "a int16 where a int8 is expected: write int8(…)" := by
  rw [ProducerPower.writeback_after_signed_captures C [("se07", .val .int 8)]
    "se07" "se7" "se8" 8 16 9 [] rfl rfl rfl .here rfl rfl rc scope memo]
  rfl

#print axioms ProducerPower.writeback_after_signed_captures
/-- Successful composed captures and writeback retain three statements and complete state. -/
example (rc : ElabRec C) (scope : ElabScope) (memo : CallMemo) :
    ((do
      let (captures, result) ← (do
        let (P, word) ← castCapture C "uint" (.name "a")
        let (Q, result) ← castCapture C (tyName .int 8)
          (.binop .powW word (.name "b"))
        pure (P ++ Q, result) : ElabM (SProg C × RawExpr))
      let writeback ← elabStmt1With C rc (.assign (.name "z") result)
      pure (captures ++ writeback) : ElabM (SProg C)) scope ([("z", .val .int 8), ("a", .val .int 8), ("b", .val .uint 8)], 7) memo).map (fun ((code, st), m) => ((code.length, st), m)) =
      .ok ((3, ([("se8", .val .int 8), ("se7", .val .uint 256),
        ("z", .val .int 8), ("a", .val .int 8), ("b", .val .uint 8)], 9)), memo) := by
  rw [ProducerPower.capture_writeback_run C [("z", .val .int 8), ("a", .val .int 8), ("b", .val .uint 8)]
    "z" "a" "b" 8 8 7 [] [] (by decide) rfl rfl
    (.there .here) .here rfl rfl rfl rfl (.there (.there .here)) rfl rfl rc scope memo]
  rfl

/-- Second-allocation failure propagates through the full composition. -/
example (rc : ElabRec C) (scope : ElabScope) (memo : CallMemo) :
    (do
      let (captures, result) ← (do
        let (P, word) ← castCapture C "uint" (.name "a")
        let (Q, result) ← castCapture C (tyName .int 8)
          (.binop .powW word (.name "se8"))
        pure (P ++ Q, result) : ElabM (SProg C × RawExpr))
      let writeback ← elabStmt1With C rc (.assign (.name "z") result)
      pure (captures ++ writeback) : ElabM (SProg C)) scope ([("z", .val .int 8), ("a", .val .int 8), ("se8", .val .uint 8)], 7) memo =
      .error "se8 is already declared, or names a state variable" := by
  rw [ProducerPower.capture_writeback_run C [("z", .val .int 8), ("a", .val .int 8), ("se8", .val .uint 8)]
    "z" "a" "se8" 8 8 7 [] [] (by decide) rfl rfl
    (.there .here) .here rfl rfl rfl rfl (.there (.there .here)) rfl rfl rc scope memo]
  rfl

/-- The composed action retains narrow writeback refusal after both captures. -/
example (rc : ElabRec C) (scope : ElabScope) (memo : CallMemo) :
    (do
      let (captures, result) ← (do
        let (P, word) ← castCapture C "uint" (.name "a")
        let (Q, result) ← castCapture C (tyName .int 16)
          (.binop .powW word (.name "b"))
        pure (P ++ Q, result) : ElabM (SProg C × RawExpr))
      let writeback ← elabStmt1With C rc (.assign (.name "z") result)
      pure (captures ++ writeback) : ElabM (SProg C)) scope ([("z", .val .int 8), ("a", .val .int 16), ("b", .val .uint 8)], 7) memo =
      .error "a int16 where a int8 is expected: write int8(…)" := by
  rw [ProducerPower.capture_writeback_run C [("z", .val .int 8), ("a", .val .int 16), ("b", .val .uint 8)]
    "z" "a" "b" 16 8 7 [] [] (by decide) rfl rfl
    (.there .here) .here rfl rfl rfl rfl (.there (.there .here)) rfl rfl rc scope memo]
  rfl

/-- The composed action retains parsed destination collision refusal. -/
example (rc : ElabRec C) (scope : ElabScope) (memo : CallMemo) :
    (do
      let (captures, result) ← (do
        let (P, word) ← castCapture C "uint" (.name "a")
        let (Q, result) ← castCapture C (tyName .int 8)
          (.binop .powW word (.name "b"))
        pure (P ++ Q, result) : ElabM (SProg C × RawExpr))
      let writeback ← elabStmt1With C rc (.assign (.name "se07") result)
      pure (captures ++ writeback) : ElabM (SProg C)) scope ([("se07", .val .int 8), ("a", .val .int 8), ("b", .val .uint 8)], 7) memo =
      .error "a int where a uint is expected" := by
  rw [ProducerPower.capture_writeback_run C [("se07", .val .int 8), ("a", .val .int 8), ("b", .val .uint 8)]
    "se07" "a" "b" 8 8 7 [] [] (by decide) rfl rfl
    (.there .here) .here rfl rfl rfl rfl (.there (.there .here)) rfl rfl rc scope memo]
  rfl

#print axioms ProducerPower.capture_writeback_run
/-- A raw-distinct destination selecting the latest capture retains three statements and complete elaboration state. -/
example (rc : ElabRec C) (scope : ElabScope) (memo : CallMemo) :
    ((do
      let (captures, result) ← (do
        let (P, word) ← castCapture C "uint" (.name "a")
        let (Q, result) ← castCapture C (tyName .int 8)
          (.binop .powW word (.name "b"))
        pure (P ++ Q, result) : ElabM (SProg C × RawExpr))
      let writeback ← elabStmt1With C rc (.assign (.name "se08") result)
      pure (captures ++ writeback) : ElabM (SProg C)) scope ([("se08", .val .int 8), ("a", .val .int 8), ("b", .val .uint 8)], 7) memo).map (fun ((code, st), m) => ((code.length, st), m)) =
      .ok ((3, ([("se8", .val .int 8), ("se7", .val .uint 256),
        ("se08", .val .int 8), ("a", .val .int 8), ("b", .val .uint 8)], 9)), memo) := by
  rw [ProducerPower.capture_writeback_run C [("se08", .val .int 8), ("a", .val .int 8), ("b", .val .uint 8)]
    "se08" "a" "b" 8 8 7 [] [] (by decide) rfl rfl
    (.there .here) .here rfl rfl rfl rfl (.there (.there .here)) rfl rfl rc scope memo]
  rfl

#print axioms ProducerPower.capture_writeback_chain
private def wordEnum : Contract := { vars := [], enums := [("uint", ["A"])] }
private def resultEnum : Contract := { vars := [], enums := [("int8", ["A"])] }

/-- The actual transparent arm refuses a signed operand when an enum shadows
uint. This is not a trace of the opaque public ordinary-call fallback. -/
example (scope : ElabScope) (memo : CallMemo) :
    hoistWith wordEnum (elabRecCore wordEnum ()) (.call "uint" [.name "a"])
      scope ([("a", .val .int 8)], 7) memo =
      .error "a int where a uint is expected" := by
  rw [ProducerPower.base_conversion_arm_run wordEnum [("a", .val .int 8)]
    "a" 8 7 [] rfl .here rfl rfl scope memo]
  rfl

/-- Enum refusal precedes the fresh-name refusal that the integer cast would
otherwise produce for se7 at counter7. -/
example (scope : ElabScope) (memo : CallMemo) :
    hoistWith wordEnum (elabRecCore wordEnum ()) (.call "uint" [.name "se7"])
      scope ([("se7", .val .int 8)], 7) memo =
      .error "a int where a uint is expected" := by
  rw [ProducerPower.base_conversion_arm_run wordEnum [("se7", .val .int 8)]
    "se7" 8 7 [] rfl .here rfl rfl scope memo]
  rfl

/-- Without an enum collision, the selected arm derives one declaration and
its complete state for arbitrary raw signed widths. -/
example (width : Nat) (scope : ElabScope) (memo : CallMemo) :
    hoistWith C (elabRecCore C ()) (.call "uint" [.name "a"])
      scope ([("a", .val .int width)], 7) memo =
      .ok ((([SStmt.of (ECtx.toNCtx [("a", .val .int width)])
        (.declLocal .uint (.fresh "se" 7)
          (some (.unop .toUint rfl rfl (.simple (.local .here)))))], .name "se7"),
        ([("se7", .val .uint 256), ("a", .val .int width)], 8)), memo) := by
  rw [ProducerPower.base_conversion_arm_run C [("a", .val .int width)]
    "a" width 7 [] rfl .here rfl rfl scope memo]
  rfl

/-- An enum named int8 selects the enum capture of the actual wrapping power,
including the operand alias, rather than the signed integer capture. -/
example (scope : ElabScope) (memo : CallMemo) :
    hoistWith resultEnum (elabRecCore resultEnum ())
      (.call (tyName .int 8) [.binop .powW (.name "a") (.name "a")])
      scope ([("a", .val .uint 8)], 7) memo =
    enumCapture resultEnum 1 (.binop .powW (.name "a") (.name "a"))
      scope ([("a", .val .uint 8)], 7) memo := by
  rw [ProducerPower.hoist_signed_power_arm resultEnum 8 (by decide)]
  rfl

/-- Every originally supported signed width retains the integer capture when
there is no enum collision; arbitrary names, locals, counter and memo remain. -/
example (width : Nat) (valid : width % 8 = 0 ∧ 8 ≤ width ∧ width ≤ 256)
    (base exponent : String) (scope : ElabScope) (names : ECtx) (counter : Nat)
    (memo : CallMemo) :
    hoistWith C (elabRecCore C ())
      (.call (tyName .int width) [.binop .powW (.name base) (.name exponent)])
      scope (names, counter) memo =
    castCapture C (tyName .int width) (.binop .powW (.name base) (.name exponent))
      scope (names, counter) memo := by
  rw [ProducerPower.hoist_signed_power_arm C width valid]
  rfl

#print axioms ProducerPower.hoist_uint_name_arm
#print axioms ProducerPower.hoist_signed_conversion_arm
#print axioms ProducerPower.base_conversion_arm_run
#print axioms ProducerPower.hoist_signed_power_arm
/-- A refusing observation callback identifies the exact narrow generated
syntax passed by actual preprocessing; it does not assert public acceptance. -/
example (rc : ElabRec C) (scope : ElabScope) (counter : Nat) (memo : CallMemo)
    (rd ra rb : List (String × Nat)) :
    let observer : ElabRec C := { rc with hoistStmt := fun s => match s with
      | .assign (.name "z") (.call "int8" [.binop .powW (.call "uint" [.name "a"]) (.name "b")]) =>
        throw "observed signed power syntax"
      | _ => throw "unexpected preprocessing syntax" }
    elabStmtPWith C observer (.assign (.name "z") (.binop .powW (.name "a") (.name "b")))
      {scope with unchecked := true}
      ([("z", .val .int 8 rd), ("a", .val .int 8 ra), ("b", .val .uint 8 rb)], counter) memo =
      .error "observed signed power syntax" := by
  dsimp only
  rw [ProducerPower.preprocess_signed_power C _
    [("z", .val .int 8 rd), ("a", .val .int 8 ra), ("b", .val .uint 8 rb)]
    "z" "a" "b" 8 8 8 rd ra rb counter {scope with unchecked := true} memo rfl rfl rfl rfl]
  rfl

/-- The full-width spelling and destination/base alias survive preprocessing
with arbitrary metadata and all other scope fields. -/
example (rc : ElabRec C) (scope : ElabScope) (counter : Nat) (memo : CallMemo)
    (rows rb : List (String × Nat)) :
    let observer : ElabRec C := { rc with hoistStmt := fun s => match s with
      | .assign (.name "a") (.call "int" [.binop .powW (.call "uint" [.name "a"]) (.name "b")]) =>
        throw "observed aliased full-width power"
      | _ => throw "unexpected preprocessing syntax" }
    elabStmtPWith C observer (.assign (.name "a") (.binop .powW (.name "a") (.name "b")))
      {scope with unchecked := true}
      ([("a", .val .int 256 rows), ("b", .val .uint 8 rb)], counter) memo =
      .error "observed aliased full-width power" := by
  dsimp only
  rw [ProducerPower.preprocess_signed_power C _
    [("a", .val .int 256 rows), ("b", .val .uint 8 rb)]
    "a" "a" "b" 256 256 8 rows rows rb counter {scope with unchecked := true} memo rfl rfl rfl rfl]
  rfl

#print axioms ProducerPower.preprocess_signed_power
/-- A state-effect observation callback checks wrapping respelling and both
scope flags. The real branch restores caller locals while retaining the body's
code, counter and arbitrary memo. This is not a public-body acceptance claim. -/
example (rc : ElabRec C) (scope : ElabScope) (names introduced : ECtx)
    (counter next : Nat) (memo changed : CallMemo) (code : SProg C) :
    let observe : RawStmt → ElabM (SProg C) := fun s => do
      let sc ← read
      if sc.unchecked && !sc.top then
        match s with
        | .assign (.name "a") (.binop .powW (.name "a") (.name "b")) =>
          set (introduced, next)
          modifyThe CallMemo fun _ => changed
          pure code
        | _ => throw "unexpected unchecked syntax"
      else throw "unexpected unchecked scope"
    elabStmt1With C {rc with elabBranch := elabBranchWith C observe}
      (.unchecked [.assign (.name "a") (.binop .pow (.name "a") (.name "b"))])
      scope (names, counter) memo = .ok ((code, (names, next)), changed) := by
  dsimp only
  rw [ProducerPower.unchecked_power_branch]
  change Except.ok ((code ++ [], (names, next)), changed) = _
  rw [List.append_nil]

/-- A branch failure propagates exactly, even after the callback changes both
state layers. Except failure exposes no state snapshot to restore or compare. -/
example (rc : ElabRec C) (scope : ElabScope) (names introduced : ECtx)
    (counter next : Nat) (memo changed : CallMemo) (err : String) :
    let fail : RawStmt → ElabM (SProg C) := fun _ => do
      set (introduced, next)
      modifyThe CallMemo fun _ => changed
      throw err
    elabStmt1With C {rc with elabBranch := elabBranchWith C fail}
      (.unchecked [.assign (.name "a") (.binop .pow (.name "a") (.name "b"))])
      scope (names, counter) memo = .error err := by
  dsimp only
  rw [ProducerPower.unchecked_power_branch]
  rfl

#print axioms ProducerPower.entry_raw
#print axioms ProducerPower.unchecked_power_branch
#print axioms ProducerPower.unchecked_power_arm
/-- Actual checked int8 readback maps the word result 2^7 to -128. -/
example :
    let names : NCtx := ECtx.toNCtx [("a", .val .uint 256), ("b", .val .uint 256)]
    let state := ((State.init C).push (t := .val .uint) ⟨7, by decide⟩).push
      (t := .val .uint) ⟨2, by decide⟩
    (check C names .int (signedAt 8 (.binop .powW (.name "a") (.name "b")))).map
      (fun value => value.evalT state) = .ok (.ok ⟨-128, by decide⟩) := by
  dsimp only
  rw [ProducerPower.signed_power_check_eval C
    (ECtx.toNCtx [("a", .val .uint 256), ("b", .val .uint 256)]) "a" "b" 8 (by decide)
    .here (.there .here) rfl rfl rfl rfl]
  rfl

/-- The same word result remains positive in the checked full-width readback. -/
example :
    let names : NCtx := ECtx.toNCtx [("a", .val .uint 256), ("b", .val .uint 256)]
    let state := ((State.init C).push (t := .val .uint) ⟨7, by decide⟩).push
      (t := .val .uint) ⟨2, by decide⟩
    (check C names .int (signedAt 256 (.binop .powW (.name "a") (.name "b")))).map
      (fun value => value.evalT state) = .ok (.ok ⟨128, by decide⟩) := by
  dsimp only
  rw [ProducerPower.signed_power_check_eval C
    (ECtx.toNCtx [("a", .val .uint 256), ("b", .val .uint 256)]) "a" "b" 256 (by decide)
    .here (.there .here) rfl rfl rfl rfl]
  rfl

/-- Checked signed readback retains parsed-name collision behavior; this is
an intrinsic evaluation control, not a Source correspondence assertion. -/
example :
    (check C collisionEC.toNCtx .int
      (signedAt 8 (.binop .powW (.name "se1") (.name "b")))).map
      (fun value => value.evalT collisionTarget) = .ok (.ok ⟨4, by decide⟩) := by
  rw [ProducerPower.signed_power_check_eval C collisionEC.toNCtx "se1" "b" 8 (by decide)
    (.there .here) (.there (.there (.there .here))) rfl rfl rfl rfl]
  rfl

#print axioms ProducerPower.signed_power_check_eval
/-- Actual preprocessing/checking supports every unsigned base width and an
independently sized exponent, preserving arbitrary base metadata. -/
example (width bits : Nat) (valid : width % 8 = 0 ∧ 8 ≤ width ∧ width ≤ 256)
    (rows : List (String × Nat)) :
    let names : ECtx := [("a", .val .uint width rows), ("b", .val .uint bits)]
    (narrowPure C true names (.binop .powW (.name "a") (.name "b")) >>=
      check C names.toNCtx .uint) =
      .ok (Solidity.Lowering.G16.Arithmetic.TypedPower.value (UnsignedNarrowing.ty width valid)
        (.simple (.local .here)) (.simple (.local (.there .here)))) := by
  exact ProducerPower.unsigned_power_preprocess_check C
    [("a", .val .uint width rows), ("b", .val .uint bits)] width valid rows "a" "b"
    rfl .here (.there .here) rfl rfl rfl rfl

/-- A single local may be both operands at every supported unsigned width;
no distinctness premise is introduced by checking or preprocessing. -/
example (width : Nat) (valid : width % 8 = 0 ∧ 8 ≤ width ∧ width ≤ 256)
    (rows : List (String × Nat)) :
    let names : ECtx := [("a", .val .uint width rows)]
    (narrowPure C true names (.binop .powW (.name "a") (.name "a")) >>=
      check C names.toNCtx .uint) =
      .ok (Solidity.Lowering.G16.Arithmetic.TypedPower.value (UnsignedNarrowing.ty width valid)
        (.simple (.local .here)) (.simple (.local .here))) := by
  exact ProducerPower.unsigned_power_preprocess_check C
    [("a", .val .uint width rows)] width valid rows "a" "a"
    rfl .here .here rfl rfl rfl rfl

/-- Parsed-name collision still selects the earlier intrinsic slot. This does
not assert correspondence with exact Source spelling. -/
example :
    (narrowPure C true collisionEC (.binop .powW (.name "se1") (.name "b")) >>=
      check C collisionEC.toNCtx .uint) =
      .ok (Solidity.Lowering.G16.Arithmetic.TypedPower.value (UnsignedNarrowing.ty 8 (by decide))
        (.simple (.local (.there .here)))
        (.simple (.local (.there (.there (.there .here)))))) := by
  exact ProducerPower.unsigned_power_preprocess_check C collisionEC 8 (by decide) []
    "se1" "b" rfl _ _ rfl rfl rfl rfl

#print axioms ProducerPower.unsigned_power_check
#print axioms ProducerPower.unsigned_power_preprocess_check
/-- Actual checked signed readback retains the aliased zero-exponent case: 0^0 = 1. -/
example {E : Source.Env} (G : Source.Glob E) (F : Source.Fr) (st : Source.St E) :
    let names := ECtx.toNCtx [("x", .val .uint 256)]
    let state := (State.init C).push (t := .val .uint) ⟨0, by decide⟩
    (check C names .int (signedAt 8 (.binop .powW (.name "x") (.name "x")))).map
      (fun value => value.evalT state) = .ok (.ok ⟨1, by decide⟩) := by
  dsimp only
  rw [ProducerPower.signed_power_check_result G F st C
    (ECtx.toNCtx [("x", .val .uint 256)]) "x" "x" 8 (by decide) 8 (by decide)
    .here .here rfl rfl rfl rfl _ 0 0 (by decide) (by decide) rfl rfl]
  rfl

/-- The captured word representation of -1 squares to signed 1 after actual checking. -/
example {E : Source.Env} (G : Source.Glob E) (F : Source.Fr) (st : Source.St E) :
    let names := ECtx.toNCtx [("x", .val .uint 256), ("y", .val .uint 8)]
    let state := ((State.init C).push (t := .val .uint) ⟨2, by decide⟩).push
      (t := .val .uint) ⟨Semantics.uintBound - 1, by decide⟩
    (check C names .int (signedAt 8 (.binop .powW (.name "x") (.name "y")))).map
      (fun value => value.evalT state) = .ok (.ok ⟨1, by decide⟩) := by
  dsimp only
  rw [ProducerPower.signed_power_check_result G F st C
    (ECtx.toNCtx [("x", .val .uint 256), ("y", .val .uint 8)]) "x" "y"
    8 (by decide) 8 (by decide) .here (.there .here) rfl rfl rfl rfl _
    (Semantics.uintBound - 1) 2 (by decide) (by decide) rfl rfl]
  rfl

/-- Odd power of the same captured word reads back as -1 at the full signed width. -/
example {E : Source.Env} (G : Source.Glob E) (F : Source.Fr) (st : Source.St E) :
    let names := ECtx.toNCtx [("x", .val .uint 256), ("y", .val .uint 8)]
    let state := ((State.init C).push (t := .val .uint) ⟨3, by decide⟩).push
      (t := .val .uint) ⟨Semantics.uintBound - 1, by decide⟩
    (check C names .int (signedAt 256 (.binop .powW (.name "x") (.name "y")))).map
      (fun value => value.evalT state) = .ok (.ok ⟨-1, by decide⟩) := by
  dsimp only
  rw [ProducerPower.signed_power_check_result G F st C
    (ECtx.toNCtx [("x", .val .uint 256), ("y", .val .uint 8)]) "x" "y"
    256 (by decide) 8 (by decide) .here (.there .here) rfl rfl rfl rfl _
    (Semantics.uintBound - 1) 3 (by decide) (by decide) rfl rfl]
  rfl

#print axioms ProducerPower.signed_power_check_result
/-- The nonalias exponent reads the original slot after the explicit word push. No public capture receipt is assumed. -/
example {E : Source.Env} (G : Source.Glob E) (F : Source.Fr) (st : Source.St E) :
    let names := ECtx.toNCtx [("se7", .val .uint 256), ("b", .val .uint 8)]
    let state := ((State.init C).push (t := .val .uint) ⟨2, by decide⟩).push
      (t := .val .uint) ⟨3, by decide⟩
    (check C names .int (signedAt 8 (.binop .powW (.name "se7") (.name "b")))).map
      (fun value => value.evalT state) = .ok (.ok ⟨9, by decide⟩) := by
  dsimp only
  erw [ProducerPower.signed_power_check_result G F st C
    (ECtx.toNCtx [("se7", .val .uint 256), ("b", .val .uint 8)]) "se7" "b"
    8 (by decide) 8 (by decide) .here (.there .here) rfl rfl rfl rfl _
    3 2 (by decide) (by decide) rfl rfl]
  rfl

/-- A parsed-equal exponent reads the new capture: 3^3 replaces the original 3^2. No public capture receipt is assumed. -/
example {E : Source.Env} (G : Source.Glob E) (F : Source.Fr) (st : Source.St E) :
    let names := ECtx.toNCtx [("se7", .val .uint 256), ("se07", .val .uint 8)]
    let state := ((State.init C).push (t := .val .uint) ⟨2, by decide⟩).push
      (t := .val .uint) ⟨3, by decide⟩
    (check C names .int (signedAt 8 (.binop .powW (.name "se7") (.name "se07")))).map
      (fun value => value.evalT state) = .ok (.ok ⟨27, by decide⟩) := by
  dsimp only
  erw [ProducerPower.signed_power_check_result G F st C
    (ECtx.toNCtx [("se7", .val .uint 256), ("se07", .val .uint 8)]) "se7" "se07"
    8 (by decide) 256 (by decide) .here .here rfl rfl rfl rfl _
    3 3 (by decide) (by decide) rfl rfl]
  rfl

/-- The redirected exponent may exceed its original uint8 range; the captured word remains uint256. No public capture receipt is assumed. -/
example {E : Source.Env} (G : Source.Glob E) (F : Source.Fr) (st : Source.St E) :
    let names := ECtx.toNCtx [("se7", .val .uint 256), ("se07", .val .uint 8)]
    let state := ((State.init C).push (t := .val .uint) ⟨1, by decide⟩).push
      (t := .val .uint) ⟨256, by decide⟩
    (check C names .int (signedAt 8 (.binop .powW (.name "se7") (.name "se07")))).map
      (fun value => value.evalT state) = .ok (.ok ⟨0, by decide⟩) := by
  dsimp only
  erw [ProducerPower.signed_power_check_result G F st C
    (ECtx.toNCtx [("se7", .val .uint 256), ("se07", .val .uint 8)]) "se7" "se07"
    8 (by decide) 256 (by decide) .here .here rfl rfl rfl rfl _
    256 256 (by decide) (by decide) rfl rfl]
  have residue : (256 : Int)^256 % 256 = 0 := by
    calc
      (256 : Int)^256 % 256 = ((256 : Int)^255 * 256) % 256 :=
        congrArg (fun n : Int => n % 256) (Int.pow_succ 256 255)
      _ = 0 := by rw [Int.mul_emod, Int.emod_self, Int.mul_zero, Int.zero_emod]
  have normalized : (SignedWidthCasts.ty 8 (by decide)).wrap ((256 : Int)^256) = 0 := by
    rw [SignedWidthCasts.wrap_eq]
    change (if (256 : Int)^256 % 256 < 128 then (256 : Int)^256 % 256
      else (256 : Int)^256 % 256 - 256) = 0
    rw [residue]
    rfl
  have lifted (n : Int) (zero : (SignedWidthCasts.ty 8 (by decide)).wrap n = 0) :
      integerValue (SignedWidthCasts.ty 8 (by decide))
        ((SignedWidthCasts.ty 8 (by decide)).wrap n)
        ((SignedWidthCasts.ty 8 (by decide)).wrap_mem n) = (⟨0, by decide⟩ : PrimTy.int.Denote) :=
    Subtype.ext zero
  exact congrArg Except.ok (congrArg Except.ok (lifted _ normalized))

#print axioms ProducerPower.signed_readback_after_word

/-- For `unchecked { z = a ** b; }` with int8 base -3 and uint8 exponent 3,
the actual signed-to-word conversion feeds the pushed-state checker and returns
-27 over any prior context and state. The explicit push is not a public capture
receipt. All three error layers remain. -/
example {E : Source.Env} (G : Source.Glob E) (F : Source.Fr) (st : Source.St E)
    (outer : ECtx) (prior : State C outer.toNCtx.ctx) :
    let names : ECtx := (("a", .val .int 8) :: ("b", .val .uint 8) :: outer)
    let state : State C names.toNCtx.ctx :=
      (prior.push (t := .val .uint) ⟨3, by decide⟩).push
        (t := .val .int) ⟨-3, by decide⟩
    ((Val.unop .toUint rfl rfl (.simple (.local .here))).evalT state).map
      (fun word =>
        (check C (ECtx.toNCtx (("se7", .val .uint 256) :: names)) .int
          (signedAt 8 (.binop .powW (.name "se7") (.name "b")))).map
          (fun value => value.evalT (state.push (t := .val .uint) word))) =
      .ok (.ok (.ok ⟨-27, by decide⟩)) := by
  dsimp only
  rw [WordCasts.to_uint_run _ _ (-3) (by decide) rfl]
  have checked := ProducerPower.signed_readback_after_word G F st C
    (("a", .val .int 8) :: ("b", .val .uint 8) :: outer) "b" 7 8 8 (by decide) (by decide)
    (.there .here) rfl rfl
    ((prior.push (t := .val .uint) ⟨3, by decide⟩).push
      (t := .val .int) ⟨-3, by decide⟩)
    (Source.IntTy.u256.wrap (-3)) 3 (Source.IntTy.u256.wrap_mem (-3)) (by decide) rfl
  exact congrArg Except.ok checked

#print axioms ProducerPower.signed_power_conversion

/-- For signed full-word `a = -1`, actual conversion and checked `a ** 2`
return 1 over any prior state. The explicit push is not a public capture receipt. -/
example {E : Source.Env} (G : Source.Glob E) (F : Source.Fr) (st : Source.St E)
    (outer : ECtx) (prior : State C outer.toNCtx.ctx) :
    let names : ECtx := ("a", .val .int 256) :: ("b", .val .uint 8) :: outer
    let state : State C names.toNCtx.ctx :=
      (prior.push (t := .val .uint) ⟨2, by decide⟩).push (t := .val .int) ⟨-1, by decide⟩
    ((Val.unop .toUint rfl rfl (.simple (.local .here))).evalT state).map
      (fun word =>
        (check C (ECtx.toNCtx (("se7", .val .uint 256) :: names)) .int
          (signedAt 256 (.binop .powW (.name "se7") (.name "b")))).map
          (fun value => value.evalT (state.push (t := .val .uint) word))) =
      .ok (.ok (.ok ⟨1, by decide⟩)) := by
  dsimp only
  erw [ProducerPower.signed_conversion_readback G F st C
    (("a", .val .int 256) :: ("b", .val .uint 8) :: outer) "b" 7 256 8
    (by decide) (by decide) .here (.there .here) rfl rfl _ (-1) 2
    (by decide) (by decide) rfl rfl]
  rfl

/-- For signed `a = 3`, a parsed-equal exponent name redirects checked readback
from the caller's 2 to the converted 3, giving 27. No public capture is assumed. -/
example {E : Source.Env} (G : Source.Glob E) (F : Source.Fr) (st : Source.St E)
    (outer : ECtx) (prior : State C outer.toNCtx.ctx) :
    let names : ECtx := ("a", .val .int 8) :: ("se07", .val .uint 8) :: outer
    let state : State C names.toNCtx.ctx :=
      (prior.push (t := .val .uint) ⟨2, by decide⟩).push (t := .val .int) ⟨3, by decide⟩
    ((Val.unop .toUint rfl rfl (.simple (.local .here))).evalT state).map
      (fun word =>
        (check C (ECtx.toNCtx (("se7", .val .uint 256) :: names)) .int
          (signedAt 8 (.binop .powW (.name "se7") (.name "se07")))).map
          (fun value => value.evalT (state.push (t := .val .uint) word))) =
      .ok (.ok (.ok ⟨27, by decide⟩)) := by
  dsimp only
  erw [ProducerPower.signed_conversion_readback G F st C
    (("a", .val .int 8) :: ("se07", .val .uint 8) :: outer) "se07" 7 8 8
    (by decide) (by decide) .here (.there .here) rfl rfl _ 3 2
    (by decide) (by decide) rfl rfl]
  rfl

#print axioms ProducerPower.signed_conversion_readback

/-- Shared actual primitive-action/placement/execution fixture for the controls below. -/
private def executeCaptures (destination exponent : String)
    (rc : ElabRec C) (scope : ElabScope) (memo : CallMemo) (state : State C []) :
    Except String (Except String (TRes (Sigma (Out C state.H))) × (ECtx × Nat) × CallMemo) :=
    let names : ECtx := [(destination, .val .int 8), ("a", .val .int 8), (exponent, .val .uint 8)]
    let before : State C names.toNCtx.ctx :=
      ((state.push (t := .val .uint) ⟨2, by decide⟩).push (t := .val .int) ⟨3, by decide⟩).push
        (t := .val .int) ⟨0, by decide⟩
    ((do
      let (captures, result) ← (do
        let (P, word) ← castCapture C "uint" (.name "a")
        let (Q, result) ← castCapture C (tyName .int 8)
          (.binop .powW word (.name exponent))
        pure (P ++ Q, result) : ElabM (SProg C × RawExpr))
      let writeback ← elabStmt1With C rc (.assign (.name destination) result)
      pure (captures ++ writeback) : ElabM (SProg C)) scope (names, 7) memo).map
        (fun (receipt : (SProg C × (ECtx × Nat)) × CallMemo) =>
          let ((P, snapshot), cache) := receipt;
          ((SProg.chain names.toNCtx.names names.toNCtx.ctx P).map
            (fun (packed : Sigma (Prog C names.toNCtx.ctx)) => (packed.2.run before).map
              (fun output => (⟨packed.1, output⟩ : Sigma (Out C before.H)))), snapshot, cache))

/-- Original destination receives the executed result and retains both captures. -/
example (rc : ElabRec C) (scope : ElabScope) (memo : CallMemo) (state : State C []) :
    let names : ECtx := [("z", .val .int 8), ("a", .val .int 8), ("b", .val .uint 8)]
    let before : State C names.toNCtx.ctx :=
      ((state.push (t := .val .uint) ⟨2, by decide⟩).push (t := .val .int) ⟨3, by decide⟩).push
        (t := .val .int) ⟨0, by decide⟩
    executeCaptures "z" "b" rc scope memo state =
      .ok (.ok (.ok ⟨.val .int :: .val .uint :: names.toNCtx.ctx,
        ⟨((before.setLocal .here ⟨9, by decide⟩).push (t := .val .uint) ⟨3, by decide⟩).push
          (t := .val .int) ⟨9, by decide⟩, List.prefix_refl _⟩⟩),
        ([("se8", .val .int 8), ("se7", .val .uint 256)] ++ names, 9), memo) := by
  dsimp only [executeCaptures]
  rw [ProducerPower.capture_writeback_execute C [("z", .val .int 8), ("a", .val .int 8), ("b", .val .uint 8)]
    "z" "a" "b" 8 8 7 [] [] (by decide) rfl rfl
    (.there .here) .here rfl rfl rfl rfl (.there (.there .here)) rfl rfl rc scope memo]
  rfl

/-- Parsed exponent and newest-destination aliases execute with the complete original state retained. -/
example (rc : ElabRec C) (scope : ElabScope) (memo : CallMemo) (state : State C []) :
    let names : ECtx := [("se08", .val .int 8), ("a", .val .int 8), ("se07", .val .uint 8)]
    let before : State C names.toNCtx.ctx :=
      ((state.push (t := .val .uint) ⟨2, by decide⟩).push (t := .val .int) ⟨3, by decide⟩).push
        (t := .val .int) ⟨0, by decide⟩
    executeCaptures "se08" "se07" rc scope memo state =
      .ok (.ok (.ok ⟨.val .int :: .val .uint :: names.toNCtx.ctx,
        ⟨(before.push (t := .val .uint) ⟨3, by decide⟩).push
          (t := .val .int) ⟨27, by decide⟩, List.prefix_refl _⟩⟩),
        ([("se8", .val .int 8), ("se7", .val .uint 256)] ++ names, 9), memo) := by
  dsimp only [executeCaptures]
  rw [ProducerPower.capture_writeback_execute C [("se08", .val .int 8), ("a", .val .int 8), ("se07", .val .uint 8)]
    "se08" "a" "se07" 8 8 7 [] [] (by decide) rfl rfl
    (.there .here) .here rfl rfl rfl rfl (.there (.there .here)) rfl rfl rc scope memo]
  rfl

/-- The earlier capture collision remains an elaboration error before execution. -/
example (rc : ElabRec C) (scope : ElabScope) (memo : CallMemo) (state : State C []) :
    let names : ECtx := [("se07", .val .int 8), ("a", .val .int 8), ("b", .val .uint 8)]
    let before : State C names.toNCtx.ctx :=
      ((state.push (t := .val .uint) ⟨2, by decide⟩).push (t := .val .int) ⟨3, by decide⟩).push
        (t := .val .int) ⟨0, by decide⟩
    executeCaptures "se07" "b" rc scope memo state =
      (.error "a int where a uint is expected" : Except String
      (Except String (TRes (Sigma (Out C before.H))) × (ECtx × Nat) × CallMemo)) := by
  dsimp only [executeCaptures]
  rw [ProducerPower.capture_writeback_execute C [("se07", .val .int 8), ("a", .val .int 8), ("b", .val .uint 8)]
    "se07" "a" "b" 8 8 7 [] [] (by decide) rfl rfl
    (.there .here) .here rfl rfl rfl rfl (.there (.there .here)) rfl rfl rc scope memo]
  rfl

/-- Second freshness refusal prevents placement and execution. -/
example (rc : ElabRec C) (scope : ElabScope) (memo : CallMemo) (state : State C []) :
    let names : ECtx := [("z", .val .int 8), ("a", .val .int 8), ("se8", .val .uint 8)]
    let before : State C names.toNCtx.ctx :=
      ((state.push (t := .val .uint) ⟨2, by decide⟩).push (t := .val .int) ⟨3, by decide⟩).push
        (t := .val .int) ⟨0, by decide⟩
    executeCaptures "z" "se8" rc scope memo state =
      (.error "se8 is already declared, or names a state variable" : Except String
      (Except String (TRes (Sigma (Out C before.H))) × (ECtx × Nat) × CallMemo)) := by
  dsimp only [executeCaptures]
  rw [ProducerPower.capture_writeback_execute C [("z", .val .int 8), ("a", .val .int 8), ("se8", .val .uint 8)]
    "z" "a" "se8" 8 8 7 [] [] (by decide) rfl rfl
    (.there .here) .here rfl rfl rfl rfl (.there (.there .here)) rfl rfl rc scope memo]
  rfl

#print axioms ProducerPower.capture_writeback_execute

/-- Actual primitive-action fixture with supplied input values and widths. -/
private def powerResultFixture (destination exponent : String) (width destinationWidth : Nat)
    (u : PrimTy.int.Denote) (v : PrimTy.uint.Denote)
    (rc : ElabRec C) (scope : ElabScope) (memo : CallMemo) (state : State C []) :
    Except String (Except String (TRes (Sigma (Out C state.H))) × (ECtx × Nat) × CallMemo) :=
    let names : ECtx := [(destination, .val .int destinationWidth), ("a", .val .int width), (exponent, .val .uint 8)]
    let before : State C names.toNCtx.ctx :=
      ((state.push (t := .val .uint) v).push (t := .val .int) u).push
        (t := .val .int) ⟨0, by decide⟩
    ((do
      let (captures, result) ← (do
        let (P, word) ← castCapture C "uint" (.name "a")
        let (Q, result) ← castCapture C (tyName .int width)
          (.binop .powW word (.name exponent))
        pure (P ++ Q, result) : ElabM (SProg C × RawExpr))
      let writeback ← elabStmt1With C rc (.assign (.name destination) result)
      pure (captures ++ writeback) : ElabM (SProg C)) scope (names, 7) memo).map
        (fun (receipt : (SProg C × (ECtx × Nat)) × CallMemo) =>
          let ((P, snapshot), cache) := receipt;
          ((SProg.chain names.toNCtx.names names.toNCtx.ctx P).map
            (fun (packed : Sigma (Prog C names.toNCtx.ctx)) => (packed.2.run before).map
              (fun output => (⟨packed.1, output⟩ : Sigma (Out C before.H)))), snapshot, cache))

/-- The arithmetic receipt retains the full state for a negative full-word base . -/
example {E : Source.Env} (G : Source.Glob E) (F : Source.Fr) (st : Source.St E)
    (rc : ElabRec C) (scope : ElabScope) (memo : CallMemo) (state : State C []) :
    let names : ECtx := [("z", .val .int 256), ("a", .val .int 256), ("b", .val .uint 8)]
    let before : State C names.toNCtx.ctx :=
      ((state.push (t := .val .uint) ⟨3, by decide⟩).push (t := .val .int) ⟨-3, by decide⟩).push
        (t := .val .int) ⟨0, by decide⟩
    let word := integerValue .u256 (Source.IntTy.u256.wrap (-3))
      (Source.IntTy.u256.wrap_mem (-3))
    powerResultFixture "z" "b" 256 256 ⟨-3, by decide⟩ ⟨3, by decide⟩ rc scope memo state =
      .ok (.ok (.ok ⟨.val .int :: .val .uint :: names.toNCtx.ctx,
        ⟨((before.setLocal .here ⟨-27, by decide⟩).push (t := .val .uint) word).push
          (t := .val .int) ⟨-27, by decide⟩, List.prefix_refl _⟩⟩),
        ([("se8", .val .int 256), ("se7", .val .uint 256)] ++ names, 9), memo) := by
  dsimp only [powerResultFixture]
  rw [ProducerPower.capture_writeback_result G F st C [("z", .val .int 256), ("a", .val .int 256), ("b", .val .uint 8)]
    "z" "a" "b" 256 256 7 [] [] (by decide) rfl rfl
    (.there .here) .here rfl rfl rfl rfl (.there (.there .here)) rfl rfl rc scope memo _
    8 (by decide) (-3) 3 (by decide) (by decide) rfl rfl]
  rfl

/-- The arithmetic receipt retains the full state for both parsed aliases with signed wrap to zero . -/
example {E : Source.Env} (G : Source.Glob E) (F : Source.Fr) (st : Source.St E)
    (rc : ElabRec C) (scope : ElabScope) (memo : CallMemo) (state : State C []) :
    let names : ECtx := [("se08", .val .int 8), ("a", .val .int 8), ("se07", .val .uint 8)]
    let before : State C names.toNCtx.ctx :=
      ((state.push (t := .val .uint) ⟨2, by decide⟩).push (t := .val .int) ⟨4, by decide⟩).push
        (t := .val .int) ⟨0, by decide⟩
    let word := integerValue .u256 (Source.IntTy.u256.wrap 4)
      (Source.IntTy.u256.wrap_mem 4)
    powerResultFixture "se08" "se07" 8 8 ⟨4, by decide⟩ ⟨2, by decide⟩ rc scope memo state =
      .ok (.ok (.ok ⟨.val .int :: .val .uint :: names.toNCtx.ctx,
        ⟨(before.push (t := .val .uint) word).push
          (t := .val .int) ⟨0, by decide⟩, List.prefix_refl _⟩⟩),
        ([("se8", .val .int 8), ("se7", .val .uint 256)] ++ names, 9), memo) := by
  dsimp only [powerResultFixture]
  rw [ProducerPower.capture_writeback_result G F st C [("se08", .val .int 8), ("a", .val .int 8), ("se07", .val .uint 8)]
    "se08" "a" "se07" 8 8 7 [] [] (by decide) rfl rfl
    (.there .here) .here rfl rfl rfl rfl (.there (.there .here)) rfl rfl rc scope memo _
    8 (by decide) (4) 2 (by decide) (by decide) rfl rfl]
  rfl

/-- Actual operand bounds do not bypass the destination fit-check refusal. -/
example {E : Source.Env} (G : Source.Glob E) (F : Source.Fr) (st : Source.St E)
    (rc : ElabRec C) (scope : ElabScope) (memo : CallMemo) (state : State C []) :
    powerResultFixture "se07" "b" 16 8 ⟨-3, by decide⟩ ⟨3, by decide⟩ rc scope memo state =
      .error "a int16 where a int8 is expected: write int8(…)" := by
  dsimp only [powerResultFixture]
  rw [ProducerPower.capture_writeback_result G F st C
    [("se07", .val .int 8), ("a", .val .int 16), ("b", .val .uint 8)]
    "se07" "a" "b" 16 8 7 [] [] (by decide) rfl rfl
    (.there .here) .here rfl rfl rfl rfl (.there (.there .here)) rfl rfl rc scope memo _
    8 (by decide) (-3) 3 (by decide) (by decide) rfl rfl]
  rfl

#print axioms ProducerPower.capture_writeback_result

private def captureAliasLocals : List (String × Source.STy) :=
  [("se08", .int (SignedWidthCasts.ty 8 (by decide))),
    ("a", .int (SignedWidthCasts.ty 8 (by decide))), ("se07", .int u8)]

private def captureAliasTyped : ProducerPower.Locals source captureAliasLocals
    (SignedWidthCasts.ty 8 (by decide)) 8 (by decide) "se08" "a" "se07" :=
  ⟨0, 1, 2, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Source exact-name execution writes 16 for the alias fixture above, where
explicit primitive composition instead leaves the original destination at 0.
This diagnoses Source/primitive disagreement, not public producer selection. -/
example (G : Source.Glob source.env) (F : Source.Fr) (st : Source.St source.env) :
    (Source.execS G F 20 0 none (.block captureAliasTyped.derivation.toR)
      (.cons (.int 0 (by decide)) (.cons (.int 4 (by decide))
        (.cons (.int 2 (by decide)) .nil)))).run (.nil, st) =
      (.ok (.normal (.cons (.int 16 (by decide)) (.cons (.int 4 (by decide))
        (.cons (.int 2 (by decide)) .nil)))), (.nil, st)) := by
  rcases G with ⟨prog, pipeline, fixed, balance, code, callee, timestamp⟩
  cases pipeline <;> rfl

/-- The actual full-width unsigned assignment emits the selected slots and
preserves the complete compiler snapshot, including arbitrary memo contents. -/
example (rc : ElabRec C) (scope : ElabScope) (counter : Nat) (memo : CallMemo) :
    let names : ECtx := [("z", .val .uint 256), ("a", .val .uint 256), ("b", .val .uint 8)]
    (do
      let rhs ← narrowPure C true names (.binop .powW (.name "a") (.name "b"))
      elabStmt1With C rc (.assign (.name "z") rhs) scope (names, counter) memo) =
      .ok (([SStmt.of names.toNCtx (.assignLocal .here
        (Solidity.Lowering.G16.Arithmetic.TypedPower.value (UnsignedNarrowing.ty 256 (by decide))
          (.simple (.local (.there .here))) (.simple (.local (.there (.there .here))))))],
        (names, counter)), memo) := by
  dsimp only
  rw [ProducerPower.unsigned_assignment_preprocess C
    [("z", .val .uint 256), ("a", .val .uint 256), ("b", .val .uint 8)] "z" "a" "b" 256 256 counter
    (by decide) [] [] rfl rfl .here (.there .here) (.there (.there .here))
    rfl rfl rfl rfl rfl rfl rc scope memo]
  rfl

/-- All three names may alias at a narrow width; the existing TypedPower
readback remains in the emitted value rather than being dropped. -/
example (rc : ElabRec C) (scope : ElabScope) (counter : Nat) (memo : CallMemo) :
    let names : ECtx := [("a", .val .uint 8)]
    (do
      let rhs ← narrowPure C true names (.binop .powW (.name "a") (.name "a"))
      elabStmt1With C rc (.assign (.name "a") rhs) scope (names, counter) memo) =
      .ok (([SStmt.of names.toNCtx (.assignLocal .here
        (Solidity.Lowering.G16.Arithmetic.TypedPower.value (UnsignedNarrowing.ty 8 (by decide))
          (.simple (.local .here)) (.simple (.local .here))))], (names, counter)), memo) := by
  dsimp only
  rw [ProducerPower.unsigned_assignment_preprocess C [("a", .val .uint 8)] "a" "a" "a" 8 8 counter
    (by decide) [] [] rfl rfl .here .here .here rfl rfl rfl rfl rfl rfl rc scope memo]
  rfl

/-- A wider unsigned RHS retains the precise destination fit refusal. No
successful-fit hypothesis replaces this executed check. -/
example (rc : ElabRec C) (scope : ElabScope) (counter : Nat) (memo : CallMemo) :
    let names : ECtx := [("z", .val .uint 8), ("a", .val .uint 16), ("b", .val .uint 8)]
    (do
      let rhs ← narrowPure C true names (.binop .powW (.name "a") (.name "b"))
      elabStmt1With C rc (.assign (.name "z") rhs) scope (names, counter) memo) =
      .error "a uint16 where a uint8 is expected: write uint8(…)" := by
  dsimp only
  rw [ProducerPower.unsigned_assignment_preprocess C
    [("z", .val .uint 8), ("a", .val .uint 16), ("b", .val .uint 8)] "z" "a" "b" 16 8 counter
    (by decide) [] [] rfl rfl .here (.there .here) (.there (.there .here))
    rfl rfl rfl rfl rfl rfl rc scope memo]
  rfl

#print axioms ProducerPower.unsigned_assignment_preprocess

/-- The non-refusal branch permits a wider destination and arbitrary raw metadata. -/
example (rows : List (String × Nat)) :
    fitCheck C [("a", .val .uint 8 rows)] .uint 16
      (lowBits 8 (.binop .powW (.name "a") (.name "a"))) = .ok () := by
  rw [ProducerPower.unsigned_power_fit C [("a", .val .uint 8 rows)] "a" "a" 8 16 rows rfl]
  rfl

/-- The native-width early return remains exact even with aliased operands. -/
example (rows : List (String × Nat)) :
    fitCheck C [("a", .val .uint 256 rows)] .uint 256
      (lowBits 256 (.binop .powW (.name "a") (.name "a"))) = .ok () := by
  rw [ProducerPower.unsigned_power_fit C [("a", .val .uint 256 rows)] "a" "a" 256 256 rows rfl]
  rfl

/-- The largest supported narrowing refusal retains its exact diagnostic. -/
example (rows : List (String × Nat)) :
    fitCheck C [("a", .val .uint 256 rows)] .uint 248
      (lowBits 256 (.binop .powW (.name "a") (.name "a"))) =
      .error "a uint where a uint248 is expected: write uint248(…)" := by
  rw [ProducerPower.unsigned_power_fit C [("a", .val .uint 256 rows)] "a" "a" 256 248 rows rfl]
  rfl

#print axioms ProducerPower.unsigned_power_fit

private def executeUnsigned (names : ECtx) (destination base exponent : String)
    (rc : ElabRec C) (scope : ElabScope) (counter : Nat) (memo : CallMemo)
    (state : State C names.toNCtx.ctx) :
    Except String (Except String (TRes (Sigma (Out C state.H))) × (ECtx × Nat) × CallMemo) :=
  (do
    let rhs ← narrowPure C true names (.binop .powW (.name base) (.name exponent))
    elabStmt1With C rc (.assign (.name destination) rhs) scope (names, counter) memo :
      Except String ((SProg C × (ECtx × Nat)) × CallMemo)).map
    (fun ((P, snapshot), cache) =>
      ((SProg.chain (C := C) names.toNCtx.names names.toNCtx.ctx P).map
        (fun ⟨ctx, code⟩ => (code.run state).map
          (fun output => (⟨ctx, output⟩ : Sigma (Out C state.H)))), snapshot, cache))

/-- Actual unsigned emission, placement and execution wrap 20 squared to 144
at uint8, retaining all other runtime fields and the arbitrary compiler memo. -/
example (rc : ElabRec C) (scope : ElabScope) (counter : Nat) (memo : CallMemo)
    (state : State C []) :
    let names : ECtx := [("z", .val .uint 8), ("a", .val .uint 8), ("b", .val .uint 8)]
    executeUnsigned names "z" "a" "b" rc scope counter memo
      (((state.push (t := .val .uint) ⟨2, by decide⟩).push (t := .val .uint)
        ⟨20, by decide⟩).push (t := .val .uint) ⟨0, by decide⟩) =
      .ok (.ok (.ok (⟨names.toNCtx.ctx,
        ⟨((state.push (t := .val .uint) ⟨2, by decide⟩).push (t := .val .uint)
          ⟨20, by decide⟩).push (t := .val .uint) ⟨144, by decide⟩,
          List.prefix_refl _⟩⟩ : Sigma (Out C state.H))), (names, counter), memo) := by
  dsimp only [executeUnsigned]
  rw [ProducerPower.unsigned_assignment_execute C
    [("z", .val .uint 8), ("a", .val .uint 8), ("b", .val .uint 8)]
    "z" "a" "b" 8 8 counter (by decide) [] [] rfl rfl
    .here (.there .here) (.there (.there .here)) rfl rfl rfl rfl rfl rfl rc scope memo _]
  rfl

/-- Every name may alias: both operands are read before the destination is
updated, so 4^4 wraps to 0 at uint8. -/
example (rc : ElabRec C) (scope : ElabScope) (counter : Nat) (memo : CallMemo)
    (state : State C []) :
    let names : ECtx := [("a", .val .uint 8)]
    executeUnsigned names "a" "a" "a" rc scope counter memo
      (state.push (t := .val .uint) ⟨4, by decide⟩) =
      .ok (.ok (.ok (⟨names.toNCtx.ctx,
        ⟨state.push (t := .val .uint) ⟨0, by decide⟩, List.prefix_refl _⟩⟩ :
          Sigma (Out C state.H))), (names, counter), memo) := by
  dsimp only [executeUnsigned]
  rw [ProducerPower.unsigned_assignment_execute C [("a", .val .uint 8)]
    "a" "a" "a" 8 8 counter (by decide) [] [] rfl rfl
    .here .here .here rfl rfl rfl rfl rfl rfl rc scope memo _]
  rfl

/-- Distinct raw spellings se1/se01 select the same parsed slot. This actual
receipt writes 27 from 3^3, without equating parsed slots with Source names. -/
example (rc : ElabRec C) (scope : ElabScope) (counter : Nat) (memo : CallMemo)
    (state : State C []) :
    let names : ECtx := [("z", .val .uint 8), ("se01", .val .uint 8), ("se1", .val .uint 8)]
    executeUnsigned names "z" "se1" "se01" rc scope counter memo
      (((state.push (t := .val .uint) ⟨2, by decide⟩).push (t := .val .uint)
        ⟨3, by decide⟩).push (t := .val .uint) ⟨0, by decide⟩) =
      .ok (.ok (.ok (⟨names.toNCtx.ctx,
        ⟨((state.push (t := .val .uint) ⟨2, by decide⟩).push (t := .val .uint)
          ⟨3, by decide⟩).push (t := .val .uint) ⟨27, by decide⟩,
          List.prefix_refl _⟩⟩ : Sigma (Out C state.H))), (names, counter), memo) := by
  dsimp only [executeUnsigned]
  rw [ProducerPower.unsigned_assignment_execute C
    [("z", .val .uint 8), ("se01", .val .uint 8), ("se1", .val .uint 8)]
    "z" "se1" "se01" 8 8 counter (by decide) [] [] rfl rfl
    .here (.there .here) (.there .here) rfl rfl rfl rfl rfl rfl rc scope memo _]
  rfl

/-- Fit refusal remains in the elaboration layer, before any runtime update. -/
example (rc : ElabRec C) (scope : ElabScope) (counter : Nat) (memo : CallMemo)
    (state : State C [.val .uint, .val .uint, .val .uint]) :
    executeUnsigned [("z", .val .uint 8), ("a", .val .uint 16), ("b", .val .uint 8)]
      "z" "a" "b" rc scope counter memo state =
      .error "a uint16 where a uint8 is expected: write uint8(…)" := by
  dsimp only [executeUnsigned]
  rw [ProducerPower.unsigned_assignment_execute C
    [("z", .val .uint 8), ("a", .val .uint 16), ("b", .val .uint 8)]
    "z" "a" "b" 16 8 counter (by decide) [] [] rfl rfl
    .here (.there .here) (.there (.there .here)) rfl rfl rfl rfl rfl rfl rc scope memo state]
  rfl

/-- A parsed destination alias updates the selected head, preserving the
separate exact-name binding and every other runtime field. -/
example (rc : ElabRec C) (scope : ElabScope) (counter : Nat) (memo : CallMemo)
    (state : State C []) :
    let names : ECtx := [("se01", .val .uint 8), ("se1", .val .uint 8), ("b", .val .uint 8)]
    executeUnsigned names "se1" "se01" "b" rc scope counter memo
      (((state.push (t := .val .uint) ⟨2, by decide⟩).push (t := .val .uint)
        ⟨5, by decide⟩).push (t := .val .uint) ⟨3, by decide⟩) =
      .ok (.ok (.ok (⟨names.toNCtx.ctx,
        ⟨((state.push (t := .val .uint) ⟨2, by decide⟩).push (t := .val .uint)
          ⟨5, by decide⟩).push (t := .val .uint) ⟨9, by decide⟩,
          List.prefix_refl _⟩⟩ : Sigma (Out C state.H))), (names, counter), memo) := by
  dsimp only [executeUnsigned]
  rw [ProducerPower.unsigned_assignment_execute C
    [("se01", .val .uint 8), ("se1", .val .uint 8), ("b", .val .uint 8)]
    "se1" "se01" "b" 8 8 counter (by decide) [] [] rfl rfl
    .here .here (.there (.there .here)) rfl rfl rfl rfl rfl rfl rc scope memo _]
  rfl

/-- The native-width branch executes exponent zero through the actual receipt. -/
example (rc : ElabRec C) (scope : ElabScope) (counter : Nat) (memo : CallMemo)
    (state : State C []) :
    let names : ECtx := [("z", .val .uint 256), ("a", .val .uint 256), ("b", .val .uint 8)]
    executeUnsigned names "z" "a" "b" rc scope counter memo
      (((state.push (t := .val .uint) ⟨0, by decide⟩).push (t := .val .uint)
        ⟨20, by decide⟩).push (t := .val .uint) ⟨0, by decide⟩) =
      .ok (.ok (.ok (⟨names.toNCtx.ctx,
        ⟨((state.push (t := .val .uint) ⟨0, by decide⟩).push (t := .val .uint)
          ⟨20, by decide⟩).push (t := .val .uint) ⟨1, by decide⟩,
          List.prefix_refl _⟩⟩ : Sigma (Out C state.H))), (names, counter), memo) := by
  dsimp only [executeUnsigned]
  rw [ProducerPower.unsigned_assignment_execute C
    [("z", .val .uint 256), ("a", .val .uint 256), ("b", .val .uint 8)]
    "z" "a" "b" 256 256 counter (by decide) [] [] rfl rfl
    .here (.there .here) (.there (.there .here)) rfl rfl rfl rfl rfl rfl rc scope memo _]
  rfl

#print axioms ProducerPower.unsigned_assignment_execute

/-- All three names may coincide at any supported width: both reads use the
original value, and the complete result is the width-wrapped self power. -/
example {E : Source.Env} (G : Source.Glob E) (F : Source.Fr) (st : Source.St E)
    (width : Nat) (valid : width % 8 = 0 ∧ 8 ≤ width ∧ width ≤ 256)
    (x : Int) (hx : (UnsignedNarrowing.ty width valid).lo ≤ x ∧
      x ≤ (UnsignedNarrowing.ty width valid).hi)
    (rc : ElabRec C) (scope : ElabScope) (counter : Nat) (memo : CallMemo)
    (state : State C []) :
    let t := UnsignedNarrowing.ty width valid
    let names : ECtx := [("a", .val .uint width)]
    executeUnsigned names "a" "a" "a" rc scope counter memo
      (state.push (t := .val .uint) (integerValue t x hx)) =
      .ok (.ok (.ok (⟨names.toNCtx.ctx,
        ⟨state.push (t := .val .uint) (integerValue t (t.wrap (x^x.toNat)) (t.wrap_mem _)),
          List.prefix_refl _⟩⟩ : Sigma (Out C state.H))), (names, counter), memo) := by
  dsimp only [executeUnsigned]
  rw [ProducerPower.unsigned_assignment_result G F st C [("a", .val .uint width)]
    "a" "a" "a" width width counter valid [] [] rfl rfl
    .here .here .here rfl rfl rfl rfl rfl rfl rc scope memo _ width valid x x hx hx rfl rfl]
  rw [ProducerPower.unsigned_power_fit C [("a", .val .uint width)] "a" "a" width width [] rfl]
  split <;> simp only [Nat.lt_irrefl, ↓reduceIte] <;> rfl

/-- The non-native uint248 base accepts a full-word exponent: 20 squared returns
400 in the wider destination, with every other state field preserved. -/
example {E : Source.Env} (G : Source.Glob E) (F : Source.Fr) (st : Source.St E)
    (rc : ElabRec C) (scope : ElabScope) (counter : Nat) (memo : CallMemo)
    (state : State C []) :
    let names : ECtx := [("z", .val .uint 256), ("a", .val .uint 248), ("b", .val .uint 256)]
    executeUnsigned names "z" "a" "b" rc scope counter memo
      (((state.push (t := .val .uint) ⟨2, by decide⟩).push (t := .val .uint)
        ⟨20, by decide⟩).push (t := .val .uint) ⟨7, by decide⟩) =
      .ok (.ok (.ok (⟨names.toNCtx.ctx,
        ⟨((state.push (t := .val .uint) ⟨2, by decide⟩).push (t := .val .uint)
          ⟨20, by decide⟩).push (t := .val .uint) ⟨400, by decide⟩,
          List.prefix_refl _⟩⟩ : Sigma (Out C state.H))), (names, counter), memo) := by
  dsimp only [executeUnsigned]
  rw [ProducerPower.unsigned_assignment_result G F st C
    [("z", .val .uint 256), ("a", .val .uint 248), ("b", .val .uint 256)]
    "z" "a" "b" 248 256 counter (by decide) [] [] rfl rfl
    .here (.there .here) (.there (.there .here)) rfl rfl rfl rfl rfl rfl rc scope memo _
    256 (by decide) 20 2 (by decide) (by decide) rfl rfl]
  rfl

#print axioms ProducerPower.unsigned_assignment_result

/-- A missing exponent does not displace the earlier destination-fit refusal;
no operand read or state update is reached. -/
example (rc : ElabRec C) (scope : ElabScope) (counter : Nat) (memo : CallMemo)
    (state : State C [.val .uint, .val .uint]) :
    executeUnsigned [("z", .val .uint 8), ("a", .val .uint 16)]
      "z" "a" "missing" rc scope counter memo state =
      .error "a uint16 where a uint8 is expected: write uint8(…)" := by
  dsimp only [executeUnsigned]
  rw [ProducerPower.unsigned_assignment_fit_error C
    [("z", .val .uint 8), ("a", .val .uint 16)] "z" "a" "missing"
    16 8 counter [] [] rfl rfl (by decide) (by decide) rc scope memo]
  rfl

/-- A parsed destination collision with a signed slot is still preceded by
the raw-width fit check, even when the exponent is also signed. -/
example (rc : ElabRec C) (scope : ElabScope) (counter : Nat) (memo : CallMemo)
    (state : State C [.val .int, .val .uint, .val .uint]) :
    executeUnsigned [("se01", .val .int 8), ("se1", .val .uint 8), ("a", .val .uint 16)]
      "se1" "a" "se01" rc scope counter memo state =
      .error "a uint16 where a uint8 is expected: write uint8(…)" := by
  dsimp only [executeUnsigned]
  rw [ProducerPower.unsigned_assignment_fit_error C
    [("se01", .val .int 8), ("se1", .val .uint 8), ("a", .val .uint 16)]
    "se1" "a" "se01" 16 8 counter [] [] rfl rfl (by decide) (by decide) rc scope memo]
  rfl

/-- The native-width base branch refuses uint248 before a parsed base collision
can expose the earlier signed slot. The diagnostic remains exactly uint. -/
example (rc : ElabRec C) (scope : ElabScope) (counter : Nat) (memo : CallMemo)
    (state : State C [.val .int, .val .uint, .val .uint, .val .uint]) :
    executeUnsigned [("se01", .val .int 256), ("se1", .val .uint 256),
      ("z", .val .uint 248), ("b", .val .uint 8)]
      "z" "se1" "b" rc scope counter memo state =
      .error "a uint where a uint248 is expected: write uint248(…)" := by
  dsimp only [executeUnsigned]
  rw [ProducerPower.unsigned_assignment_fit_error C
    [("se01", .val .int 256), ("se1", .val .uint 256),
      ("z", .val .uint 248), ("b", .val .uint 8)]
    "z" "se1" "b" 256 248 counter [] [] rfl rfl (by decide) (by decide) rc scope memo]
  rfl

#print axioms ProducerPower.unsigned_assignment_fit_error

private def executeHoistedUnsigned (names : ECtx) (destination base exponent : String)
    (rc : ElabRec C) (scope : ElabScope) (counter : Nat) (memo : CallMemo)
    (state : State C names.toNCtx.ctx) :
    Except String (Except String (TRes (Sigma (Out C state.H))) × (ECtx × Nat) × CallMemo) :=
  (do
    let rhs ← narrowPure C true names (.binop .powW (.name base) (.name exponent))
    (do let (pre, stmt) ← hoistStmt C (.assign (.name destination) rhs)
        let code ← elabStmt1With C rc stmt
        pure (pre ++ code) : ElabM (SProg C)) scope (names, counter) memo :
      Except String ((SProg C × (ECtx × Nat)) × CallMemo)).map
    (fun ((P, snapshot), cache) =>
      ((SProg.chain (C := C) names.toNCtx.names names.toNCtx.ctx P).map
        (fun ⟨ctx, code⟩ => (code.run state).map
          (fun output => (⟨ctx, output⟩ : Sigma (Out C state.H)))), snapshot, cache))

/-- Actual hoisting is included before emission and execution: uint8 wraps
20 squared to 144, retaining arbitrary base metadata and every other state field. -/
example (rows : List (String × Nat)) (rc : ElabRec C) (scope : ElabScope)
    (counter : Nat) (memo : CallMemo) (state : State C []) :
    let names : ECtx := [("z", .val .uint 8), ("a", .val .uint 8 rows), ("b", .val .uint 8)]
    executeHoistedUnsigned names "z" "a" "b" rc scope counter memo
      (((state.push (t := .val .uint) ⟨2, by decide⟩).push (t := .val .uint)
        ⟨20, by decide⟩).push (t := .val .uint) ⟨0, by decide⟩) =
      .ok (.ok (.ok (⟨names.toNCtx.ctx,
        ⟨((state.push (t := .val .uint) ⟨2, by decide⟩).push (t := .val .uint)
          ⟨20, by decide⟩).push (t := .val .uint) ⟨144, by decide⟩,
          List.prefix_refl _⟩⟩ : Sigma (Out C state.H))), (names, counter), memo) := by
  dsimp only [executeHoistedUnsigned]
  rw [ProducerPower.unsigned_assignment_hoisted C
    [("z", .val .uint 8), ("a", .val .uint 8 rows), ("b", .val .uint 8)]
    "z" "a" "b" 8 counter rows rfl rc scope memo]
  rw [ProducerPower.unsigned_assignment_execute C
    [("z", .val .uint 8), ("a", .val .uint 8 rows), ("b", .val .uint 8)]
    "z" "a" "b" 8 8 counter (by decide) rows [] rfl rfl
    .here (.there .here) (.there (.there .here)) rfl rfl rfl rfl rfl rfl rc scope memo _]
  rfl

/-- Hoisting preserves the native-width all-name alias: 2^2 is read before
writing the same local, and the complete state and compiler snapshot are retained. -/
example (rc : ElabRec C) (scope : ElabScope) (counter : Nat) (memo : CallMemo)
    (state : State C []) :
    let names : ECtx := [("a", .val .uint 256)]
    executeHoistedUnsigned names "a" "a" "a" rc scope counter memo
      (state.push (t := .val .uint) ⟨2, by decide⟩) =
      .ok (.ok (.ok (⟨names.toNCtx.ctx,
        ⟨state.push (t := .val .uint) ⟨4, by decide⟩, List.prefix_refl _⟩⟩ :
          Sigma (Out C state.H))), (names, counter), memo) := by
  dsimp only [executeHoistedUnsigned]
  rw [ProducerPower.unsigned_assignment_hoisted C [("a", .val .uint 256)]
    "a" "a" "a" 256 counter [] rfl rc scope memo]
  rw [ProducerPower.unsigned_assignment_execute C [("a", .val .uint 256)]
    "a" "a" "a" 256 256 counter (by decide) [] [] rfl rfl
    .here .here .here rfl rfl rfl rfl rfl rfl rc scope memo _]
  rfl

/-- The actual hoister does not displace the fit refusal with a missing-exponent
error; placement and runtime are still not reached. -/
example (rc : ElabRec C) (scope : ElabScope) (counter : Nat) (memo : CallMemo)
    (state : State C [.val .uint, .val .uint]) :
    executeHoistedUnsigned [("z", .val .uint 8), ("a", .val .uint 16)]
      "z" "a" "missing" rc scope counter memo state =
      .error "a uint16 where a uint8 is expected: write uint8(…)" := by
  dsimp only [executeHoistedUnsigned]
  rw [ProducerPower.unsigned_assignment_hoisted C
    [("z", .val .uint 8), ("a", .val .uint 16)] "z" "a" "missing" 16 counter [] rfl rc scope memo]
  rw [ProducerPower.unsigned_assignment_fit_error C
    [("z", .val .uint 8), ("a", .val .uint 16)] "z" "a" "missing"
    16 8 counter [] [] rfl rfl (by decide) (by decide) rc scope memo]
  rfl

#print axioms ProducerPower.unsigned_assignment_hoisted

/-- A refusing observation callback identifies the exact narrow generated
syntax passed by actual preprocessing; it does not assert public acceptance. -/
example (rc : ElabRec C) (scope : ElabScope) (counter : Nat) (memo : CallMemo)
    (rd ra rb : List (String × Nat)) :
    let observer : ElabRec C := { rc with hoistStmt := fun s => match s with
      | .assign (.name "z") (.binop .mod (.binop .powW (.name "a") (.name "b")) (.num 256)) =>
        throw "observed unsigned power syntax"
      | _ => throw "unexpected preprocessing syntax" }
    elabStmtPWith C observer (.assign (.name "z") (.binop .powW (.name "a") (.name "b")))
      {scope with unchecked := true}
      ([("z", .val .uint 8 rd), ("a", .val .uint 8 ra), ("b", .val .uint 8 rb)], counter) memo =
      .error "observed unsigned power syntax" := by
  dsimp only
  rw [ProducerPower.preprocess_unsigned_power C _
    [("z", .val .uint 8 rd), ("a", .val .uint 8 ra), ("b", .val .uint 8 rb)]
    "z" "a" "b" 8 8 8 rd ra rb counter {scope with unchecked := true} memo rfl rfl rfl rfl]
  rfl

/-- The full-width spelling and destination/base alias survive preprocessing
with arbitrary metadata and all other scope fields. -/
example (rc : ElabRec C) (scope : ElabScope) (counter : Nat) (memo : CallMemo)
    (rows rb : List (String × Nat)) :
    let observer : ElabRec C := { rc with hoistStmt := fun s => match s with
      | .assign (.name "a") (.binop .powW (.name "a") (.name "b")) =>
        throw "observed aliased full-width power"
      | _ => throw "unexpected preprocessing syntax" }
    elabStmtPWith C observer (.assign (.name "a") (.binop .powW (.name "a") (.name "b")))
      {scope with unchecked := true}
      ([("a", .val .uint 256 rows), ("b", .val .uint 8 rb)], counter) memo =
      .error "observed aliased full-width power" := by
  dsimp only
  rw [ProducerPower.preprocess_unsigned_power C _
    [("a", .val .uint 256 rows), ("b", .val .uint 8 rb)]
    "a" "a" "b" 256 256 8 rows rows rb counter {scope with unchecked := true} memo rfl rfl rfl rfl]
  rfl

#print axioms ProducerPower.preprocess_unsigned_power
/-- Actual recursive callbacks retain the unsigned fit-check refusal before
emission, for arbitrary original scope, counter and memo. -/
example (scope : ElabScope) (counter : Nat) (memo : CallMemo) :
    elabStmtPWith C (elabRecCore C ())
      (.assign (.name "z") (.binop .powW (.name "a") (.name "b")))
      {scope with unchecked := true}
      ([("z", .val .uint 8), ("a", .val .uint 16), ("b", .val .uint 8)], counter) memo =
      .error "a uint16 where a uint8 is expected: write uint8(…)" := by
  rw [ProducerPower.preprocess_unsigned_power_actual C
    [("z", .val .uint 8), ("a", .val .uint 16), ("b", .val .uint 8)]
    "z" "a" "b" 8 16 8 counter [] [] [] {scope with unchecked := true} memo rfl rfl rfl rfl]
  obtain ⟨body, pub⟩ : ∃ body, elabStmt1 C = elabStmt1With C body := ⟨_, by
    unfold elabStmt1
    dsimp only [elabRecCore, elabRecWithCallbacks]
    rw [elabStmt1ClosedWith_eq]⟩
  rw [pub]
  exact ProducerPower.unsigned_assignment_fit_error C
    [("z", .val .uint 8), ("a", .val .uint 16), ("b", .val .uint 8)]
    "z" "a" "b" 16 8 counter [] [] rfl rfl (by decide) (by decide)
    body {scope with unchecked := true} memo

#print axioms ProducerPower.preprocess_unsigned_power_actual

#print axioms ProducerPower.unsigned_entry_execute_v2

end Solidity.Examples.Lowering.Sim.UncheckedV2.ProducerPower
