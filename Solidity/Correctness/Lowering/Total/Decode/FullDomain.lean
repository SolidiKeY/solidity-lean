import Solidity.Correctness.Lowering.Total.Decode.FullDomain.Recursive
import Solidity.Correctness.Lowering.Total.Decode.LexicalScope
import Solidity.Correctness.Lowering.Total.FunctionTypeDecode
import Solidity.Correctness.Lowering.Total.ExecutionObservation

/-!
# Full-domain decoding: lexical composition and retained-type obstruction

H3765 review prerequisite for `Solidity.Goals.lowerLoopsCorrect`. This module
preserves contextual recursive successes under lexical normalization and checks
a collision in retained signatures before choosing a concrete association.
It does not yet supply the full-domain decoder.

The two independently typed Source inputs below differ in function mutability.
Their retained function marker and their entire empty-body Requests coincide;
both actual pipelines succeed. No decoder can recover both original readings
of this projection. This does not assert that the still-unfixed H3765
association relates both readings, nor prove a complete frontend-to-Request
translation theorem. A model-relative canonical reading remains a review
choice, not a proof of recovery of an independently supplied Source input.

Proposed semantic input delta: retain the mutability annotation at every
function-type node (including nested parameter/return types) alongside its
existing `FunctionTypeDecode.Part.erase` signature. The association must check
that this independently supplied tree projects to the Request's retained
marker. This delta preserves both original mutabilities under this projection.
Keep the existing Request and all successful direct inputs; do not resolve the
collision by a producer-origin premise or a restriction of `Request.Succeeds`.
The general representation and its association require H3765
review; no frozen statement or goal is changed here.
-/
namespace Solidity.Correctness.Lowering.Total.Decode.FullDomain

namespace FunctionMutability

open FunctionTypeDecode

/-- The same zero-argument function signature with independently supplied mutability. -/
def signature (m : Source.Mutability) : Part Ann :=
  .fn false ⟨some m, false⟩ .nil .nil

/-- The actual retained local representation: uint carrier plus function marker. -/
def before (m : Source.Mutability) : Checker.Snapshot :=
  ⟨([("f", .val .uint 256 [("#" ++ (signature m).spell, 0)])], 0), {}⟩

/-- An empty direct input retaining that local, with no producer-success premise. -/
def request (m : Source.Mutability) : Request :=
  ⟨{ vars := [] }, ⟨.ofPrefixes "se" "sp" "ie" "mv", none, [],
    { funs := [] }, before m⟩, none⟩

/-- The landed type decoder reads the independent signature without choosing mutability. -/
theorem signature_typeName (refs : Refs) (m : Source.Mutability) :
    (signature m).typeName refs = some (.fnType .nil none (some m) .nil) := rfl

/-- Source's type reading retains the information the marker erases. -/
theorem source_type (E : Source.Env) (m : Source.Mutability) :
    (Source.Syn.fnType .nil none (some m) .nil).ty E none .memory =
      some (.fn false [] [] (some m)) := rfl

/-- An independently typed Source body over the original function-typed local. -/
def source (E : Source.Env) (m : Source.Mutability) : SourceProgram :=
  ⟨E, [], false, .body, [.fn false [] [] (some m)],
    [.fn false [] [] (some m)], .nil⟩

/-- The annotation input is supplied before decoding, not chosen from its output. -/
def annotated (E : Source.Env) (m : Source.Mutability) : LoopExhaustionReference.Program :=
  .ofSource (source E m)

theorem annotated_erase (E : Source.Env) (m : Source.Mutability) :
    (annotated E m).erase = source E m := rfl

/-- Equality is of complete Requests, including contract, locals, counter and memo. -/
theorem request_eq : request .pure = request .view := rfl

theorem source_ne (E : Source.Env) : source E .pure ≠ source E .view := by
  intro h
  have contexts := congrArg SourceProgram.before h
  cases contexts

/-- Actual lowering, intrinsic elaboration and placement; no kernel-totality axiom. -/
theorem pipeline (m : Source.Mutability) :
    (request m).pipeline ⟨[], before m⟩ (before m) []
      ⟨(request m).context.ctx, .nil⟩ :=
  AnnotationInputProposal.empty_caller_pipeline (request m) rfl rfl

theorem succeeds (m : Source.Mutability) : (request m).Succeeds :=
  ⟨_, _, _, _, pipeline m⟩

/-- No function of the retained Request can recover both original erased readings. -/
theorem no_exact_recovery (E : Source.Env) (decode : Request → Option SourceProgram) :
    ¬ (decode (request .pure) = some (annotated E .pure).erase ∧
       decode (request .view) = some (annotated E .view).erase) := by
  intro h
  exact source_ne E (Option.some.inj (h.1.symm.trans h.2))

/-- The exact decoder-association law cannot associate both distinct readings
with this successful Request. This constrains a reviewed association; it does
not presume what that association is. -/
theorem association_cannot_identify (E : Source.Env)
    (associated : Request → LoopExhaustionReference.Program → Prop)
    (decode : Request → Option SourceProgram)
    (law : ∀ r s, r.Succeeds →
      (decode r = some s ↔ ∃ a, associated r a ∧ a.erase = s)) :
    ¬ (associated (request .pure) (annotated E .pure) ∧
       associated (request .view) (annotated E .view)) := by
  intro h
  apply no_exact_recovery E decode
  exact ⟨(law _ _ (succeeds .pure)).mpr ⟨_, h.1, rfl⟩,
    (law _ _ (succeeds .view)).mpr ⟨_, h.2, rfl⟩⟩

end FunctionMutability
end Solidity.Correctness.Lowering.Total.Decode.FullDomain

namespace Solidity.Correctness.Lowering.Total.Decode.FullDomain.Recursive.Contextual

/-- Apply the lexical pass to the recursive spelling in the same context. -/
def bodyWithLexicalScopes (T : Tables) (R : CallSpellExt.Registry) (entry : Entry)
    (raw : List RawStmt) : Option SourceProgram := do
  let (C, k, L) := entry
  let b ← Recursive.items T (Calls.expr T R) k raw
  let ⟨L', d⟩ ← Source.ItemsD.infer C L (LexicalScope.items b)
  pure ⟨C.env, C.rets, C.inModifier, k, Source.tysOf L, Source.tysOf L', d.toR⟩

/-- Keep the complete Source program, including both contexts and typed items. -/
theorem bodyWithLexicalScopes_of_success (T : Tables) (R : CallSpellExt.Registry)
    (entry : Entry) (raw : List RawStmt) {p : SourceProgram}
    (h : body T R entry raw = some p) :
    bodyWithLexicalScopes T R entry raw = some p := by
  rcases entry with ⟨C, k, L⟩
  unfold body at h
  unfold bodyWithLexicalScopes
  cases hs : Recursive.items T (Calls.expr T R) k raw with
  | none => simp [hs] at h
  | some bodySyntax =>
    cases hi : Source.ItemsD.infer C L bodySyntax with
    | none => simp [hs, hi] at h
    | some inferred =>
      have keep : LexicalScope.items bodySyntax = bodySyntax := LexicalScope.items_fixed inferred.2
      let emit (b : Source.Syn (.list (.item k))) : Option SourceProgram := do
        let ⟨L', d⟩ ← Source.ItemsD.infer C L b
        pure ⟨C.env, C.rets, C.inModifier, k, Source.tysOf L, Source.tysOf L', d.toR⟩
      have original : emit bodySyntax = some p := by
        simpa only [hs, Option.bind_eq_bind, Option.bind_some] using h
      simp only [hs, Option.bind_eq_bind, Option.bind_some]
      change emit (LexicalScope.items bodySyntax) = some p
      exact (congrArg emit keep).trans original

/-- Entered-body adapter: select the same context and read the actual request body. -/
def enteredWithLexicalScopes (T : Tables) (R : CallSpellExt.Registry) (X : Contexts)
    (r : Request) (c : CalleeRequest) : Option SourceProgram :=
  (X.entered r c).bind fun e => bodyWithLexicalScopes T R e r.input.raw

/-- Lexical normalization preserves every successful entered-body reading. -/
theorem enteredWithLexicalScopes_of_success (T : Tables) (R : CallSpellExt.Registry)
    (X : Contexts) (r : Request) (c : CalleeRequest) {p : SourceProgram}
    (h : entered T R X r c = some p) : enteredWithLexicalScopes T R X r c = some p := by
  rw [entered_body] at h
  obtain ⟨entry, selected, read⟩ := Option.bind_eq_some_iff.mp h
  rw [enteredWithLexicalScopes, selected, Option.bind_some]
  exact bodyWithLexicalScopes_of_success T R entry r.input.raw read

/-- Recorded-body adapter: retain the effective scope, declaration and context. -/
def recordedWithLexicalScopes (T : Tables) (R : CallSpellExt.Registry) (X : Contexts)
    (r : Request) (rf : RecFrame) : Option SourceProgram :=
  (Semantics.lookupBy rf.name (r.callee.map (·.scope) |>.getD r.input.scope.funs)).bind
    fun d => (X.recorded r rf d).bind fun e => bodyWithLexicalScopes T R e d.body

/-- This preserves a successful body read, not correspondence to the intrinsic thunk. -/
theorem recordedWithLexicalScopes_of_success (T : Tables) (R : CallSpellExt.Registry)
    (X : Contexts) (r : Request) (rf : RecFrame) {p : SourceProgram}
    (h : recorded T R X r rf = some p) : recordedWithLexicalScopes T R X r rf = some p := by
  rw [recorded_body] at h
  obtain ⟨d, declaration, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨entry, selected, read⟩ := Option.bind_eq_some_iff.mp h
  rw [recordedWithLexicalScopes, declaration, Option.bind_some, selected, Option.bind_some]
  exact bodyWithLexicalScopes_of_success T R entry d.body read

end Solidity.Correctness.Lowering.Total.Decode.FullDomain.Recursive.Contextual

/-! Persistent trust-regression checks for the published prerequisite laws.
These guards deliberately fail if a new axiom enters either association
obstruction or lexical preservation; the pipeline's lack of a kernel-totality
axiom is checked transitively through `association_cannot_identify`.
The expected messages below are checker inputs, not validation receipts. -/

/-- info: 'Solidity.Correctness.Lowering.Total.Decode.FullDomain.FunctionMutability.request_eq' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Solidity.Correctness.Lowering.Total.Decode.FullDomain.FunctionMutability.request_eq

/-- info: 'Solidity.Correctness.Lowering.Total.Decode.FullDomain.FunctionMutability.association_cannot_identify' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Solidity.Correctness.Lowering.Total.Decode.FullDomain.FunctionMutability.association_cannot_identify

/-- info: 'Solidity.Correctness.Lowering.Total.Decode.FullDomain.Recursive.Contextual.enteredWithLexicalScopes_of_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Solidity.Correctness.Lowering.Total.Decode.FullDomain.Recursive.Contextual.enteredWithLexicalScopes_of_success

/-- info: 'Solidity.Correctness.Lowering.Total.Decode.FullDomain.Recursive.Contextual.recordedWithLexicalScopes_of_success' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Solidity.Correctness.Lowering.Total.Decode.FullDomain.Recursive.Contextual.recordedWithLexicalScopes_of_success

/-- info: 'Solidity.Correctness.Lowering.Total.Decode.FullDomain.FunctionMutability.signature_typeName' does not depend on any axioms -/
#guard_msgs in
#print axioms Solidity.Correctness.Lowering.Total.Decode.FullDomain.FunctionMutability.signature_typeName

/-- info: 'Solidity.Correctness.Lowering.Total.Decode.FullDomain.FunctionMutability.source_type' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Solidity.Correctness.Lowering.Total.Decode.FullDomain.FunctionMutability.source_type

/-- info: 'Solidity.Correctness.Lowering.Total.Decode.FullDomain.FunctionMutability.annotated_erase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Solidity.Correctness.Lowering.Total.Decode.FullDomain.FunctionMutability.annotated_erase
