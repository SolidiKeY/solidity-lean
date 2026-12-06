import Solidity.Correctness.Lowering.Total.Decode.FullDomain.Recursive
import Solidity.Correctness.Lowering.Total.Decode.FullDomain.Metadata
import Solidity.Correctness.Lowering.Total.Decode.LexicalScope
import Solidity.Correctness.Lowering.Total.FunctionTypeDecode
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip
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

namespace Solidity.Correctness.Lowering.Total.Decode.FullDomain.Recursive

open Source (Syn SCtx)

private theorem unbrace_lexical_fixed {k : SCtx} {b : Syn (.list (.item k))}
    (h : LexicalScope.items b = b) : LexicalScope.stmt (unbrace b) = unbrace b := by
  cases b with
  | nil => rfl
  | cons i rest =>
    cases i <;> cases rest
    · change Syn.cons (.stmtItem (LexicalScope.stmt _)) .nil = _ at h
      injection h with _ hs _
      exact Syn.stmtItem.inj hs
    all_goals
      change Syn.blockStmt (.block (LexicalScope.items _)) = _
      rw [h]
      rfl

private theorem brace_lexical_fixed {k : SCtx} {b : Syn (.list (.item k))}
    (h : LexicalScope.items b = b) :
    LexicalScope.enclose (LexicalScope.stmt (brace b)) = brace b := by
  unfold brace
  split
  · change Syn.blockStmt (.block (LexicalScope.items b)) = _
    rw [h]
  · rw [unbrace_lexical_fixed h]
    apply LexicalScope.enclose_of_not_decl
    simpa using ‹¬ (unbrace b).isDecl = true›

private theorem items_cons_eq (T : Tables) (spell : RawExpr → Option (Syn .expr))
    (k : SCtx) (s : RawStmt) (rest : List RawStmt)
    (h : ∀ b, s ≠ .unchecked b) :
    items T spell k (s :: rest) = (do
      pure (.cons (.stmtItem (← stmt T spell k s)) (← items T spell k rest))) := by
  cases s <;> first | rfl | exact False.elim (h _ rfl)

mutual
/-- The recursive traversal already retains every lexical control-body scope,
independently of whether Source inference succeeds. -/
theorem stmt_lexical_fixed (T : Tables) (spell : RawExpr → Option (Syn .expr))
    (k : SCtx) (s : RawStmt) {out : Syn (.stmt k)}
    (h : stmt T spell k s = some out) : LexicalScope.stmt out = out := by
  cases s with
  | ite c thn els =>
    cases els with
    | nil =>
      simp only [stmt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨c', _, b, hb, rfl⟩ := h
      change Syn.ifStmt c' (LexicalScope.enclose (LexicalScope.stmt (brace b))) .none = _
      rw [brace_lexical_fixed (items_lexical_fixed T spell k thn hb)]
    | cons e els =>
      simp only [stmt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨c', _, b, hb, b', hb', rfl⟩ := h
      change Syn.ifStmt c' (LexicalScope.enclose (LexicalScope.stmt (brace b)))
        (.some (LexicalScope.enclose (LexicalScope.stmt (brace b')))) = _
      rw [brace_lexical_fixed (items_lexical_fixed T spell k thn hb),
        brace_lexical_fixed (items_lexical_fixed T spell k (e :: els) hb')]
  | block raw =>
    simp only [stmt, Option.map_eq_some_iff] at h
    obtain ⟨b, hb, rfl⟩ := h
    change Syn.blockStmt (.block (LexicalScope.items b)) = _
    rw [items_lexical_fixed T spell k raw hb]
  | whileLoop spec c raw | loop spec c raw =>
    simp only [stmt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨c', _, b, hb, rfl⟩ := h
    change Syn.whileStmt c' (LexicalScope.enclose (LexicalScope.stmt (brace b))) = _
    rw [brace_lexical_fixed (items_lexical_fixed T spell _ raw hb)]
  | doWhile spec raw c =>
    simp only [stmt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨b, hb, c', _, rfl⟩ := h
    change Syn.doWhile (LexicalScope.enclose (LexicalScope.stmt (brace b))) c' = _
    rw [brace_lexical_fixed (items_lexical_fixed T spell _ raw hb)]
  | forLoop spec init c upd raw =>
    cases c <;> simp only [stmt, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    all_goals
      obtain ⟨i, _, c', _, u, _, b, hb, rfl⟩ := h
      change Syn.forStmt i c' u (LexicalScope.enclose (LexicalScope.stmt (brace b))) = _
      rw [brace_lexical_fixed (items_lexical_fixed T spell _ raw hb)]
  | ret e =>
    cases e with
    | none => cases h; rfl
    | some e =>
      simp only [stmt, Option.map_eq_some_iff] at h
      obtain ⟨_, _, rfl⟩ := h
      rfl
  | brk | cont =>
    rcases k with ⟨l, u⟩
    cases l <;> simp [stmt, jump] at h
    all_goals subst out; rfl
  | _ =>
    simp only [stmt, Option.map_eq_some_iff] at h
    obtain ⟨_, _, rfl⟩ := h
    rfl
termination_by sizeOf s

/-- Lexical normalization fixes all recursively read items, even if they fail
inference; this does not assert that every raw input can be read. -/
theorem items_lexical_fixed (T : Tables) (spell : RawExpr → Option (Syn .expr))
    (k : SCtx) (raw : List RawStmt) {out : Syn (.list (.item k))}
    (h : items T spell k raw = some out) : LexicalScope.items out = out := by
  cases raw with
  | nil => cases h; rfl
  | cons s rest =>
    by_cases hu : ∃ b, s = .unchecked b
    · obtain ⟨b, rfl⟩ := hu
      simp only [items, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      obtain ⟨b', hb, it, hit, rest', hr, rfl⟩ := h
      rcases k with ⟨l, u⟩
      cases u with
      | true => simp [uncheckedItem] at hit
      | false =>
        simp only [uncheckedItem, Option.some.injEq] at hit
        subst it
        change Syn.cons (.uncheckedItem (.block (LexicalScope.items b')))
          (LexicalScope.items rest') = _
        rw [items_lexical_fixed T spell _ b hb, items_lexical_fixed T spell _ rest hr]
    · rw [items_cons_eq T spell k s rest (by simpa using hu)] at h
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      obtain ⟨s', hs, rest', hr, rfl⟩ := h
      change Syn.cons (.stmtItem (LexicalScope.stmt s')) (LexicalScope.items rest') = _
      rw [stmt_lexical_fixed T spell _ _ hs, items_lexical_fixed T spell _ rest hr]
termination_by sizeOf raw
end

end Solidity.Correctness.Lowering.Total.Decode.FullDomain.Recursive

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

/-- The recursive reader already normalizes lexical bodies. Inserting the pass
changes neither successes nor refusals, including inference failures. -/
theorem bodyWithLexicalScopes_eq (T : Tables) (R : CallSpellExt.Registry)
    (entry : Entry) (raw : List RawStmt) :
    bodyWithLexicalScopes T R entry raw = body T R entry raw := by
  cases hbody : body T R entry raw with
  | some p => exact bodyWithLexicalScopes_of_success T R entry raw hbody
  | none =>
    rcases entry with ⟨C, k, L⟩
    unfold bodyWithLexicalScopes
    unfold body at hbody
    cases h : Recursive.items T (Calls.expr T R) k raw with
    | none => simp only [h, Option.bind_eq_bind, Option.bind_none]
    | some b =>
      have keep := Recursive.items_lexical_fixed T (Calls.expr T R) k raw h
      simp only [h, Option.bind_eq_bind, Option.bind_some] at hbody ⊢
      rw [keep]
      exact hbody

/-- Entered-body adapter: select the same context and read the actual request body. -/
def enteredWithLexicalScopes (T : Tables) (R : CallSpellExt.Registry) (X : Contexts)
    (r : Request) (c : CalleeRequest) : Option SourceProgram :=
  (X.entered r c).bind fun e => bodyWithLexicalScopes T R e r.input.raw

/-- The context choice and raw entered body remain exact even on refusal. -/
theorem enteredWithLexicalScopes_eq (T : Tables) (R : CallSpellExt.Registry)
    (X : Contexts) (r : Request) (c : CalleeRequest) :
    enteredWithLexicalScopes T R X r c = entered T R X r c := by
  simp only [enteredWithLexicalScopes, entered_body, bodyWithLexicalScopes_eq]

/-- Lexical normalization preserves every successful entered-body reading. -/
theorem enteredWithLexicalScopes_of_success (T : Tables) (R : CallSpellExt.Registry)
    (X : Contexts) (r : Request) (c : CalleeRequest) {p : SourceProgram}
    (h : entered T R X r c = some p) : enteredWithLexicalScopes T R X r c = some p := by
  rw [enteredWithLexicalScopes_eq]
  exact h

/-- Recorded-body adapter: retain the effective scope, declaration and context. -/
def recordedWithLexicalScopes (T : Tables) (R : CallSpellExt.Registry) (X : Contexts)
    (r : Request) (rf : RecFrame) : Option SourceProgram :=
  (Semantics.lookupBy rf.name (r.callee.map (·.scope) |>.getD r.input.scope.funs)).bind
    fun d => (X.recorded r rf d).bind fun e => bodyWithLexicalScopes T R e d.body

/-- Both declaration selection and contextual reading retain all refusals. -/
theorem recordedWithLexicalScopes_eq (T : Tables) (R : CallSpellExt.Registry)
    (X : Contexts) (r : Request) (rf : RecFrame) :
    recordedWithLexicalScopes T R X r rf = recorded T R X r rf := by
  simp only [recordedWithLexicalScopes, recorded_body, bodyWithLexicalScopes_eq]

/-- This preserves a successful body read, not correspondence to the intrinsic thunk. -/
theorem recordedWithLexicalScopes_of_success (T : Tables) (R : CallSpellExt.Registry)
    (X : Contexts) (r : Request) (rf : RecFrame) {p : SourceProgram}
    (h : recorded T R X r rf = some p) : recordedWithLexicalScopes T R X r rf = some p := by
  rw [recordedWithLexicalScopes_eq]
  exact h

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

/-! ## Additive v2 mutability packets

H7883 authorizes the finite positional representation alongside frozen v1.
These exact local laws advance `Solidity.Goals.lowerLoopsCorrect`; they do not
supply full-domain decoding or independent Source provenance. Missing packet
entries are unresolved information, distinct from an explicit `none` annotation.
-/
namespace Solidity.Correctness.Lowering.Total.Decode.FullDomain.V2
open FunctionTypeDecode

mutual
def partAnnotations {α : Type} : Part α → List α
  | .elem _ | .named _ | .located _ _ => []
  | .fn _ a ps rs => a :: (partsAnnotations ps ++ partsAnnotations rs)
def partsAnnotations {α : Type} : Parts α → List α
  | .nil => []
  | .cons t ts => partAnnotations t ++ partsAnnotations ts
end

mutual
def attachPart {α : Type} : Part Unit → List α → Option (Part α × List α)
  | .elem e, as => some (.elem e, as)
  | .named n, as => some (.named n, as)
  | .located b l, as => some (.located b l, as)
  | .fn _ _ _ _, [] => none
  | .fn ext _ ps rs, a :: as => do
      let (ps', as') ← attachParts ps as
      let (rs', rest) ← attachParts rs as'
      pure (.fn ext a ps' rs', rest)
def attachParts {α : Type} : Parts Unit → List α → Option (Parts α × List α)
  | .nil, as => some (.nil, as)
  | .cons t ts, as => do
      let (t', as') ← attachPart t as
      let (ts', rest) ← attachParts ts as'
      pure (.cons t' ts', rest)
end

mutual
theorem attachPart_erase {α : Type} (t : Part α) (rest : List α) :
    attachPart t.erase (partAnnotations t ++ rest) = some (t, rest) := by
  cases t with
  | elem e => rfl
  | named n => rfl
  | located b l => rfl
  | fn ext a ps rs =>
    simp [Part.erase, partAnnotations, attachPart, List.append_assoc,
      attachParts_erase ps (partsAnnotations rs ++ rest), attachParts_erase rs rest]
theorem attachParts_erase {α : Type} (ts : Parts α) (rest : List α) :
    attachParts ts.erase (partsAnnotations ts ++ rest) = some (ts, rest) := by
  cases ts with
  | nil => rfl
  | cons t ts =>
    simp [Parts.erase, partsAnnotations, attachParts, List.append_assoc,
      attachPart_erase t (partsAnnotations ts ++ rest), attachParts_erase ts rest]
end

mutual
theorem attachPart_data {α : Type} (t : Part Unit) {as rest : List α} {out : Part α}
    (h : attachPart t as = some (out, rest)) :
    out.erase = t ∧ partAnnotations out ++ rest = as := by
  cases t with
  | elem e => cases h; exact ⟨rfl, rfl⟩
  | named n => cases h; exact ⟨rfl, rfl⟩
  | located b l => cases h; exact ⟨rfl, rfl⟩
  | fn ext u ps rs =>
    cases u
    cases as with
    | nil => simp [attachPart] at h
    | cons a as =>
      simp only [attachPart, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨ps', as'⟩, hp, ⟨⟨rs', remaining⟩, hr, hOut⟩⟩ := h
      cases hOut
      obtain ⟨ep, ap⟩ := attachParts_data ps hp
      obtain ⟨er, ar⟩ := attachParts_data rs hr
      exact ⟨by simp [Part.erase, ep, er],
        by simp [partAnnotations, List.append_assoc, ar, ap]⟩
theorem attachParts_data {α : Type} (ts : Parts Unit) {as rest : List α} {out : Parts α}
    (h : attachParts ts as = some (out, rest)) :
    out.erase = ts ∧ partsAnnotations out ++ rest = as := by
  cases ts with
  | nil => cases h; exact ⟨rfl, rfl⟩
  | cons t ts =>
    simp only [attachParts, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨t', as'⟩, ht, ⟨⟨ts', remaining⟩, hts, hOut⟩⟩ := h
    cases hOut
    obtain ⟨et, at'⟩ := attachPart_data t ht
    obtain ⟨ets, ats⟩ := attachParts_data ts hts
    exact ⟨by simp [Parts.erase, et, ets],
      by simp [partsAnnotations, List.append_assoc, ats, at']⟩
end

def attachExact {α : Type} (shape : Part Unit) (as : List α) : Option (Part α) := do
  let (t, rest) ← attachPart shape as
  match rest with
  | [] => some t
  | _ :: _ => none

theorem attachExact_eq_some {α : Type} {shape : Part Unit} {as : List α} {t : Part α} :
    attachExact shape as = some t ↔ t.erase = shape ∧ partAnnotations t = as := by
  constructor
  · intro h
    obtain ⟨⟨out, rest⟩, hAttach, hRest⟩ := Option.bind_eq_some_iff.mp h
    cases rest with
    | nil => cases hRest; simpa using attachPart_data shape hAttach
    | cons a rest => cases hRest
  · rintro ⟨hShape, hAnn⟩
    have h : attachPart shape as = some (t, []) := by
      rw [← hShape, ← hAnn]
      simpa using attachPart_erase t []
    simp [attachExact, h]

def readAnnotated {α : Type} (marker : String) (as : List α) : Option (Part α) :=
  (readSig marker).bind fun shape => attachExact shape as

theorem readAnnotated_eq_some {α : Type} {marker : String} {as : List α} {t : Part α} :
    readAnnotated marker as = some t ↔
      readSig marker = some t.erase ∧ partAnnotations t = as := by
  constructor
  · intro h
    obtain ⟨shape, hShape, decoded⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨erased, recorded⟩ := (attachExact_eq_some (shape := shape)).mp decoded
    exact ⟨by simpa only [erased] using hShape, recorded⟩
  · rintro ⟨hShape, recorded⟩
    exact Option.bind_eq_some_iff.mpr ⟨_, hShape, (attachExact_eq_some (shape := t.erase)).mpr ⟨rfl, recorded⟩⟩

theorem readAnnotated_fn_roundtrip {α : Type} {ext : Bool} {a : α} {ps rs : Parts α}
    (canon : (Part.fn ext a ps rs).Canon) :
    readAnnotated (Part.fn ext a ps rs).spell (partAnnotations (Part.fn ext a ps rs)) =
      some (Part.fn ext a ps rs) :=
  (readAnnotated_eq_some (t := Part.fn ext a ps rs)).mpr
    ⟨FunctionTypeRoundTrip.readSig_roundtrip canon, rfl⟩

/-! The packet separates data retention from occurrence validation. The site
parameter allows successive concrete readers without changing the frozen Request.
No complete occurrence enumerator or independent Source association is claimed. -/
abbrev Mutability := Option Source.Mutability

structure Entry (Site : Type) where
  site : Site
  /-- Observed text is retained verbatim; it is not reconstructed by Part.spell. -/
  retainedText : String
  /-- Root first, then recursive parameters, then recursive returns. -/
  annotations : List Mutability

structure Input (Site : Type) where
  request : Request
  entries : List (Entry Site)

/-- A packet with no annotations is unresolved, not a claim of absent mutability. -/
def unresolved (Site : Type) (r : Request) : Input Site := ⟨r, []⟩

def project {Site : Type} (i : Input Site) : Request := i.request

/-- Data-only retention is unconditional, even for requests whose markers refuse. -/
theorem project_unresolved (Site : Type) (r : Request) : project (unresolved Site r) = r := rfl

/-- This is projection of the old success predicate, not Source-association coverage. -/
theorem success_unresolved (Site : Type) (r : Request) :
    (project (unresolved Site r)).Succeeds ↔ r.Succeeds := Iff.rfl

/-- Local attachment remains separate from Input inhabitance and full coverage. -/
def Attached {Site : Type} (e : Entry Site) (t : Part Mutability) : Prop :=
  readSig e.retainedText = some t.erase ∧ partAnnotations t = e.annotations

theorem attachment_exact {Site : Type} (e : Entry Site) (t : Part Mutability) :
    readAnnotated e.retainedText e.annotations = some t ↔ Attached e t :=
  readAnnotated_eq_some


/-- Disjoint positional owners, even when caller and callee use equal names. -/
inductive LocalOwner where
  | caller
  | callee
  deriving DecidableEq

/-- A local slot, shape-row index and key. Equal names or marker strings never
identify different occurrences. Full-table first-match agreement is separate. -/
structure LocalSite where
  owner : LocalOwner
  slot : Nat
  row : Nat
  key : String
  deriving DecidableEq

/-- Read the original local table without selecting the active context. -/
def localTable (r : Request) : LocalOwner → Option ECtx
  | .caller => some r.input.before.locals.1
  | .callee => r.callee.map (·.locals)

/-- Preserve the exact landed `fnRow?` substring, including noncanonical text. -/
def localMarker (r : Request) (s : LocalSite) : Option String := do
  let locals ← localTable r s.owner
  let (_, ty) ← locals[s.slot]?
  let row ← ty.shape[s.row]?
  fnRow? [row] s.key

/-- A packet entry cannot substitute its retained text for the Request carrier.
A refusal here is not an exclusion of the Request from the successful domain. -/
def readLocal (i : Input LocalSite) (e : Entry LocalSite) : Option (Part Mutability) := do
  let marker ← localMarker i.request e.site
  if marker = e.retainedText then readAnnotated marker e.annotations else none

/-- Exact carrier agreement and recursive attachment are both necessary and
sufficient for this local reader. Membership, uniqueness and global coverage of
packet entries, and independently sourced annotations, remain separate duties. -/
theorem readLocal_eq_some (i : Input LocalSite) (e : Entry LocalSite)
    (t : Part Mutability) :
    readLocal i e = some t ↔
      localMarker i.request e.site = some e.retainedText ∧ Attached e t := by
  unfold readLocal
  cases hm : localMarker i.request e.site with
  | none => simp
  | some marker =>
    by_cases he : marker = e.retainedText
    · subst marker
      simp [attachment_exact]
    · simp [he]

/-- An annotation packet extends the collision input without choosing a different
Request or rewriting its marker. -/
private def collisionInput (m : Source.Mutability) : Input LocalSite :=
  ⟨FunctionMutability.request .pure,
    [⟨⟨.caller, 0, 0, ""⟩, (FunctionMutability.signature .pure).spell, [some m]⟩]⟩

example : project (collisionInput .pure) = project (collisionInput .view) := rfl
example : (project (collisionInput .view)).Succeeds := FunctionMutability.succeeds .pure
example : localMarker (project (collisionInput .pure)) ⟨.callee, 0, 0, ""⟩ = none := rfl
example : readLocal (collisionInput .view)
    ⟨⟨.caller, 0, 0, ""⟩, (FunctionMutability.signature .pure).spell, [some .view]⟩ =
      some (.fn false (some .view) .nil .nil) := by
  apply (readLocal_eq_some _ _ _).mpr
  constructor
  · change fnRow? [("#" ++ (FunctionMutability.signature .pure).spell, 0)] "" = _
    exact FunctionTypeRoundTrip.fnRow?_marker ""
      (FunctionTypeParserLaws.fnTy?_fnTyStr _ _ false) 0 []
  · have h := readAnnotated_fn_roundtrip (α := Mutability) (ext := false)
      (a := some Source.Mutability.view) (ps := .nil) (rs := .nil) (by decide)
    exact (attachment_exact _ _).mp h

/-- An empty packet retains the successful collision request; it does not
supply the missing mutability information. -/
example :
    project (unresolved LocalSite (FunctionMutability.request .pure)) =
      FunctionMutability.request .pure ∧
    (project (unresolved LocalSite (FunctionMutability.request .pure))).Succeeds :=
  ⟨project_unresolved LocalSite _,
    (success_unresolved LocalSite _).mpr (FunctionMutability.succeeds .pure)⟩

example (r : Request) (c : CalleeRequest) (h : r.callee = some c)
    (slot row : Nat) (key : String) :
    localMarker r ⟨.callee, slot, row, key⟩ = (do
      let (_, ty) ← c.locals[slot]?
      let selected ← ty.shape[row]?
      fnRow? [selected] key) := by
  simp only [localMarker, localTable, h, Option.map_some, Option.bind_eq_bind, Option.bind_some]


/-- Constructor-tagged body edges preserve distinct regions and loop headers. -/
inductive BodyEdge where
  | ifThen | ifElse | block | unchecked
  | checked (mode : OFMode)
  | whileBody | doBody | loopBody | forInit | forUpdate | forBody
  | tryOk | tryError | tryPanic | tryOther
  deriving DecidableEq

/-- Select the original child body, without rewriting operators or overflow modes. -/
def bodyChild (edge : BodyEdge) (stmt : RawStmt) : Option (List RawStmt) := do
  let index ← match edge, stmt with
    | .ifThen, .ite .. | .block, .block .. | .unchecked, .unchecked ..
    | .whileBody, .whileLoop .. | .doBody, .doWhile .. | .loopBody, .loop ..
    | .forInit, .forLoop .. | .tryOk, .tryCall .. => some 0
    | .ifElse, .ite .. | .forBody, .forLoop .. | .tryError, .tryCall .. => some 1
    | .forUpdate, .forLoop .. | .tryPanic, .tryCall .. => some 2
    | .tryOther, .tryCall .. => some 3
    | .checked expected, .checked actual _ => if expected = actual then some 0 else none
    | _, _ => none
  stmt.blocks[index]?

/-- Each edge includes its parent statement's original list position. -/
def bodyAt (raw : List RawStmt) : List (Nat × BodyEdge) → Option (List RawStmt)
  | [] => some raw
  | (slot, edge) :: path => do
      let stmt ← raw[slot]?
      let child ← bodyChild edge stmt
      bodyAt child path

/-- Prefix composition retains the selected raw body, including refusals. -/
theorem bodyAt_append (raw : List RawStmt) (p q : List (Nat × BodyEdge)) :
    bodyAt raw (p ++ q) = (bodyAt raw p).bind (fun b => bodyAt b q) := by
  induction p generalizing raw with
  | nil => rfl
  | cons step p ih =>
    rcases step with ⟨slot, edge⟩
    simp only [List.cons_append, bodyAt, Option.bind_eq_bind, Option.bind_assoc, ih]

/-- Query the landed raw child order without decoding any operand. -/
def exprAt (e : RawExpr) : List Nat → Option RawExpr
  | [] => some e
  | i :: path => (e.parts[i]?).bind fun child => exprAt child path

theorem exprAt_append (e : RawExpr) (p q : List Nat) :
    exprAt e (p ++ q) = (exprAt e p).bind (fun child => exprAt child q) := by
  induction p generalizing e with
  | nil => rfl
  | cons i p ih => simp only [List.cons_append, exprAt, Option.bind_assoc, ih]

/-- Declaration slots retain tuple holes and return indices. Allocation roots
are indexed in the existing `RawStmt.exprs` list, not in a respelled expression.
That list's completeness for independently associated Source remains unproved. -/
inductive TypeCarrier where
  | value | storage | memory | storagePush | valuePush | send
  | tuple (slot : Nat) | tryReturn (slot : Nat)
  | newArray (root : Nat) (operands : List Nat)
  deriving DecidableEq

def declaredType : TypeCarrier → RawStmt → Option RawTy
  | .value, .decl t _ _ | .storage, .declStorage t _ _
  | .memory, .declMemory t _ _ | .storagePush, .declStoragePush t _ _
  | .valuePush, .declPush t _ _ => some t
  | .send, .send t _ _ _ _ => t
  | .tuple i, .tupleDecl ts _ => do pure (← (← ts[i]?)).1
  | .tryReturn i, .tryCall _ _ _ ts _ _ _ _ _ => (ts[i]?).map (·.1)
  | .newArray root path, stmt => do
      let e ← stmt.exprs[root]?
      match ← exprAt e path with
      | .newArr t _ => some t
      | _ => none
  | _, _ => none

/-- Type constructors remain distinct even when their children have equal text. -/
inductive TypeEdge where
  | array | fixed | mappingKey | mappingValue
  deriving DecidableEq

def typeChild : TypeEdge → RawTy → Option RawTy
  | .array, .array t | .fixed, .fixed t _
  | .mappingKey, .mapping t _ | .mappingValue, .mapping _ t => some t
  | _, _ => none

def typeAt (t : RawTy) : List TypeEdge → Option RawTy
  | [] => some t
  | edge :: path => (typeChild edge t).bind fun child => typeAt child path

/-- Nested type paths compose without changing the selected type. -/
theorem typeAt_append (t : RawTy) (p q : List TypeEdge) :
    typeAt t (p ++ q) = (typeAt t p).bind (fun child => typeAt child q) := by
  induction p generalizing t with
  | nil => rfl
  | cons edge p ih =>
    simp only [List.cons_append, typeAt, Option.bind_assoc, ih]

/-- A raw type occurrence under the Request's original body. Metadata owners
and paths outside the landed expression-root list need separate treatment. -/
structure RawTypeSite where
  body : List (Nat × BodyEdge)
  statement : Nat
  carrier : TypeCarrier
  typePath : List TypeEdge
  deriving DecidableEq

/-- Read the actual spelling, even if it is noncanonical or the parser refuses it. -/
def rawMarker (r : Request) (s : RawTypeSite) : Option String := do
  let body ← bodyAt r.input.raw s.body
  let stmt ← body[s.statement]?
  let ty ← declaredType s.carrier stmt
  match ← typeAt ty s.typePath with
  | .named text => some text
  | _ => none

/-- Packet consistency for a raw type occurrence, without a domain filter. -/
def readRaw (i : Input RawTypeSite) (e : Entry RawTypeSite) : Option (Part Mutability) := do
  let text ← rawMarker i.request e.site
  if text = e.retainedText then readAnnotated text e.annotations else none

theorem readRaw_eq_some (i : Input RawTypeSite) (e : Entry RawTypeSite)
    (t : Part Mutability) :
    readRaw i e = some t ↔
      rawMarker i.request e.site = some e.retainedText ∧ Attached e t := by
  unfold readRaw
  cases rawMarker i.request e.site with
  | none => simp
  | some text =>
    by_cases h : text = e.retainedText
    · subst text; simp [attachment_exact]
    · simp [h]

/-- A successful prefix gives the same remaining body query at every suffix. -/
example (raw child : List RawStmt) (p q : List (Nat × BodyEdge))
    (h : bodyAt raw p = some child) : bodyAt raw (p ++ q) = bodyAt child q := by
  rw [bodyAt_append, h]; rfl

/-- Mapping values under an array use the same path-composition law. -/
example (k v : RawTy) (p : List TypeEdge) :
    typeAt (.array (.mapping k v)) ([.array, .mappingValue] ++ p) = typeAt v p := by
  rw [typeAt_append]; rfl

private def nestedRaw (left right : String) : List RawStmt :=
  [.whileLoop {} (.bool true)
    [.checked .ignoring [.ite (.bool true)
      [.tupleDecl [none, some (.array (.named left), "f")] (.num 0)]
      [.decl (.named right) "f" none]]]]

private def rawRequest (left right : String) : Request :=
  let r := FunctionMutability.request .pure
  { r with input := { r.input with raw := nestedRaw left right } }

/-- Nested loops, explicit overflow regions, tuple holes and both arms remain distinct. -/
example (left right : String) :
    rawMarker (rawRequest left right)
      ⟨[(0, .whileBody), (0, .checked .ignoring), (0, .ifThen)], 0, .tuple 1, [.array]⟩ = some left ∧
    rawMarker (rawRequest left right)
      ⟨[(0, .whileBody), (0, .checked .ignoring), (0, .ifElse)], 0, .value, []⟩ = some right :=
  ⟨rfl, rfl⟩

example (left right : String) :
    rawMarker (rawRequest left right)
      ⟨[(0, .whileBody), (0, .checked .ignoring), (0, .ifThen)], 0, .tuple 0, []⟩ = none ∧
    bodyAt (nestedRaw left right) [(0, .whileBody), (0, .unchecked)] = none := ⟨rfl, rfl⟩

/-- Local exactness uses the independent stream, not the other arm's spelling.
This control asserts no successful lowering or global Source association. -/
example (m : Mutability) (other : String) :
    readRaw ⟨rawRequest (Part.fn false m .nil .nil).spell other, []⟩
      ⟨⟨[(0, .whileBody), (0, .checked .ignoring), (0, .ifThen)], 0, .tuple 1, [.array]⟩,
        (Part.fn false m .nil .nil).spell, [m]⟩ = some (.fn false m .nil .nil) := by
  apply (readRaw_eq_some _ _ _).mpr
  refine ⟨rfl, ?_⟩
  exact (attachment_exact _ _).mp (readAnnotated_fn_roundtrip
    (α := Mutability) (ext := false) (a := m) (ps := .nil) (rs := .nil) ⟨True.intro, True.intro⟩)

/-- Allocation children keep exact operand paths below a call. -/
example (t : RawTy) (n : RawExpr) (p : List Nat) :
    exprAt (.call "f" [.newArr t n]) ([0] ++ p) = exprAt (.newArr t n) p := by
  rw [exprAt_append]; rfl

example (text : String) : declaredType (.newArray 0 [0])
    (.ret (some (.call "f" [.newArr (.array (.named text)) (.num 1)]))) =
      some (.array (.named text)) := rfl

example (raw : List RawStmt) :
    bodyChild (.checked .checking) (.checked .ignoring raw) = none ∧
    bodyChild .forUpdate (.forLoop {} [] none [.revert] raw) = some [.revert] := ⟨rfl, rfl⟩

/-- The currently implemented occurrence owners share one finite packet. -/
abbrev Occurrence := LocalSite ⊕ RawTypeSite

def marker (r : Request) : Occurrence → Option String
  | .inl s => localMarker r s
  | .inr s => rawMarker r s

/-- Read exactly one packet entry for this occurrence. Even identical duplicates
refuse; missing entries never invent annotations. This is not a Request filter. -/
def readAt (i : Input Occurrence) (site : Occurrence) : Option (Part Mutability) := do
  match i.entries.filter (fun e => decide (e.site = site)) with
  | [e] =>
      let text ← marker i.request site
      if text = e.retainedText then readAnnotated text e.annotations else none
  | _ => none

/-- Exact packet selection, retained carrier and recursive attachment. No
independent Source provenance or complete occurrence coverage is implied. -/
theorem readAt_eq_some (i : Input Occurrence) (site : Occurrence) (t : Part Mutability) :
    readAt i site = some t ↔ ∃ e,
      i.entries.filter (fun e => decide (e.site = site)) = [e] ∧
      marker i.request site = some e.retainedText ∧ Attached e t := by
  cases hs : i.entries.filter (fun e => decide (e.site = site)) with
  | nil => simp [readAt, hs]
  | cons e rest =>
    cases rest with
    | cons next rest => simp [readAt, hs]
    | nil =>
      cases hm : marker i.request site with
      | none => simp [readAt, hs, hm]
      | some text =>
        by_cases ht : text = e.retainedText
        · subst text; simp [readAt, hs, hm, attachment_exact]
        · simp [readAt, hs, hm, ht]

/-- Successful lookup supplies an actual packet member at the queried site. -/
theorem readAt_mem (i : Input Occurrence) (site : Occurrence) (t : Part Mutability)
    (h : readAt i site = some t) : ∃ e ∈ i.entries, e.site = site ∧ Attached e t := by
  obtain ⟨e, he, _, ha⟩ := (readAt_eq_some i site t).mp h
  have hm : e ∈ i.entries.filter (fun e => decide (e.site = site)) := by simp [he]
  have hm := List.mem_filter.mp hm
  exact ⟨e, hm.1, of_decide_eq_true hm.2, ha⟩

example (r : Request) (s : Occurrence) : readAt ⟨r, []⟩ s = none := by
  cases h : readAt ⟨r, []⟩ s with
  | none => rfl
  | some t =>
    obtain ⟨e, he, _⟩ := readAt_mem ⟨r, []⟩ s t h
    simp at he
example (r : Request) (e : Entry Occurrence) : readAt ⟨r, [e, e]⟩ e.site = none := by
  simp [readAt]

namespace Metadata

/-- Recorded contracts are selected from retained frames, never by function name.
This says nothing about correspondence of the intrinsic thunk to a declaration. -/
inductive ContractOwner where
  | root
  | recorded (index : Nat)
  deriving DecidableEq

def contract (r : Request) : ContractOwner → Option Contract
  | .root => some r.contract
  | .recorded i => (r.input.scope.recs[i]?).map (·.below.ctr)

/-- Equal names in different owners or list positions remain distinct. -/
inductive DeclarationOwner where
  | function (owner : ContractOwner) (index : Nat)
  | ctor (owner : ContractOwner)
  | error (owner : ContractOwner) (index : Nat)
  | callerScope (index : Nat)
  | entered
  | calleeScope (index : Nat)
  deriving DecidableEq

def declaration (r : Request) : DeclarationOwner → Option FunDecl
  | .function o i => (contract r o).bind fun c => (c.funs[i]?).map (·.2)
  | .ctor o => (contract r o).bind (·.ctor)
  | .error o i => (contract r o).bind fun c => (c.errors[i]?).map (·.2)
  | .callerScope i => (r.input.scope.funs[i]?).map (·.2)
  | .entered => r.callee.map (·.declaration)
  | .calleeScope i => r.callee.bind fun c => (c.scope[i]?).map (·.2)

def modifier (r : Request) (o : DeclarationOwner) (i : Nat) : Option ModApp :=
  (declaration r o).bind fun d => d.mods[i]?

inductive WidthsOwner where
  | contract (owner : ContractOwner)
  | declaration (owner : DeclarationOwner)
  | modifier (owner : DeclarationOwner) (index : Nat)
  | structFields (owner : ContractOwner) (index : Nat)
  deriving DecidableEq

/-- Struct metadata uses the retained table identity, not its written alias.
Fallback and reference-derived struct routes remain separate coverage work. -/
def widths (r : Request) : WidthsOwner → Option (List (String × Nat))
  | .contract o => (contract r o).map (·.widths)
  | .declaration o => (declaration r o).map (·.widths)
  | .modifier o i => (modifier r o i).map (·.widths)
  | .structFields o i => do
      let c ← contract r o
      let (_, table) ← c.structs[i]?
      pure (Semantics.structWidths table)

inductive BodyOwner where
  | declaration (owner : DeclarationOwner)
  | modifier (owner : DeclarationOwner) (index : Nat)
  deriving DecidableEq

def body (r : Request) : BodyOwner → Option (List RawStmt)
  | .declaration o => (declaration r o).map (·.body)
  | .modifier o i => (modifier r o i).map (·.body)

/-- These are directly retained expression containers. Exhaustive syntax-level
expression roots belong to the separate ExpressionRoots lane. -/
inductive ExpressionOwner where
  | selfValue
  | initializer (owner : ContractOwner) (index : Nat)
  | modifierArgument (owner : DeclarationOwner) (modifierIndex argumentIndex : Nat)
  deriving DecidableEq

def expression (r : Request) : ExpressionOwner → Option RawExpr
  | .selfValue => some r.input.scope.selfValue
  | .initializer o i => (contract r o).bind fun c => (c.inits[i]?).map (·.2)
  | .modifierArgument o m i => (modifier r o m).bind fun d => d.args[i]?

inductive Site where
  | widths (owner : WidthsOwner) (row : Nat) (key : String)
  | body (owner : BodyOwner) (site : RawTypeSite)
  | allocation (owner : ExpressionOwner) (operands : List Nat) (typePath : List TypeEdge)
  deriving DecidableEq

private def typeText (t : RawTy) (path : List TypeEdge) : Option String := do
  match ← typeAt t path with
  | .named text => some text
  | _ => none

/-- Exact selected carrier text; no synthetic declaration, frame or thunk reading.
Opaque memo payloads and intrinsic recursive frame slots are not decoded here. -/
def marker (r : Request) : Site → Option String
  | .widths o row key => do
      let ws ← widths r o
      let selected ← ws[row]?
      fnRow? [selected] key
  | .body o site => do
      let raw ← body r o
      let b ← bodyAt raw site.body
      let stmt ← b[site.statement]?
      typeText (← declaredType site.carrier stmt) site.typePath
  | .allocation o operands path => do
      let root ← expression r o
      match ← exprAt root operands with
      | .newArr t _ => typeText t path
      | _ => none

end Metadata

namespace Packet

/-- Shared finite packet lookup; concrete readers fix `resolve` independently.
The parameter is not a producer-success assumption or a Source-program choice. -/
def read {S : Type} [DecidableEq S] (resolve : Request → S → Option String)
    (i : Input S) (site : S) : Option (Part Mutability) := do
  match i.entries.filter (fun e => decide (e.site = site)) with
  | [e] =>
      let text ← resolve i.request site
      if text = e.retainedText then readAnnotated text e.annotations else none
  | _ => none

theorem read_eq_some {S : Type} [DecidableEq S] (resolve : Request → S → Option String)
    (i : Input S) (site : S) (t : Part Mutability) :
    read resolve i site = some t ↔ ∃ e,
      i.entries.filter (fun e => decide (e.site = site)) = [e] ∧
      resolve i.request site = some e.retainedText ∧ Attached e t := by
  cases hs : i.entries.filter (fun e => decide (e.site = site)) with
  | nil => simp [read, hs]
  | cons e rest =>
    cases rest with
    | cons next rest => simp [read, hs]
    | nil =>
      cases hm : resolve i.request site with
      | none => simp [read, hs, hm]
      | some text =>
        by_cases ht : text = e.retainedText
        · subst text; simp [read, hs, hm, attachment_exact]
        · simp [read, hs, hm, ht]

/-- Changing only site labels retains all packet data and the exact Request. -/
def mapSites {S T : Type} (f : S → T) (i : Input S) : Input T :=
  ⟨i.request, i.entries.map fun e => ⟨f e.site, e.retainedText, e.annotations⟩⟩

/-- An injective extension with the same carrier reading preserves every result,
including missing entries, duplicates, malformed markers and parser refusals. -/
theorem read_mapSites {S T : Type} [DecidableEq S] [DecidableEq T]
    (f : S → T) (injective : Function.Injective f)
    (a : Request → S → Option String) (b : Request → T → Option String)
    (agree : ∀ r s, b r (f s) = a r s) (i : Input S) (site : S) :
    read b (mapSites f i) (f site) = read a i site := by
  have eqSite (e : Entry S) : decide (f e.site = f site) = decide (e.site = site) :=
    by simp only [injective.eq_iff]
  simp only [read, mapSites, List.filter_map, Function.comp_def, eqSite]
  cases hs : i.entries.filter (fun e => decide (e.site = site)) with
  | nil => simp
  | cons e rest =>
    cases rest with
    | nil => simp [agree]
    | cons next rest => simp

end Packet

namespace WithMetadata

/-- Additive owner extension: the previous occurrence type and reader are intact. -/
abbrev Occurrence := V2.Occurrence ⊕ Metadata.Site

def marker (r : Request) : Occurrence → Option String
  | .inl s => V2.marker r s
  | .inr s => Metadata.marker r s

def readAt (i : Input Occurrence) (site : Occurrence) : Option (Part Mutability) :=
  Packet.read marker i site

def lift (i : Input V2.Occurrence) : Input Occurrence := Packet.mapSites Sum.inl i

/-- Exact old results survive the extension, not only successful parses. -/
theorem readAt_lift (i : Input V2.Occurrence) (site : V2.Occurrence) :
    readAt (lift i) (.inl site) = V2.readAt i site := by
  calc
    readAt (lift i) (.inl site) = Packet.read V2.marker i site :=
      Packet.read_mapSites Sum.inl (fun _ _ h => Sum.inl.inj h) V2.marker marker
        (fun _ _ => rfl) i site
    _ = V2.readAt i site := by
      cases hs : i.entries.filter (fun e => decide (e.site = site)) with
      | nil => simp [Packet.read, V2.readAt, hs]
      | cons e rest => cases rest <;> simp [Packet.read, V2.readAt, hs]

/-- Singleton selection is checked against the actual selected metadata carrier. -/
theorem readAt_eq_some (i : Input Occurrence) (site : Occurrence) (t : Part Mutability) :
    readAt i site = some t ↔ ∃ e,
      i.entries.filter (fun e => decide (e.site = site)) = [e] ∧
      marker i.request site = some e.retainedText ∧ Attached e t :=
  Packet.read_eq_some marker i site t

/-- Metadata extension never changes the original Request or its success predicate. -/
example (i : Input V2.Occurrence) : (lift i).request = i.request ∧
    (lift i).request.Succeeds = i.request.Succeeds := ⟨rfl, rfl⟩

example (r : Request) (e : Entry V2.Occurrence) :
    readAt (lift ⟨r, [e, e]⟩) (.inl e.site) = none := by
  rw [readAt_lift]
  simp [V2.readAt]

end WithMetadata

namespace Metadata

private def fixtureDeclaration (text : String) : FunDecl :=
  { params := []
    body := [.decl (.named text) "f" none]
    widths := [("#" ++ text, 0)]
    mods := [{
      name := "m"
      params := []
      widths := [("#" ++ text, 0)]
      args := [.newArr (.array (.named text)) (.num 1)]
      body := [.declMemory (.array (.named text)) "f" none] }] }

private def fixture (a b : String) : Request :=
  let r := FunctionMutability.request .pure
  let recordedContract : Contract := { vars := [], widths := [("#" ++ b, 7)] }
  { r with
    contract := { r.contract with
      funs := [("same", fixtureDeclaration a)]
      structs := [("Alias", "Packed")]
      inits := [("same", .newArr (.named b) (.num 1))] }
    input := { r.input with scope := { r.input.scope with
      funs := [("same", fixtureDeclaration b), ("same", fixtureDeclaration a)]
      selfValue := .newArr (.named b) (.num 1)
      recs := [⟨"same", [], [], 0, ⟨recordedContract, [], fun _ => Prog.recBase⟩⟩] } }
    callee := some ⟨fixtureDeclaration b, [], false, false, [],
      [("same", fixtureDeclaration a)], 0⟩ }

/-- Same names in different retained owners and positions do not redirect selection. -/
example (a b : String) :
    declaration (fixture a b) (.function .root 0) = some (fixtureDeclaration a) ∧
    declaration (fixture a b) (.callerScope 0) = some (fixtureDeclaration b) ∧
    declaration (fixture a b) (.callerScope 1) = some (fixtureDeclaration a) ∧
    declaration (fixture a b) .entered = some (fixtureDeclaration b) ∧
    declaration (fixture a b) (.calleeScope 0) = some (fixtureDeclaration a) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

example (a b : String) (hb : fnTy? b = true) :
    marker (fixture a b) (.widths (.declaration (.callerScope 0)) 0 "") = some b := by
  simp only [marker, widths, declaration, fixture, fixtureDeclaration,
    Option.bind_eq_bind, Option.bind_some, Option.map_some, List.getElem?_cons_zero]
  exact FunctionTypeRoundTrip.fnRow?_marker "" hb 0 []

/-- Recorded contracts and struct identities are retained; no thunk decompilation. -/
example (a b : String) :
    widths (fixture a b) (.contract (.recorded 0)) = some [("#" ++ b, 7)] ∧
    widths (fixture a b) (.structFields .root 0) = some (Semantics.structWidths "Packed") ∧
    declaration (fixture a b) (.callerScope 2) = none := ⟨rfl, rfl, rfl⟩

example (a b : String) :
    marker (fixture a b) (.allocation (.initializer .root 0) [] []) = some b ∧
    marker (fixture a b) (.allocation .selfValue [] []) = some b ∧
    marker (fixture a b) (.allocation (.modifierArgument (.callerScope 0) 0 0) [] [.array]) =
      some b ∧
    marker (fixture a b) (.allocation (.modifierArgument (.callerScope 0) 0 1) [] []) = none :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The selected modifier body supplies the text before independent annotation
attachment. This is not a claim that the fixture satisfies Request.Succeeds. -/
example (m : Mutability) (a : String) :
    let text := (Part.fn false m .nil .nil).spell
    let site : WithMetadata.Occurrence :=
      .inr (.body (.modifier (.callerScope 0) 0) ⟨[], 0, .memory, [.array]⟩)
    WithMetadata.readAt ⟨fixture a text, [⟨site, text, [m]⟩]⟩ site =
      some (.fn false m .nil .nil) := by
  dsimp only
  apply (WithMetadata.readAt_eq_some _ _ _).mpr
  refine ⟨⟨.inr (.body (.modifier (.callerScope 0) 0)
    ⟨[], 0, .memory, [.array]⟩), (Part.fn false m .nil .nil).spell, [m]⟩, ?_, ?_, ?_⟩
  · simp
  · rfl
  · exact (attachment_exact _ _).mp (readAnnotated_fn_roundtrip
      (α := Mutability) (ext := false) (a := m) (ps := .nil) (rs := .nil)
      ⟨True.intro, True.intro⟩)

end Metadata

namespace ActualContext

/-- H7965: read the actual body locals separately from declaration-derived return
metadata. Existing component refusals remain coverage gaps; this reader does not
assert declaration-frame coherence, annotation association or overflow policy. -/
def entry (T : Tables) (R : CallSpellExt.Registry) (r : Request) :
    Option Recursive.Contextual.Entry := do
  let u ← (Decode.Metadata.unit T R r.contract).toOption
  let L ← T.locals (Decode.Metadata.ctxLocals r)
  let s ← Decode.Metadata.Slots.read T R r u.env L
  let C : Source.Ctx :=
    { env := u.env, scope := some contractName, locals := [],
      rets := s.rets, msgValue := s.msgValue }
  pure (C, .body, L)

/-- Selecting an entered request reads its actual local table, not a frame
reconstructed from its declaration. -/
theorem entered_locals (r : Request) (c : CalleeRequest) (h : r.callee = some c) :
    Decode.Metadata.ctxLocals r = c.locals := by
  simp only [Decode.Metadata.ctxLocals, h, Option.map_some, Option.getD_some]

/-- The recursive reader consumes the request's original body at this context. -/
def body (T : Tables) (R : CallSpellExt.Registry) (r : Request) : Option SourceProgram :=
  (entry T R r).bind fun e => Recursive.Contextual.body T
    (Decode.Metadata.registry T R r.contract) e r.input.raw

/-- Factoring context selection does not change any metadata-finish result. -/
theorem body_eq_finish (T : Tables) (R : CallSpellExt.Registry) (r : Request) :
    body T R r = Decode.Metadata.finish T R r
      (Recursive.items T (Decode.Metadata.spell T R r.contract) .body r.input.raw) := by
  simp only [body, entry, Recursive.Contextual.body, Decode.Metadata.finish,
    Decode.Metadata.spell, Option.bind_eq_bind, Option.bind_assoc, Option.pure_def, Option.bind_some]

/-- The typed local list is selected independently of the declaration's slots. -/
example (T : Tables) (r : Request) (c : CalleeRequest) (h : r.callee = some c) :
    T.locals (Decode.Metadata.ctxLocals r) = T.locals c.locals := by
  rw [entered_locals r c h]

/-- A requested return slot absent from an empty actual caller frame still
refuses, irrespective of how the contract unit is read. -/
example (T : Tables) (R : CallSpellExt.Registry) (r : Request) (x : String)
    (hc : r.callee = none) (hl : r.input.before.locals.1 = [])
    (hr : r.input.returnSlots = some [x]) : body T R r = none := by
  rw [body_eq_finish]
  cases hu : (Decode.Metadata.unit T R r.contract).toOption <;>
    simp [Decode.Metadata.finish, hu, Decode.Metadata.ctxLocals, hc, hl,
      Tables.locals, Decode.Metadata.Slots.read, hr]

end ActualContext

namespace TypeReading

/-! Consume the packet's annotations using the landed function-type reader.
Omitting the optional internal keyword is a canonical type spelling, not recovery
of the original spelling. Reference resolution, annotation legality and independent
Source provenance remain separate obligations; no Request admission is added. -/
mutual
def annotate : Part Mutability → Part Ann
  | .elem e => .elem e
  | .named n => .named n
  | .located b l => .located b l
  | .fn ext m ps rs => .fn ext ⟨m, false⟩ (annotateParts ps) (annotateParts rs)
def annotateParts : Parts Mutability → Parts Ann
  | .nil => .nil
  | .cons t ts => .cons (annotate t) (annotateParts ts)
end

mutual
theorem annotate_erase (t : Part Mutability) : (annotate t).erase = t.erase := by
  cases t with
  | elem e => rfl
  | named n => rfl
  | located b l => rfl
  | fn ext m ps rs => simp [annotate, Part.erase, annotateParts_erase ps, annotateParts_erase rs]
theorem annotateParts_erase (ts : Parts Mutability) : (annotateParts ts).erase = ts.erase := by
  cases ts with
  | nil => rfl
  | cons t ts => simp [annotateParts, Parts.erase, annotate_erase t, annotateParts_erase ts]
end

mutual
theorem annotate_stream (t : Part Mutability) :
    (partAnnotations (annotate t)).map Ann.mutability = partAnnotations t := by
  cases t with
  | elem e => rfl
  | named n => rfl
  | located b l => rfl
  | fn ext m ps rs =>
    simp [annotate, partAnnotations, annotateParts_stream ps, annotateParts_stream rs]
theorem annotateParts_stream (ts : Parts Mutability) :
    (partsAnnotations (annotateParts ts)).map Ann.mutability = partsAnnotations ts := by
  cases ts with
  | nil => rfl
  | cons t ts =>
    simp [annotateParts, partsAnnotations, annotate_stream t, annotateParts_stream ts]
end

/-- Retain the checked annotated tree alongside its Source spelling. Reference
reading may refuse even after exact packet attachment succeeds. -/
def read (refs : Refs) (i : Input WithMetadata.Occurrence) (site : WithMetadata.Occurrence) :
    Option (Part Mutability × Source.Syn .typeName) := do
  let t ← WithMetadata.readAt i site
  let spelling ← (annotate t).typeName refs
  pure (t, spelling)

/-- Exact success retains both the selected packet tree and its type reading. -/
theorem read_eq_some (refs : Refs) (i : Input WithMetadata.Occurrence)
    (site : WithMetadata.Occurrence) (t : Part Mutability) (spelling : Source.Syn .typeName) :
    read refs i site = some (t, spelling) ↔
      WithMetadata.readAt i site = some t ∧ (annotate t).typeName refs = some spelling := by
  simp [read, Option.bind_eq_some_iff]

/-- This conditional component law reuses the landed typing proof. It is not a
coverage premise or proof of independently associated Source provenance. -/
theorem read_tys {E : Source.Env} {scope : Option String} {refs : Refs} {ρ : RefTys}
    (typed : RefsTyped E scope refs ρ) (i : Input WithMetadata.Occurrence)
    (site : WithMetadata.Occurrence) (t : Part Mutability) (spelling : Source.Syn .typeName)
    (τ : Source.STy) (h : read refs i site = some (t, spelling))
    (ht : (annotate t).sty ρ = some τ) :
    spelling.tys E scope ((annotate t).loc.getD .memory) = some [τ] :=
  Part.typeName_tys typed (annotate t) ((read_eq_some refs i site t spelling).mp h).2 ht

/-- No additional mutability annotation is introduced or lost by the Source spelling stage. -/
theorem read_attachment (refs : Refs) (i : Input WithMetadata.Occurrence)
    (site : WithMetadata.Occurrence) (t : Part Mutability) (spelling : Source.Syn .typeName)
    (h : read refs i site = some (t, spelling)) :
    ∃ e, i.entries.filter (fun e => decide (e.site = site)) = [e] ∧
      WithMetadata.marker i.request site = some e.retainedText ∧
      readSig e.retainedText = some (annotate t).erase ∧
      (partAnnotations (annotate t)).map Ann.mutability = e.annotations := by
  obtain ⟨e, he, hm, hs, ha⟩ :=
    (WithMetadata.readAt_eq_some i site t).mp ((read_eq_some refs i site t spelling).mp h).1
  exact ⟨e, he, hm, by simpa only [annotate_erase] using hs,
    (annotate_stream t).trans ha⟩

private def nested (p r : Source.Mutability) : Part Mutability :=
  .fn false (some .view) (.cons (.fn true (some p) .nil .nil) .nil)
    (.cons (.fn false (some r) .nil .nil) .nil)

/-- Parameter and return annotations stay distinct at nested function nodes. -/
example (ρ : RefTys) : (annotate (nested .pure .payable)).sty ρ =
    some (.fn false [.fn true [] [] (some .pure)] [.fn false [] [] (some .payable)]
      (some .view)) := rfl

/-- The selected packet and the Source spelling share the exact marker shape. -/
example (refs : Refs) (i : Input WithMetadata.Occurrence) (s : WithMetadata.Occurrence)
    (spelling : Source.Syn .typeName)
    (h : read refs i s = some (nested .pure .payable, spelling)) :
    ∃ e : Entry WithMetadata.Occurrence, WithMetadata.marker i.request s = some e.retainedText ∧
      e.annotations = [some .view, some .pure, some .payable] := by
  obtain ⟨e, _, hm, _, ha⟩ := read_attachment refs i s _ spelling h
  exact ⟨e, hm, ha.symm⟩

example {E : Source.Env} {scope : Option String} {refs : Refs} {ρ : RefTys}
    (typed : RefsTyped E scope refs ρ) (i : Input WithMetadata.Occurrence)
    (s : WithMetadata.Occurrence) (spelling : Source.Syn .typeName)
    (h : read refs i s = some (nested .pure .payable, spelling)) :
    spelling.tys E scope .memory = some
      [.fn false [.fn true [] [] (some .pure)] [.fn false [] [] (some .payable)]
        (some .view)] := read_tys typed i s _ spelling _ h rfl

/-- An empty packet still refuses before any reference reading is attempted. -/
example (refs : Refs) (r : Request) (s : WithMetadata.Occurrence) :
    read refs ⟨r, []⟩ s = none := rfl

/-- Actual positional packet-to-spelling success; this checks extraction, not
annotation legality or success of the fixture as a compiler Request. -/
example (refs : Refs) :
    let t := nested .pure .payable
    let site : WithMetadata.Occurrence :=
      .inr (.widths (.declaration (.callerScope 0)) 0 "")
    read refs ⟨Metadata.fixture "" t.spell, [⟨site, t.spell, partAnnotations t⟩]⟩ site =
      some (t, .fnType
        (.cons (.param (.fnType .nil (some .external) (some .pure) .nil) none none) .nil)
        none (some .view)
        (.cons (.param (.fnType .nil none (some .payable) .nil) none none) .nil)) := by
  dsimp only
  apply (read_eq_some _ _ _ _ _).mpr
  constructor
  · apply (WithMetadata.readAt_eq_some _ _ _).mpr
    refine ⟨⟨.inr (.widths (.declaration (.callerScope 0)) 0 ""),
      (nested .pure .payable).spell, partAnnotations (nested .pure .payable)⟩, ?_, ?_, ?_⟩
    · simp
    · simp only [WithMetadata.marker, Metadata.marker, Metadata.widths,
        Metadata.declaration, Metadata.fixture, Metadata.fixtureDeclaration,
        Option.bind_eq_bind, Option.bind_some, Option.map_some, List.getElem?_cons_zero]
      exact FunctionTypeRoundTrip.fnRow?_marker ""
        (FunctionTypeParserLaws.fnTy?_fnTyStr _ _ false) 0 []
    · exact (attachment_exact _ _).mp (readAnnotated_fn_roundtrip
        (by decide : (nested .pure .payable).Canon))
  · rfl

end TypeReading

namespace LocalReading

/-- Retain the original slot as evidence to be related, not silently replaced by
the inferred Source type. Representation coherence is a separate obligation. -/
structure Reading where
  name : String
  original : LocalTy
  tree : Part Mutability
  spelling : Source.Syn .typeName
  ty : Source.STy

/-- Read one selected root-function marker. This is a consumer, not a local-site
enumerator or a complete frame decoder. Prefix refusal prevents later duplicate
rows from selecting different annotations. No failed read falls back to another
type, and no success asserts nearest-name lookup or LocalTy representation. -/
def read (refs : Refs) (E : Source.Env) (scope : Option String)
    (i : Input WithMetadata.Occurrence) (owner : LocalOwner) (slot row : Nat) :
    Option Reading := do
  let L ← localTable i.request owner
  let (name, original) ← L[slot]?
  if fnRow? (original.shape.take row) "" = none then do
    let site : LocalSite := ⟨owner, slot, row, ""⟩
    let marker ← localMarker i.request site
    if fnRow? original.shape "" = some marker then do
      let (tree, spelling) ← TypeReading.read refs i (.inl (.inl site))
      let ty ← spelling.ty E scope .memory
      pure ⟨name, original, tree, spelling, ty⟩
    else none
  else none

/-- Exact carrier, first-row policy, packet read and direct Source inference.
These are equations of this partial reader, not new Request.Succeeds premises. -/
theorem read_eq_some (refs : Refs) (E : Source.Env) (scope : Option String)
    (i : Input WithMetadata.Occurrence) (owner : LocalOwner) (slot row : Nat) (out : Reading) :
    read refs E scope i owner slot row = some out ↔
      ∃ L marker, localTable i.request owner = some L ∧
        L[slot]? = some (out.name, out.original) ∧
        fnRow? (out.original.shape.take row) "" = none ∧
        localMarker i.request ⟨owner, slot, row, ""⟩ = some marker ∧
        fnRow? out.original.shape "" = some marker ∧
        TypeReading.read refs i (.inl (.inl ⟨owner, slot, row, ""⟩)) =
          some (out.tree, out.spelling) ∧
        out.spelling.ty E scope .memory = some out.ty := by
  cases out
  simp [read, Option.bind_eq_some_iff, and_assoc, Reading.mk.injEq]
  constructor
  · rintro ⟨L, hl, n, o, hs, hp, m, hm, hf, t, spelling, hr, ty, ht,
      rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨L, hl, hs, hp, m, hm, hf, hr, ht⟩
  · rintro ⟨L, hl, hs, hp, m, hm, hf, hr, ht⟩
    exact ⟨L, hl, _, _, hs, hp, m, hm, hf, _, _, hr, _, ht, rfl, rfl, rfl, rfl, rfl⟩

/-- Successful reading exposes the original slot and its actual inferred type. -/
theorem read_slot (refs : Refs) (E : Source.Env) (scope : Option String)
    (i : Input WithMetadata.Occurrence) (owner : LocalOwner) (slot row : Nat) (out : Reading)
    (h : read refs E scope i owner slot row = some out) :
    (∃ L, localTable i.request owner = some L ∧ L[slot]? = some (out.name, out.original)) ∧
      out.spelling.ty E scope .memory = some out.ty := by
  obtain ⟨L, _, hl, hs, _, _, _, _, ht⟩ := (read_eq_some _ _ _ _ _ _ _ _).mp h
  exact ⟨⟨L, hl, hs⟩, ht⟩

/-- The retained annotated tree still matches the selected packet. -/
theorem read_attachment (refs : Refs) (E : Source.Env) (scope : Option String)
    (i : Input WithMetadata.Occurrence) (owner : LocalOwner) (slot row : Nat) (out : Reading)
    (h : read refs E scope i owner slot row = some out) :
    ∃ e, i.entries.filter (fun e => decide
        (e.site = .inl (.inl (⟨owner, slot, row, ""⟩ : LocalSite)))) = [e] ∧
      WithMetadata.marker i.request e.site = some e.retainedText ∧ Attached e out.tree := by
  obtain ⟨_, _, _, _, _, _, _, hr, _⟩ := (read_eq_some _ _ _ _ _ _ _ _).mp h
  obtain ⟨e, he, hm, ha⟩ := (WithMetadata.readAt_eq_some _ _ _).mp
    ((TypeReading.read_eq_some _ _ _ _ _).mp hr).1
  have mem : e ∈ i.entries.filter (fun e => decide
      (e.site = .inl (.inl (⟨owner, slot, row, ""⟩ : LocalSite)))) := by rw [he]; simp
  have site := (List.mem_filter.mp mem).2
  simp only [decide_eq_true_eq] at site
  exact ⟨e, he, by simpa only [site] using hm, ha⟩

/-- A later marker cannot supply the Source annotation even if its text equals
the earlier marker: first-row selection remains part of the reading equation. -/
theorem read_first (refs : Refs) (E : Source.Env) (scope : Option String)
    (i : Input WithMetadata.Occurrence) (owner : LocalOwner) (slot row : Nat) (out : Reading)
    (h : read refs E scope i owner slot row = some out) :
    fnRow? (out.original.shape.take row) "" = none := by
  obtain ⟨_, _, _, _, hp, _⟩ := (read_eq_some _ _ _ _ _ _ _ _).mp h
  exact hp

/-- Refusal at a non-first row follows from the exposed original slot, not a
choice between equal erased Source programs. -/
theorem read_after_marker (refs : Refs) (E : Source.Env) (scope : Option String)
    (i : Input WithMetadata.Occurrence) (owner : LocalOwner) (slot row : Nat)
    (L : ECtx) (name : String) (original : LocalTy)
    (hl : localTable i.request owner = some L) (hs : L[slot]? = some (name, original))
    (hp : fnRow? (original.shape.take row) "" ≠ none) :
    read refs E scope i owner slot row = none := by
  cases h : read refs E scope i owner slot row with
  | none => rfl
  | some out =>
    exfalso
    obtain ⟨⟨L', hl', hs'⟩, _⟩ := read_slot refs E scope i owner slot row out h
    have sameL : L' = L := Option.some.inj (hl'.symm.trans hl)
    subst L'
    have sameTy : out.original = original :=
      congrArg Prod.snd (Option.some.inj (hs'.symm.trans hs))
    exact hp (by simpa only [sameTy] using read_first refs E scope i owner slot row out h)

private def text : String := (FunctionMutability.signature .pure).spell
private def rows : List (String × Nat) := [("#" ++ text, 0)]
private def packet (m : Source.Mutability) : Input WithMetadata.Occurrence :=
  ⟨FunctionMutability.request .pure,
    [⟨.inl (.inl ⟨.caller, 0, 0, ""⟩), text, [some m]⟩]⟩
private def output (m : Source.Mutability) : Reading :=
  ⟨"f", .val .uint 256 rows, .fn false (some m) .nil .nil,
    .fnType .nil none (some m) .nil, .fn false [] [] (some m)⟩

/-- The actual successful collision Request can supply either independent
annotation packet. The reader retains both its original slot and the annotation. -/
private theorem packet_read (refs : Refs) (E : Source.Env) (scope : Option String)
    (m : Source.Mutability) : read refs E scope (packet m) .caller 0 0 = some (output m) := by
  apply (read_eq_some _ _ _ _ _ _ _ _).mpr
  refine ⟨[("f", .val .uint 256 rows)], text, rfl, rfl, rfl, ?_, ?_, ?_, rfl⟩
  · change fnRow? rows "" = some text
    exact FunctionTypeRoundTrip.fnRow?_marker ""
      (FunctionTypeParserLaws.fnTy?_fnTyStr _ _ false) 0 []
  · exact FunctionTypeRoundTrip.fnRow?_marker ""
      (FunctionTypeParserLaws.fnTy?_fnTyStr _ _ false) 0 []
  · apply (TypeReading.read_eq_some _ _ _ _ _).mpr
    constructor
    · apply (WithMetadata.readAt_eq_some _ _ _).mpr
      refine ⟨⟨.inl (.inl ⟨.caller, 0, 0, ""⟩), text, [some m]⟩, ?_, ?_, ?_⟩
      · simp [packet]
      · change fnRow? rows "" = some text
        exact FunctionTypeRoundTrip.fnRow?_marker ""
          (FunctionTypeParserLaws.fnTy?_fnTyStr _ _ false) 0 []
      · exact (attachment_exact _ _).mp (readAnnotated_fn_roundtrip
          (α := Mutability) (ext := false) (a := some m) (ps := .nil) (rs := .nil)
          ⟨True.intro, True.intro⟩)
    · rfl

example (refs : Refs) (E : Source.Env) (scope : Option String) (m : Source.Mutability) :
    (packet m).request.Succeeds ∧
      read refs E scope (packet m) .caller 0 0 = some (output m) :=
  ⟨FunctionMutability.succeeds .pure, packet_read refs E scope m⟩

/-- Inspectable attachment at the actual local owner, not inferred provenance. -/
example (refs : Refs) (E : Source.Env) (scope : Option String) (m : Source.Mutability) :
    ∃ e, (packet m).entries.filter (fun e => decide
        (e.site = .inl (.inl (⟨.caller, 0, 0, ""⟩ : LocalSite)))) = [e] ∧
      WithMetadata.marker (packet m).request e.site = some e.retainedText ∧
      Attached e (output m).tree :=
  read_attachment refs E scope (packet m) .caller 0 0 (output m) (packet_read refs E scope m)

example (refs : Refs) (E : Source.Env) (scope : Option String) (m : Source.Mutability) :
    read refs E scope (packet m) .caller 1 0 = none := rfl

/-- The later row is refused for every spelling, including an identical marker.
No annotations at that later site can override the first retained marker. -/
example (refs : Refs) (E : Source.Env) (scope : Option String)
    (i : Input WithMetadata.Occurrence) (later : String)
    (h : localTable i.request .caller =
      some [("f", .val .uint 256 (rows ++ [("#" ++ later, 0)]))]) :
    read refs E scope i .caller 0 1 = none := by
  apply read_after_marker refs E scope i .caller 0 1 _ "f" _ h rfl
  change fnRow? rows "" ≠ none
  have hm : fnRow? rows "" = some text := FunctionTypeRoundTrip.fnRow?_marker ""
    (FunctionTypeParserLaws.fnTy?_fnTyStr _ _ false) 0 []
  rw [hm]
  exact Option.some_ne_none _

/-- Additive local-type entry point: retain every frozen primitive success.
Only a refusal of that same slot's frozen type reading reaches the function
marker reader. No failure of annotation reading is replaced with unrelated data;
reference locals and other shapes remain unresolved coverage obligations. -/
def slot (refs : Refs) (E : Source.Env) (scope : Option String)
    (i : Input WithMetadata.Occurrence) (owner : LocalOwner) (index row : Nat) :
    Option (String × Source.STy) := do
  let L ← localTable i.request owner
  let (name, original) ← L[index]?
  match Decode.localTy original with
  | some ty => some (name, ty)
  | none => (read refs E scope i owner index row).map fun out => (out.name, out.ty)

theorem slot_frozen (refs : Refs) (E : Source.Env) (scope : Option String)
    (i : Input WithMetadata.Occurrence) (owner : LocalOwner) (index row : Nat)
    (L : ECtx) (name : String) (original : LocalTy) (ty : Source.STy)
    (hl : localTable i.request owner = some L) (hs : L[index]? = some (name, original))
    (ht : Decode.localTy original = some ty) :
    slot refs E scope i owner index row = some (name, ty) := by
  simp [slot, hl, hs, ht]

theorem slot_function (refs : Refs) (E : Source.Env) (scope : Option String)
    (i : Input WithMetadata.Occurrence) (owner : LocalOwner) (index row : Nat)
    (L : ECtx) (name : String) (original : LocalTy)
    (hl : localTable i.request owner = some L) (hs : L[index]? = some (name, original))
    (ht : Decode.localTy original = none) :
    slot refs E scope i owner index row =
      (read refs E scope i owner index row).map (fun out => (out.name, out.ty)) := by
  simp [slot, hl, hs, ht]

/-- The supplied annotation, not the erased marker's original fixture label,
determines the function type at this successful direct Request. -/
example (refs : Refs) (E : Source.Env) (scope : Option String) (m : Source.Mutability) :
    slot refs E scope (packet m) .caller 0 0 = some ("f", .fn false [] [] (some m)) := by
  rw [slot_function refs E scope (packet m) .caller 0 0 _ "f" (.val .uint 256 rows)
    rfl rfl rfl, packet_read]
  rfl

/-- Frozen empty-shape primitives do not consume annotation packets or marker rows. -/
example (refs : Refs) (E : Source.Env) (scope : Option String)
    (i : Input WithMetadata.Occurrence) (name : String) (p : PrimTy) (row : Nat)
    (h : localTable i.request .caller = some [(name, .val p 256 [])]) :
    slot refs E scope i .caller 0 row = some (name, Source.Agreement.sourceTy p) :=
  slot_frozen refs E scope i .caller 0 row _ name (.val p 256 []) _ h rfl rfl

end LocalReading

end Solidity.Correctness.Lowering.Total.Decode.FullDomain.V2
