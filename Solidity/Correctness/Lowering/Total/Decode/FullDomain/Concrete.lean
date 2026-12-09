import Solidity.Correctness.Lowering.Total.Decode.FullDomain
import Solidity.Correctness.Lowering.Total.Decode.Self
import Solidity.Correctness.Lowering.Total.Versions.AddressEnvironment
import Solidity.Frontend.Checked.Check

/-! Concrete composition begins with positional annotated local reading.
H8005/H8006 authorize this companion; full coverage and association remain open. -/
namespace Solidity.Correctness.Lowering.Total.Decode.FullDomain.V2
open FunctionTypeDecode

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
  have hm : fnRow? rows "" = some text := FunctionTypeRoundTrip.fnRow?_marker ""
    (FunctionTypeParserLaws.fnTy?_fnTyStr _ _ false) 0 []
  apply (read_eq_some _ _ _ _ _ _ _ _).mpr
  refine ⟨[("f", .val .uint 256 rows)], text, rfl, rfl, rfl, ?_, ?_, ?_, rfl⟩
  · exact hm
  · exact hm
  · apply (TypeReading.read_eq_some _ _ _ _ _).mpr
    constructor
    · apply (WithMetadata.readAt_eq_some _ _ _).mpr
      refine ⟨⟨.inl (.inl ⟨.caller, 0, 0, ""⟩), text, [some m]⟩, ?_, ?_, ?_⟩
      · simp [packet]
      · exact hm
      · exact (attachment_exact _ _).mp (readAnnotated_fn_roundtrip
          (α := Mutability) (ext := false) (a := some m) (ps := .nil) (rs := .nil)
          ⟨True.intro, True.intro⟩)
    · rfl

/-- The later row is refused for every spelling, including an identical marker.
No annotations at that later site can override the first retained marker. -/
example (refs : Refs) (E : Source.Env) (scope : Option String)
    (i : Input WithMetadata.Occurrence) (later : String)
    (h : localTable i.request .caller =
      some [("f", .val .uint 256 (rows ++ [("#" ++ later, 0)]))]) :
    read refs E scope i .caller 0 1 = none := by
  have hm : fnRow? rows "" = some text := FunctionTypeRoundTrip.fnRow?_marker ""
    (FunctionTypeParserLaws.fnTy?_fnTyStr _ _ false) 0 []
  unfold read
  simp only [h, Option.bind_eq_bind, Option.bind_some, List.getElem?_cons_zero]
  change (if fnRow? rows "" = none then _ else none) = none
  rw [if_neg (by rw [hm]; exact Option.some_ne_none _)]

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
    (packet m).request.Succeeds ∧
      slot refs E scope (packet m) .caller 0 0 = some ("f", .fn false [] [] (some m)) ∧
      read refs E scope (packet m) .caller 1 0 = none := by
  refine ⟨FunctionMutability.succeeds .pure, ?_, rfl⟩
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

namespace FrameReading

/-- First root marker of one original local shape; this is a lookup consumer,
not the delegated exhaustive annotation-site enumeration. -/
def rootRow (original : LocalTy) : Option Nat :=
  original.shape.findIdx? fun row => (fnRow? [row] "").isSome

theorem rootRow_eq_some (original : LocalTy) (row : Nat) :
    rootRow original = some row ↔ ∃ h : row < original.shape.length,
      (fnRow? [original.shape[row]] "").isSome ∧
      ∀ j (hj : j < row), ¬(fnRow? [original.shape[j]'(Nat.lt_trans hj h)] "").isSome :=
  List.findIdx?_eq_some_iff_getElem

/-- The frozen primitive branch needs no marker or packet entry. Other slots
retain every refusal of the positional function reader. -/
private def binding (refs : Refs) (E : Source.Env) (scope : Option String)
    (i : Input WithMetadata.Occurrence) (owner : LocalOwner) (index : Nat)
    (original : LocalTy) : Option Source.STy :=
  match Decode.localTy original with
  | some ty => some ty
  | none => do
    let row ← rootRow original
    let out ← LocalReading.read refs E scope i owner index row
    pure out.ty

private def walk (refs : Refs) (E : Source.Env) (scope : Option String)
    (i : Input WithMetadata.Occurrence) (owner : LocalOwner) :
    Nat → ECtx → Option (List (String × Source.STy))
  | _, [] => some []
  | index, (name, original) :: rest => do
    let ty ← binding refs E scope i owner index original
    let tail ← walk refs E scope i owner (index + 1) rest
    pure ((name, ty) :: tail)

/-- Read the complete actual table, preserving order and duplicate names. A
failed slot fails the frame; no filtering or declaration-derived replacement. -/
def locals (refs : Refs) (E : Source.Env) (scope : Option String)
    (i : Input WithMetadata.Occurrence) (owner : LocalOwner) :
    Option (List (String × Source.STy)) := do
  let L ← localTable i.request owner
  walk refs E scope i owner 0 L

private theorem walk_names (refs : Refs) (E : Source.Env) (scope : Option String)
    (i : Input WithMetadata.Occurrence) (owner : LocalOwner) (L : ECtx) :
    ∀ index out, walk refs E scope i owner index L = some out → out.map Prod.fst = L.map Prod.fst := by
  induction L with
  | nil => intro index out h; cases h; rfl
  | cons head rest ih =>
    rcases head with ⟨name, original⟩
    intro index out h
    simp only [walk, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨ty, _, tail, ht, h⟩ := h
    cases h
    simpa only [List.map_cons] using congrArg (List.cons name) (ih (index + 1) tail ht)

theorem locals_names (refs : Refs) (E : Source.Env) (scope : Option String)
    (i : Input WithMetadata.Occurrence) (owner : LocalOwner) (out : List (String × Source.STy))
    (h : locals refs E scope i owner = some out) :
    ∃ L, localTable i.request owner = some L ∧ out.map Prod.fst = L.map Prod.fst := by
  obtain ⟨L, hl, hw⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨L, hl, walk_names refs E scope i owner L 0 out hw⟩

private theorem walk_frozen (refs : Refs) (E : Source.Env) (scope : Option String)
    (i : Input WithMetadata.Occurrence) (owner : LocalOwner) (L : ECtx) :
    ∀ index out, Decode.locals L = some out → walk refs E scope i owner index L = some out := by
  induction L with
  | nil => intro index out h; cases h; rfl
  | cons head rest ih =>
    rcases head with ⟨name, original⟩
    intro index out h
    simp only [Decode.locals, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨ty, ht, tail, hr, h⟩ := h
    cases h
    simp [walk, binding, ht, ih (index + 1) tail hr]

theorem locals_frozen (refs : Refs) (E : Source.Env) (scope : Option String)
    (i : Input WithMetadata.Occurrence) (owner : LocalOwner) (L : ECtx)
    (out : List (String × Source.STy)) (hl : localTable i.request owner = some L)
    (h : Decode.locals L = some out) : locals refs E scope i owner = some out := by
  simp only [locals, hl, Option.bind_eq_bind, Option.bind_some]
  exact walk_frozen refs E scope i owner L 0 out h

/-- H7965 chooses the actual active body table. Declaration return information
is still supplied separately by the landed metadata reader. -/
def owner (r : Request) : LocalOwner := match r.callee with
  | none => .caller
  | some _ => .callee

theorem owner_table (r : Request) :
    localTable r (owner r) = some (Decode.Metadata.ctxLocals r) := by
  cases h : r.callee <;> simp [owner, localTable, Decode.Metadata.ctxLocals, h]

def entry (T : Tables) (R : CallSpellExt.Registry) (refs : Refs)
    (i : Input WithMetadata.Occurrence) : Option Recursive.Contextual.Entry := do
  let r := i.request
  let u ← (Decode.Metadata.unit T R r.contract).toOption
  let L ← locals refs u.env (some contractName) i (owner r)
  let s ← Decode.Metadata.Slots.read T R r u.env L
  let C : Source.Ctx :=
    { env := u.env, scope := some contractName, locals := [],
      rets := s.rets, msgValue := s.msgValue }
  pure (C, .body, L)

/-- This body composition now consumes annotated actual locals. Tables and
reference resolution are still explicit component parameters; it is not the
fixed full-domain decoder certificate or a claim of independent association. -/
def body (T : Tables) (R : CallSpellExt.Registry) (refs : Refs)
    (i : Input WithMetadata.Occurrence) : Option SourceProgram :=
  (entry T R refs i).bind fun e => Recursive.Contextual.body T
    (Decode.Metadata.registry T R i.request.contract) e i.request.input.raw

/-- The composed body uses the original raw statements, with no rewritten input. -/
theorem body_entry (T : Tables) (R : CallSpellExt.Registry) (refs : Refs)
    (i : Input WithMetadata.Occurrence) (e : Recursive.Contextual.Entry)
    (h : entry T R refs i = some e) : body T R refs i =
      Recursive.Contextual.body T (Decode.Metadata.registry T R i.request.contract) e
        i.request.input.raw := by simp only [body, h, Option.bind_some]

/-- First-row selection cannot be displaced by a later duplicate marker. -/
example (later : String) : rootRow (.val .uint 256
    (LocalReading.rows ++ [("#" ++ later, 0)])) = some 0 := by
  have hm : fnRow? LocalReading.rows "" = some LocalReading.text :=
    FunctionTypeRoundTrip.fnRow?_marker ""
      (FunctionTypeParserLaws.fnTy?_fnTyStr _ _ false) 0 []
  simp [rootRow, LocalTy.shape, LocalReading.rows, List.findIdx?_cons,
    show fnRow? [("#" ++ LocalReading.text, 0)] "" = some LocalReading.text from hm]

/-- All primitive locals, including shadowed names, retain the frozen frame. -/
example (refs : Refs) (E : Source.Env) (scope : Option String)
    (i : Input WithMetadata.Occurrence)
    (h : localTable i.request .caller = some [("x", .val .bool 256 []), ("x", .val .uint 256 [])]) :
    locals refs E scope i .caller = some [("x", .bool), ("x", Source.Agreement.sourceTy .uint)] :=
  locals_frozen refs E scope i .caller _ _ h rfl

/-- The selected frame keeps every actual local name and its position, even when
declared slots are absent from c.locals. No declaration-slot padding is inferred. -/
theorem entry_names (T : Tables) (R : CallSpellExt.Registry) (refs : Refs)
    (i : Input WithMetadata.Occurrence) (C : Source.Ctx) (k : Source.SCtx)
    (L : List (String × Source.STy)) (h : entry T R refs i = some (C, k, L)) :
    L.map Prod.fst = (Decode.Metadata.ctxLocals i.request).map Prod.fst ∧
      L.length = (Decode.Metadata.ctxLocals i.request).length := by
  simp only [entry, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨u, _, L', hl, s, _, hout⟩ := h
  cases hout
  obtain ⟨original, ho, hn⟩ := locals_names refs u.env (some contractName) i (owner i.request) L hl
  rw [owner_table] at ho
  cases ho
  exact ⟨hn, by simpa only [List.length_map] using congrArg List.length hn⟩

/-- The actual successful collision Request reaches the complete frame reader. -/
example (refs : Refs) (E : Source.Env) (scope : Option String) (m : Source.Mutability) :
    (LocalReading.packet m).request.Succeeds ∧
    locals refs E scope (LocalReading.packet m) .caller =
      some [("f", .fn false [] [] (some m))] := by
  refine ⟨FunctionMutability.succeeds .pure, ?_⟩
  have hm : fnRow? LocalReading.rows "" = some LocalReading.text :=
    FunctionTypeRoundTrip.fnRow?_marker ""
      (FunctionTypeParserLaws.fnTy?_fnTyStr _ _ false) 0 []
  have hr : rootRow (.val .uint 256 LocalReading.rows) = some 0 := by
    apply (rootRow_eq_some _ _).mpr
    exact ⟨by decide, by change (fnRow? LocalReading.rows "").isSome = true; rw [hm]; rfl,
      by intro j hj; omega⟩
  change walk refs E scope (LocalReading.packet m) .caller 0
    [("f", .val .uint 256 LocalReading.rows)] = _
  have hb : binding refs E scope (LocalReading.packet m) .caller 0
      (.val .uint 256 LocalReading.rows) = some (.fn false [] [] (some m)) := by
    change (do
      let row ← rootRow (.val .uint 256 LocalReading.rows)
      let out ← LocalReading.read refs E scope (LocalReading.packet m) .caller 0 row
      pure out.ty) = _
    rw [hr]
    simp only [Option.bind_eq_bind, Option.bind_some, LocalReading.packet_read]
    rfl
  simp only [walk, hb, Option.bind_eq_bind, Option.bind_some]
  rfl

/-- Empty bodies retain the inferred entry frame exactly and consume no synthetic
statement. This conditional composition law is not a full-domain certificate. -/
example (T : Tables) (R : CallSpellExt.Registry) (refs : Refs)
    (i : Input WithMetadata.Occurrence) (C : Source.Ctx) (L : List (String × Source.STy))
    (he : entry T R refs i = some (C, .body, L)) (hr : i.request.input.raw = []) :
    body T R refs i = some ⟨C.env, C.rets, C.inModifier, .body,
      Source.tysOf L, Source.tysOf L, .nil⟩ ∧
      L.length = (Decode.Metadata.ctxLocals i.request).length := by
  constructor
  · rw [body_entry T R refs i _ he, hr]
    rfl
  · exact (entry_names T R refs i C .body L he).2

end FrameReading

namespace MarkedFrames

/-- The landed width/address/bytes reader cannot consume a function marker.
Consequently it cannot conceal a missing or inconsistent annotation packet
for a root-function marker. -/
theorem marked_no_function {original : LocalTy} {ty : Source.STy}
    (h : Decode.localTyB original = some ty) : FrameReading.rootRow original = none := by
  unfold Decode.localTyB at h
  split at h
  · simp [FrameReading.rootRow, LocalTy.shape, fnRow?, List.findIdx?_cons] <;> decide
  · unfold Decode.localTyA at h
    split at h
    · simp [FrameReading.rootRow, LocalTy.shape, fnRow?, List.findIdx?_cons] <;> decide
    · unfold Decode.localTyW at h
      split at h
      · rfl
      · cases h

/-- Add the landed marked reading of the supplied original type. The frame
traversal below supplies the actual indexed slot; this standalone helper does
not prove that lookup linkage. Existing successes keep their exact Source type. -/
def binding (refs : Refs) (E : Source.Env) (scope : Option String)
    (i : Input WithMetadata.Occurrence) (owner : LocalOwner) (index : Nat)
    (original : LocalTy) : Option Source.STy :=
  match FrameReading.binding refs E scope i owner index original with
  | some ty => some ty
  | none => Decode.localTyB original

theorem binding_frozen (refs : Refs) (E : Source.Env) (scope : Option String)
    (i : Input WithMetadata.Occurrence) (owner : LocalOwner) (index : Nat)
    (original : LocalTy) (ty : Source.STy)
    (h : FrameReading.binding refs E scope i owner index original = some ty) :
    binding refs E scope i owner index original = some ty := by simp only [binding, h]

/-- A function-marker refusal remains a refusal; fallback never manufactures
annotations or borrows another slot's reading. -/
theorem binding_function_refused (refs : Refs) (E : Source.Env) (scope : Option String)
    (i : Input WithMetadata.Occurrence) (owner : LocalOwner) (index row : Nat)
    (original : LocalTy)
    (h : FrameReading.binding refs E scope i owner index original = none)
    (hm : FrameReading.rootRow original = some row) :
    binding refs E scope i owner index original = none := by
  simp only [binding, h]
  cases hb : Decode.localTyB original with
  | none => rfl
  | some ty => have hn := marked_no_function hb; rw [hm] at hn; cases hn

private def walk (refs : Refs) (E : Source.Env) (scope : Option String)
    (i : Input WithMetadata.Occurrence) (owner : LocalOwner) :
    Nat → ECtx → Option (List (String × Source.STy))
  | _, [] => some []
  | index, (name, original) :: rest => do
    let ty ← binding refs E scope i owner index original
    let tail ← walk refs E scope i owner (index + 1) rest
    pure ((name, ty) :: tail)

/-- Complete actual-frame traversal; any failed slot fails the whole reading. -/
def locals (refs : Refs) (E : Source.Env) (scope : Option String)
    (i : Input WithMetadata.Occurrence) (owner : LocalOwner) :
    Option (List (String × Source.STy)) := do
  let L ← localTable i.request owner
  walk refs E scope i owner 0 L

private theorem walk_frozen (refs : Refs) (E : Source.Env) (scope : Option String)
    (i : Input WithMetadata.Occurrence) (owner : LocalOwner) (L : ECtx) :
    ∀ index out, FrameReading.walk refs E scope i owner index L = some out →
      walk refs E scope i owner index L = some out := by
  induction L with
  | nil => intro index out h; cases h; rfl
  | cons head rest ih =>
    rcases head with ⟨name, original⟩
    intro index out h
    simp only [FrameReading.walk, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨ty, ht, tail, hr, h⟩ := h
    cases h
    simp [walk, binding_frozen refs E scope i owner index original ty ht,
      ih (index + 1) tail hr]

/-- Every prior frame success, including mixed annotated function slots, is exact. -/
theorem locals_frozen (refs : Refs) (E : Source.Env) (scope : Option String)
    (i : Input WithMetadata.Occurrence) (owner : LocalOwner) (out : List (String × Source.STy))
    (h : FrameReading.locals refs E scope i owner = some out) :
    locals refs E scope i owner = some out := by
  obtain ⟨L, hl, hw⟩ := Option.bind_eq_some_iff.mp h
  exact Option.bind_eq_some_iff.mpr ⟨L, hl, walk_frozen refs E scope i owner L 0 out hw⟩

private theorem walk_names (refs : Refs) (E : Source.Env) (scope : Option String)
    (i : Input WithMetadata.Occurrence) (owner : LocalOwner) (L : ECtx) :
    ∀ index out, walk refs E scope i owner index L = some out → out.map Prod.fst = L.map Prod.fst := by
  induction L with
  | nil => intro index out h; cases h; rfl
  | cons head rest ih =>
    rcases head with ⟨name, original⟩
    intro index out h
    simp only [walk, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨ty, _, tail, ht, h⟩ := h
    cases h
    simpa only [List.map_cons] using congrArg (List.cons name) (ih (index + 1) tail ht)

theorem locals_names (refs : Refs) (E : Source.Env) (scope : Option String)
    (i : Input WithMetadata.Occurrence) (owner : LocalOwner) (out : List (String × Source.STy))
    (h : locals refs E scope i owner = some out) :
    ∃ L, localTable i.request owner = some L ∧ out.map Prod.fst = L.map Prod.fst := by
  obtain ⟨L, hl, hw⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨L, hl, walk_names refs E scope i owner L 0 out hw⟩

/-- Same metadata and return-slot reader, now with marked actual locals.
Reference representation, independent provenance and full coverage remain open. -/
def entry (T : Tables) (R : CallSpellExt.Registry) (refs : Refs)
    (i : Input WithMetadata.Occurrence) : Option Recursive.Contextual.Entry := do
  let r := i.request
  let u ← (Decode.Metadata.unit T R r.contract).toOption
  let L ← locals refs u.env (some contractName) i (FrameReading.owner r)
  let s ← Decode.Metadata.Slots.read T R r u.env L
  let C : Source.Ctx :=
    { env := u.env, scope := some contractName, locals := [],
      rets := s.rets, msgValue := s.msgValue }
  pure (C, .body, L)

theorem entry_frozen (T : Tables) (R : CallSpellExt.Registry) (refs : Refs)
    (i : Input WithMetadata.Occurrence) (e : Recursive.Contextual.Entry)
    (h : FrameReading.entry T R refs i = some e) : entry T R refs i = some e := by
  simp only [FrameReading.entry, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨u, hu, L, hl, s, hs, h⟩ := h
  cases h
  simp [entry, hu, locals_frozen refs u.env (some contractName) i _ L hl, hs]

/-- Reuse the recursive reader on the original raw input, without rewriting
operators from the ambient unchecked flag or choosing an overflow policy. -/
def body (T : Tables) (R : CallSpellExt.Registry) (refs : Refs)
    (i : Input WithMetadata.Occurrence) : Option SourceProgram :=
  (entry T R refs i).bind fun e => Recursive.Contextual.body T
    (Decode.Metadata.registry T R i.request.contract) e i.request.input.raw

theorem body_frozen (T : Tables) (R : CallSpellExt.Registry) (refs : Refs)
    (i : Input WithMetadata.Occurrence) (p : SourceProgram)
    (h : FrameReading.body T R refs i = some p) : body T R refs i = some p := by
  obtain ⟨e, he, hp⟩ := Option.bind_eq_some_iff.mp h
  exact Option.bind_eq_some_iff.mpr ⟨e, entry_frozen T R refs i e he, hp⟩

/-- Exact one-row address metadata is read from this original slot. -/
example (refs : Refs) (E : Source.Env) (scope : Option String)
    (i : Input WithMetadata.Occurrence) (owner : LocalOwner) (index : Nat) :
    binding refs E scope i owner index (.val .uint 256 [("#address", 20)]) =
      some (.address false) := by rfl

/-- Narrow widths remain narrow; no widening to the frozen uint256 is introduced. -/
example (refs : Refs) (E : Source.Env) (scope : Option String)
    (i : Input WithMetadata.Occurrence) (owner : LocalOwner) (index : Nat) :
    binding refs E scope i owner index (.val .uint 8 []) =
      some (.int ⟨false, 8, by decide⟩) := by rfl

/-- Inconsistent bytes metadata still refuses. -/
example (refs : Refs) (E : Source.Env) (scope : Option String)
    (i : Input WithMetadata.Occurrence) (owner : LocalOwner) (index : Nat) :
    binding refs E scope i owner index (.val .uint 8 [("#bytes", 2)]) = none := by rfl

/-- Actual slot positions survive the wider frame, with no declaration padding. -/
theorem entry_names (T : Tables) (R : CallSpellExt.Registry) (refs : Refs)
    (i : Input WithMetadata.Occurrence) (C : Source.Ctx) (k : Source.SCtx)
    (L : List (String × Source.STy)) (h : entry T R refs i = some (C, k, L)) :
    L.map Prod.fst = (Decode.Metadata.ctxLocals i.request).map Prod.fst ∧
      L.length = (Decode.Metadata.ctxLocals i.request).length := by
  simp only [entry, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨u, _, L', hl, s, _, hout⟩ := h
  cases hout
  obtain ⟨original, ho, hn⟩ := locals_names refs u.env (some contractName) i
    (FrameReading.owner i.request) L hl
  rw [FrameReading.owner_table] at ho
  cases ho
  exact ⟨hn, by simpa only [List.length_map] using congrArg List.length hn⟩

/-- Mixed exact metadata and duplicate names retain all three positions. -/
example (refs : Refs) (E : Source.Env) (scope : Option String)
    (i : Input WithMetadata.Occurrence) (owner : LocalOwner)
    (h : localTable i.request owner = some
      [("x", .val .uint 8 []), ("x", .val .uint 256 [("#address", 20)]),
       ("b", .val .uint 16 [("#bytes", 2)])]) :
    locals refs E scope i owner = some
      [("x", .int ⟨false, 8, by decide⟩), ("x", .address false),
       ("b", .fixedBytes 2 (by decide))] := by
  simp only [locals, h, Option.bind_eq_bind, Option.bind_some]
  rfl

/-- Empty bodies keep the whole new frame; the contextual reader does not trim
unused locals. This is a component control, not a Request success premise. -/
example (T : Tables) (R : CallSpellExt.Registry) (refs : Refs)
    (i : Input WithMetadata.Occurrence) (C : Source.Ctx) (L : List (String × Source.STy))
    (he : entry T R refs i = some (C, .body, L)) (hr : i.request.input.raw = []) :
    body T R refs i = some
      ⟨C.env, C.rets, C.inModifier, .body, Source.tysOf L, Source.tysOf L, .nil⟩ ∧
      L.length = (Decode.Metadata.ctxLocals i.request).length := by
  constructor
  · simp only [body, he, Option.bind_some, hr]
    rfl
  · exact (entry_names T R refs i C .body L he).2

/-- The successful direct function-valued Request still refuses an absent packet. -/
example (refs : Refs) (E : Source.Env) (scope : Option String) :
    let i := unresolved WithMetadata.Occurrence (FunctionMutability.request .pure)
    i.request.Succeeds ∧ binding refs E scope i .caller 0
      (.val .uint 256 LocalReading.rows) = none := by
  dsimp only
  refine ⟨FunctionMutability.succeeds .pure, ?_⟩
  have hm : fnRow? LocalReading.rows "" = some LocalReading.text :=
    FunctionTypeRoundTrip.fnRow?_marker ""
      (FunctionTypeParserLaws.fnTy?_fnTyStr _ _ false) 0 []
  have hr : FrameReading.rootRow (.val .uint 256 LocalReading.rows) = some 0 := by
    apply (FrameReading.rootRow_eq_some _ _).mpr
    exact ⟨by decide, by change (fnRow? LocalReading.rows "").isSome = true; rw [hm]; rfl,
      by intro j hj; omega⟩
  apply binding_function_refused refs E scope _ .caller 0 0 _ ?_ hr
  simp [FrameReading.binding, Decode.localTy, LocalReading.rows, hr,
    LocalReading.read, TypeReading.read, WithMetadata.readAt, Packet.read,
    unresolved, localTable, FunctionMutability.request]

/-- Frozen empty-body programs keep their entire intrinsic before/after frame. -/
example (T : Tables) (R : CallSpellExt.Registry) (refs : Refs)
    (i : Input WithMetadata.Occurrence) (C : Source.Ctx) (L : List (String × Source.STy))
    (he : FrameReading.entry T R refs i = some (C, .body, L))
    (hr : i.request.input.raw = []) : body T R refs i = some
      ⟨C.env, C.rets, C.inModifier, .body, Source.tysOf L, Source.tysOf L, .nil⟩ := by
  apply body_frozen T R refs i
  rw [FrameReading.body_entry T R refs i _ he, hr]
  rfl

end MarkedFrames

namespace StorageReading

/-- Read only an explicitly retained storage alias. A `.mem` slot does not
select between memory and calldata; that distinction is intentionally unresolved. -/
def alias : LocalTy → Option (RefTy × List (String × Nat))
  | .alias R rows => some (R, rows)
  | _ => none

private theorem alias_eq_some (original : LocalTy) (R : RefTy) (rows : List (String × Nat)) :
    alias original = some (R, rows) ↔ original = .alias R rows := by
  cases original <;> simp [alias]

structure Reading where
  name : String
  ref : RefTy
  rows : List (String × Nat)
  spelling : Source.Syn .typeName
  ty : Source.STy

/-- Read the actual indexed slot with the landed reference decoder. Unread
metadata at or below its root refuses before Source inference. Struct resolution
and independent annotation association remain separate obligations. -/
def read (E : Source.Env) (scope : Option String) (i : Input WithMetadata.Occurrence)
    (owner : LocalOwner) (index : Nat) : Option Reading := do
  let L ← localTable i.request owner
  let (name, original) ← L[index]?
  let (R, rows) ← alias original
  if ReferenceDecode.unread rows "" (.ref R) ≠ none then none else do
    let spelling ← (ReferenceDecode.spellRef i.request.contract rows "" .storage R).toOption
    let ty ← spelling.ty E scope .storage
    pure ⟨name, R, rows, spelling, ty⟩

private theorem except_some {ε α : Type} (x : Except ε α) (a : α) :
    x.toOption = some a ↔ x = .ok a := by cases x <;> simp [Except.toOption]

/-- Exact success links lookup, original reference and rows, spelling, and inference.
Nothing here substitutes declaration locals for the actual caller/callee table. -/
theorem read_eq_some (E : Source.Env) (scope : Option String) (i : Input WithMetadata.Occurrence)
    (owner : LocalOwner) (index : Nat) (out : Reading) :
    read E scope i owner index = some out ↔ ∃ L,
      localTable i.request owner = some L ∧
      L[index]? = some (out.name, .alias out.ref out.rows) ∧
      ReferenceDecode.unread out.rows "" (.ref out.ref) = none ∧
      ReferenceDecode.spellRef i.request.contract out.rows "" .storage out.ref = .ok out.spelling ∧
      out.spelling.ty E scope .storage = some out.ty := by
  rcases out with ⟨name, R, rows, spelling, ty⟩
  simp [read, Option.bind_eq_some_iff, alias_eq_some, Reading.mk.injEq,
    except_some]
  constructor
  · rintro ⟨L, hl, n, o, hi, R, rows, rfl, hu, t, hs, ty, ht,
      rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨L, hl, hi, hu, hs, ht⟩
  · rintro ⟨L, hl, hi, hu, hs, ht⟩
    exact ⟨L, hl, _, _, hi, _, _, rfl, hu, _, hs, _, ht, rfl, rfl, rfl, rfl, rfl⟩

/-- Reuse the landed representation theorem, conditional only on the explicit
struct-resolution obligations it requires. This is not a coverage assumption. -/
theorem read_rep (E : Source.Env) (scope : Option String) (i : Input WithMetadata.Occurrence)
    (owner : LocalOwner) (index : Nat) (out : Reading)
    (h : read E scope i owner index = some out)
    (resolved : ∀ s ∈ ReferenceDecode.structsRef out.ref, ∀ w,
      ReferenceDecode.written? i.request.contract s = some w →
        ∃ d, ReferenceDecode.Resolved E scope w d) :
    ReferenceDecode.Rep i.request.contract out.rows E scope "" .storage (.ref out.ref) out.ty := by
  obtain ⟨_, _, _, _, hs, ht⟩ := (read_eq_some E scope i owner index out).mp h
  obtain ⟨ty, htys, rep⟩ := ReferenceDecode.spellRef_typed out.ref "" .storage out.spelling hs resolved
  have he : out.spelling.ty E scope .storage = some ty := by
    simp [Source.Syn.ty, htys]
  cases Option.some.inj (ht.symm.trans he)
  exact rep

/-- At the public slot boundary, the original type always comes from lookup.
Keep every marked/annotated success, then try this same indexed storage alias. -/
def slot (refs : Refs) (E : Source.Env) (scope : Option String)
    (i : Input WithMetadata.Occurrence) (owner : LocalOwner) (index : Nat) : Option Source.STy := do
  let L ← localTable i.request owner
  let (_, original) ← L[index]?
  match MarkedFrames.binding refs E scope i owner index original with
  | some ty => some ty
  | none => (read E scope i owner index).map (·.ty)

theorem slot_frozen (refs : Refs) (E : Source.Env) (scope : Option String)
    (i : Input WithMetadata.Occurrence) (owner : LocalOwner) (index : Nat)
    (L : ECtx) (name : String) (original : LocalTy) (ty : Source.STy)
    (hl : localTable i.request owner = some L) (hi : L[index]? = some (name, original))
    (h : MarkedFrames.binding refs E scope i owner index original = some ty) :
    slot refs E scope i owner index = some ty := by simp only [slot, Option.bind_eq_bind, hl, Option.bind_some, hi, h]

/-- Non-alias slots cannot be rescued by the storage branch. -/
theorem read_nonalias (E : Source.Env) (scope : Option String) (i : Input WithMetadata.Occurrence)
    (owner : LocalOwner) (index : Nat) (L : ECtx) (name : String) (original : LocalTy)
    (hl : localTable i.request owner = some L) (hi : L[index]? = some (name, original))
    (ha : alias original = none) : read E scope i owner index = none := by
  simp only [read, Option.bind_eq_bind, hl, Option.bind_some, hi, ha, Option.bind_none]

/-- Ordinary function slots retain their annotation refusal under the new slot entry. -/
theorem slot_function_refused (refs : Refs) (E : Source.Env) (scope : Option String)
    (i : Input WithMetadata.Occurrence) (owner : LocalOwner) (index : Nat)
    (L : ECtx) (name : String) (p : PrimTy) (bits : Nat) (rows : List (String × Nat))
    (hl : localTable i.request owner = some L)
    (hi : L[index]? = some (name, .val p bits rows))
    (h : MarkedFrames.binding refs E scope i owner index (.val p bits rows) = none) :
    slot refs E scope i owner index = none := by
  simp only [slot, Option.bind_eq_bind, hl, Option.bind_some, hi, h,
    read_nonalias E scope i owner index L name _ hl hi rfl, Option.map_none]

/-- An unambiguous storage bool array keeps its original location and reference shape. -/
example (E : Source.Env) (scope : Option String) (i : Input WithMetadata.Occurrence)
    (owner : LocalOwner) (index : Nat) (L : ECtx)
    (hl : localTable i.request owner = some L)
    (hi : L[index]? = some ("xs", .alias (.array .bool) [])) :
    read E scope i owner index = some
      ⟨"xs", .array .bool, [], .array (.elem .bool) .none, .array .storage .bool none⟩ ∧
    ReferenceDecode.Rep i.request.contract [] E scope "" .storage
      (.ref (.array .bool)) (.array .storage .bool none) := by
  have hr : read E scope i owner index = some
      ⟨"xs", .array .bool, [], .array (.elem .bool) .none, .array .storage .bool none⟩ :=
    (read_eq_some E scope i owner index _).mpr ⟨L, hl, hi, rfl, rfl, rfl⟩
  exact ⟨hr, read_rep E scope i owner index _ hr (by simp [ReferenceDecode.structsRef, ReferenceDecode.structsTy])⟩

/-- A function marker below a reference leaf is not silently discarded. -/
example (E : Source.Env) (scope : Option String) (i : Input WithMetadata.Occurrence)
    (owner : LocalOwner) (index : Nat) (L : ECtx)
    (hl : localTable i.request owner = some L)
    (hi : L[index]? = some ("xs", .alias (.array .uint) [("[]#function()", 0)])) :
    read E scope i owner index = none := by
  simp only [read, Option.bind_eq_bind, hl, Option.bind_some, hi, alias]
  have hu : ReferenceDecode.unread [("[]#function()", 0)] "" (.ref (.array .uint)) ≠ none := by decide
  simp only [if_pos hu]

/-- Memory-shaped aliases are not reinterpreted as storage, regardless of body use. -/
example (E : Source.Env) (scope : Option String) (i : Input WithMetadata.Occurrence)
    (owner : LocalOwner) (index : Nat) (L : ECtx) (R : RefTy) (rows : List (String × Nat))
    (hl : localTable i.request owner = some L) (hi : L[index]? = some ("xs", .mem R rows)) :
    read E scope i owner index = none := read_nonalias E scope i owner index L "xs" _ hl hi rfl

/-- A frozen primitive still uses its actual indexed slot without reference inference. -/
example (refs : Refs) (E : Source.Env) (scope : Option String)
    (i : Input WithMetadata.Occurrence) (owner : LocalOwner) (index : Nat) (L : ECtx)
    (hl : localTable i.request owner = some L) (hi : L[index]? = some ("b", .val .bool 256 [])) :
    slot refs E scope i owner index = some .bool := slot_frozen refs E scope i owner index L "b" _ _ hl hi rfl

/-- The actual function-valued successful Request still refuses a missing packet. -/
example (refs : Refs) (E : Source.Env) (scope : Option String) :
    let i := unresolved WithMetadata.Occurrence (FunctionMutability.request .pure)
    i.request.Succeeds ∧ slot refs E scope i .caller 0 = none := by
  dsimp only
  refine ⟨FunctionMutability.succeeds .pure, ?_⟩
  have hm : fnRow? LocalReading.rows "" = some LocalReading.text :=
    FunctionTypeRoundTrip.fnRow?_marker ""
      (FunctionTypeParserLaws.fnTy?_fnTyStr _ _ false) 0 []
  have hr : FrameReading.rootRow (.val .uint 256 LocalReading.rows) = some 0 := by
    apply (FrameReading.rootRow_eq_some _ _).mpr
    exact ⟨by decide, by change (fnRow? LocalReading.rows "").isSome = true; rw [hm]; rfl,
      by intro j hj; omega⟩
  apply slot_function_refused refs E scope _ .caller 0
    [("f", .val .uint 256 LocalReading.rows)] "f" .uint 256 LocalReading.rows rfl rfl
  apply MarkedFrames.binding_function_refused refs E scope _ .caller 0 0 _ ?_ hr
  simp [FrameReading.binding, Decode.localTy, LocalReading.rows, hr,
    LocalReading.read, TypeReading.read, WithMetadata.readAt, Packet.read,
    unresolved, localTable, FunctionMutability.request]

end StorageReading

namespace ReferenceLocation

/-- The landed frame projection, without inventing a declaration for the caller. -/
def before (loc : Source.DataLoc) : Checker.Snapshot :=
  ⟨([("xs", ReferenceDecode.frameTy [] "xs" (.ref (.array .bool)) (some loc))], 0), {}⟩

def request (loc : Source.DataLoc) : Request :=
  ⟨{ vars := [] }, ⟨.ofPrefixes "se" "sp" "ie" "mv", none, [],
    { funs := [] }, before loc⟩, none⟩

/-- The approved mutability-only packet adds no location information. -/
def input (loc : Source.DataLoc) : Input WithMetadata.Occurrence :=
  unresolved WithMetadata.Occurrence (request loc)

def source (E : Source.Env) (loc : Source.DataLoc) : SourceProgram :=
  ⟨E, [], false, .body, [.array loc .bool none], [.array loc .bool none], .nil⟩

def annotated (E : Source.Env) (loc : Source.DataLoc) : LoopExhaustionReference.Program :=
  .ofSource (source E loc)

/-- Actual source type inference retains the distinct reference locations. -/
theorem source_type (E : Source.Env) (loc : Source.DataLoc) :
    (Source.Syn.array (.elem .bool) .none).ty E none loc = some (.array loc .bool none) := rfl

theorem input_eq : input .memory = input .calldata := by
  have h := ReferenceDecode.frameTy_memory_calldata [] "xs" (.ref (.array .bool))
  simpa only [input, unresolved, request, before] using
    congrArg (fun t : LocalTy => (unresolved WithMetadata.Occurrence
      (⟨{ vars := [] }, ⟨.ofPrefixes "se" "sp" "ie" "mv", none, [],
        { funs := [] }, ⟨([("xs", t)], 0), {}⟩⟩, none⟩ : Request))) h

/-- Empty direct requests pass the actual pipeline, without elabKernelTotal. -/
theorem succeeds (loc : Source.DataLoc) : (request loc).Succeeds :=
  ⟨_, _, _, _, AnnotationInputProposal.empty_caller_pipeline (request loc) rfl rfl⟩

theorem erased_ne (E : Source.Env) :
    (annotated E .memory).erase ≠ (annotated E .calldata).erase := by
  intro h
  have contexts := congrArg SourceProgram.before h
  cases contexts

/-- Even the current additive input cannot recover both independently supplied
readings. This does not claim a complete frontend projection or choose the still
open Source association. Proposed delta: positional original reference locations,
linked independently to actual local slots; declaration coherence remains open. -/
theorem no_exact_recovery (E : Source.Env)
    (decode : Input WithMetadata.Occurrence → Option SourceProgram) :
    ¬ (decode (input .memory) = some (annotated E .memory).erase ∧
       decode (input .calldata) = some (annotated E .calldata).erase) := by
  intro h
  exact erased_ne E (Option.some.inj (h.1.symm.trans (input_eq ▸ h.2)))

/-- Both requests succeed and actual Source inference distinguishes their input
contexts, but no decoder of the current packet recovers both original readings. -/
example (E : Source.Env) (decode : Input WithMetadata.Occurrence → Option SourceProgram) :
    (request .memory).Succeeds ∧ (request .calldata).Succeeds ∧
    (Source.Syn.array (.elem .bool) .none).ty E none .memory ≠
      (Source.Syn.array (.elem .bool) .none).ty E none .calldata ∧
    ¬ (decode (input .memory) = some (annotated E .memory).erase ∧
       decode (input .calldata) = some (annotated E .calldata).erase) := by
  refine ⟨succeeds _, succeeds _, ?_, no_exact_recovery E decode⟩
  rw [source_type, source_type]
  intro h
  cases h

end ReferenceLocation

namespace ReferenceLocation.Packet

/-- Independently supplied original location at an actual caller/callee slot. -/
structure Entry where
  owner : LocalOwner
  index : Nat
  location : Source.DataLoc
  deriving DecidableEq

/-- R11 additive successor: the existing mutability input is retained unchanged.
Attachment checks do not themselves establish original Source provenance. -/
structure Input where
  base : V2.Input WithMetadata.Occurrence
  locations : List Entry

def unresolved (base : V2.Input WithMetadata.Occurrence) : Input := ⟨base, []⟩

def project (i : Input) : Request := i.base.request

/-- Every prior input still projects to exactly the same Request and success domain. -/
theorem success_unresolved (base : V2.Input WithMetadata.Occurrence) :
    (project (unresolved base)).Succeeds ↔ base.request.Succeeds := Iff.rfl

/-- Check only the distinction retained by the actual local constructor.
This does not infer a location when memory and calldata are both possible. -/
def fits : LocalTy → Source.DataLoc → Bool
  | .alias _ _, .storage => true
  | .mem _ _, .memory | .mem _ _, .calldata => true
  | _, _ => false

def selected (i : Input) (owner : LocalOwner) (index : Nat) : List Entry :=
  i.locations.filter fun e => decide (e.owner = owner ∧ e.index = index)

/-- Reject absent/duplicate entries and inconsistent constructors at this slot;
other entries are not silently claimed to be globally validated. -/
def read (i : Input) (owner : LocalOwner) (index : Nat) : Option Source.DataLoc := do
  let L ← localTable (project i) owner
  let (_, original) ← L[index]?
  match selected i owner index with
  | [e] => if fits original e.location then some e.location else none
  | _ => none

/-- Exact positional attachment and constructor check, separate from provenance. -/
theorem read_eq_some (i : Input) (owner : LocalOwner) (index : Nat) (loc : Source.DataLoc) :
    read i owner index = some loc ↔ ∃ L name original e,
      localTable (project i) owner = some L ∧ L[index]? = some (name, original) ∧
      selected i owner index = [e] ∧ fits original e.location = true ∧ e.location = loc := by
  simp only [read, Option.bind_eq_bind, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨L, hl, ⟨name, original⟩, hi, h⟩
    cases hs : selected i owner index with
    | nil => simp [hs] at h
    | cons e rest =>
      cases rest with
      | cons a rest => simp [hs] at h
      | nil =>
        simp only [hs] at h
        split at h
        · rename_i hf
          exact ⟨L, name, original, e, hl, hi, rfl, hf, Option.some.inj h⟩
        · cases h
  · rintro ⟨L, name, original, e, hl, hi, hs, hf, rfl⟩
    exact ⟨L, hl, (name, original), hi, by simp only [hs, hf, if_true]⟩

/-- The selected entry belongs to this exact positional site. -/
theorem selected_site (i : Input) (owner : LocalOwner) (index : Nat) (e : Entry)
    (h : selected i owner index = [e]) : e.owner = owner ∧ e.index = index := by
  have hm : e ∈ selected i owner index := by rw [h]; simp
  exact of_decide_eq_true (List.mem_filter.mp hm).2

/-- The two original locations are retained as distinct packets over the identical Request. -/
def control (loc : Source.DataLoc) : Input :=
  ⟨ReferenceLocation.input loc, [⟨.caller, 0, loc⟩]⟩

example : project (control .memory) = project (control .calldata) := rfl
example : control .memory ≠ control .calldata := by intro h; cases h
example : read (control .memory) .caller 0 = some .memory := rfl
example : read (control .calldata) .caller 0 = some .calldata := rfl
example : (project (control .calldata)).Succeeds := ReferenceLocation.succeeds _
example : (project (unresolved (ReferenceLocation.input .memory))).Succeeds :=
  (success_unresolved _).mpr (ReferenceLocation.succeeds _)
example : read (unresolved (ReferenceLocation.input .memory)) .caller 0 = none := rfl
example : read ⟨ReferenceLocation.input .memory,
    [⟨.caller, 0, .storage⟩]⟩ .caller 0 = none := rfl
example : read ⟨ReferenceLocation.input .memory,
    [⟨.caller, 0, .memory⟩, ⟨.caller, 0, .calldata⟩]⟩ .caller 0 = none := rfl

/-- A successful attachment retains a real original slot and that exact packet site. -/
example (i : Input) (loc : Source.DataLoc) (h : read i .caller 0 = some loc) :
    ∃ L name original, ∃ e : Entry, localTable (project i) .caller = some L ∧
      L[0]? = some (name, original) ∧ e.owner = .caller ∧ e.index = 0 ∧ e.location = loc := by
  obtain ⟨L, name, original, e, hl, hi, hs, _, he⟩ := (read_eq_some _ _ _ _).mp h
  obtain ⟨ho, hn⟩ := selected_site i .caller 0 e hs
  exact ⟨L, name, original, e, hl, hi, ho, hn, he⟩

end ReferenceLocation.Packet

namespace LocatedFrames

abbrev Input := ReferenceLocation.Packet.Input

private def memory : LocalTy → Option (RefTy × List (String × Nat))
  | .mem R rows => some (R, rows)
  | _ => none

private theorem memory_eq_some (original : LocalTy) (R : RefTy) (rows : List (String × Nat)) :
    memory original = some (R, rows) ↔ original = .mem R rows := by
  cases original <;> simp [memory]

structure Reading where
  name : String
  ref : RefTy
  rows : List (String × Nat)
  location : Source.DataLoc
  spelling : Source.Syn .typeName
  ty : Source.STy

/-- Read the supplied location of this actual memory-shaped slot, then reuse
landed reference spelling and Source inference at that exact location. Unread
reference metadata remains a refusal, not an admission condition. -/
def read (E : Source.Env) (scope : Option String) (i : Input)
    (owner : LocalOwner) (index : Nat) : Option Reading := do
  let L ← localTable i.base.request owner
  let (name, original) ← L[index]?
  let (R, rows) ← memory original
  let loc ← ReferenceLocation.Packet.read i owner index
  if ReferenceDecode.unread rows "" (.ref R) ≠ none then none else do
    let spelling ← (ReferenceDecode.spellRef i.base.request.contract rows "" loc R).toOption
    let ty ← spelling.ty E scope loc
    pure ⟨name, R, rows, loc, spelling, ty⟩

/-- All data belongs to the selected original slot and its positional packet. -/
theorem read_eq_some (E : Source.Env) (scope : Option String) (i : Input)
    (owner : LocalOwner) (index : Nat) (out : Reading) :
    read E scope i owner index = some out ↔ ∃ L,
      localTable i.base.request owner = some L ∧
      L[index]? = some (out.name, .mem out.ref out.rows) ∧
      ReferenceLocation.Packet.read i owner index = some out.location ∧
      ReferenceDecode.unread out.rows "" (.ref out.ref) = none ∧
      ReferenceDecode.spellRef i.base.request.contract out.rows "" out.location out.ref = .ok out.spelling ∧
      out.spelling.ty E scope out.location = some out.ty := by
  rcases out with ⟨name, R, rows, loc, spelling, ty⟩
  simp [read, Option.bind_eq_some_iff, memory_eq_some, Reading.mk.injEq, StorageReading.except_some]
  constructor
  · rintro ⟨L, hl, n, o, hi, R, rows, rfl, loc, hp, hu, t, hs, ty, ht,
      rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨L, hl, hi, hp, hu, hs, ht⟩
  · rintro ⟨L, hl, hi, hp, hu, hs, ht⟩
    exact ⟨L, hl, _, _, hi, _, _, rfl, _, hp, hu, _, hs, _, ht,
      rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Conditional representation reuses the landed theorem; resolution and original
Source provenance are not inferred from successful attachment. -/
theorem read_rep (E : Source.Env) (scope : Option String) (i : Input)
    (owner : LocalOwner) (index : Nat) (out : Reading)
    (h : read E scope i owner index = some out)
    (resolved : ∀ s ∈ ReferenceDecode.structsRef out.ref, ∀ w,
      ReferenceDecode.written? i.base.request.contract s = some w →
        ∃ d, ReferenceDecode.Resolved E scope w d) :
    ReferenceDecode.Rep i.base.request.contract out.rows E scope "" out.location (.ref out.ref) out.ty := by
  obtain ⟨_, _, _, _, _, hs, ht⟩ := (read_eq_some E scope i owner index out).mp h
  obtain ⟨ty, htys, rep⟩ := ReferenceDecode.spellRef_typed out.ref "" out.location out.spelling hs resolved
  have he : out.spelling.ty E scope out.location = some ty := by simp [Source.Syn.ty, htys]
  cases Option.some.inj (ht.symm.trans he)
  exact rep

/-- Frozen marked, annotated and storage successes have priority even when the
new packet is missing or inconsistent. Only refusal reaches the located reader. -/
def slot (refs : Refs) (E : Source.Env) (scope : Option String)
    (i : Input) (owner : LocalOwner) (index : Nat) : Option Source.STy :=
  match StorageReading.slot refs E scope i.base owner index with
  | some ty => some ty
  | none => (read E scope i owner index).map (·.ty)

theorem slot_frozen (refs : Refs) (E : Source.Env) (scope : Option String)
    (i : Input) (owner : LocalOwner) (index : Nat) (ty : Source.STy)
    (h : StorageReading.slot refs E scope i.base owner index = some ty) :
    slot refs E scope i owner index = some ty := by simp only [slot, h]

private def walk (refs : Refs) (E : Source.Env) (scope : Option String)
    (i : Input) (owner : LocalOwner) : Nat → ECtx → Option (List (String × Source.STy))
  | _, [] => some []
  | index, (name, _) :: rest => do
    let ty ← slot refs E scope i owner index
    let tail ← walk refs E scope i owner (index + 1) rest
    pure ((name, ty) :: tail)

/-- Every actual slot is read in its original position; none is filtered or padded. -/
def locals (refs : Refs) (E : Source.Env) (scope : Option String)
    (i : Input) (owner : LocalOwner) : Option (List (String × Source.STy)) := do
  let L ← localTable i.base.request owner
  walk refs E scope i owner 0 L

private theorem walk_frozen (refs : Refs) (E : Source.Env) (scope : Option String)
    (i : Input) (owner : LocalOwner) (whole : ECtx)
    (hl : localTable i.base.request owner = some whole) (remaining : ECtx) :
    ∀ index out, whole.drop index = remaining →
      MarkedFrames.walk refs E scope i.base owner index remaining = some out →
      walk refs E scope i owner index remaining = some out := by
  induction remaining with
  | nil => intro index out _ h; cases h; rfl
  | cons head rest ih =>
    rcases head with ⟨name, original⟩
    intro index out htail h
    have hi := congrArg (fun xs : ECtx => xs[0]?) htail
    simp only [List.getElem?_drop, Nat.add_zero, List.getElem?_cons_zero] at hi
    have next : whole.drop (index + 1) = rest := by
      rw [List.drop_add_one_eq_tail_drop, htail]; rfl
    simp only [MarkedFrames.walk, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨ty, ht, tail, hr, h⟩ := h
    cases h
    have hs := slot_frozen refs E scope i owner index ty
      (StorageReading.slot_frozen refs E scope i.base owner index whole name original ty hl hi ht)
    simp [walk, hs, ih (index + 1) tail next hr]

/-- Prior complete-frame successes are kept for every new packet, without requiring
location entries for already successful slots. The index invariant is internal. -/
theorem locals_frozen (refs : Refs) (E : Source.Env) (scope : Option String)
    (i : Input) (owner : LocalOwner) (out : List (String × Source.STy))
    (h : MarkedFrames.locals refs E scope i.base owner = some out) :
    locals refs E scope i owner = some out := by
  obtain ⟨L, hl, hw⟩ := Option.bind_eq_some_iff.mp h
  exact Option.bind_eq_some_iff.mpr ⟨L, hl, walk_frozen refs E scope i owner L hl L 0 out rfl hw⟩

private theorem walk_names (refs : Refs) (E : Source.Env) (scope : Option String)
    (i : Input) (owner : LocalOwner) (L : ECtx) :
    ∀ index out, walk refs E scope i owner index L = some out → out.map Prod.fst = L.map Prod.fst := by
  induction L with
  | nil => intro index out h; cases h; rfl
  | cons head rest ih =>
    rcases head with ⟨name, original⟩
    intro index out h
    simp only [walk, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨ty, _, tail, ht, h⟩ := h
    cases h
    simpa only [List.map_cons] using congrArg (List.cons name) (ih (index + 1) tail ht)

theorem locals_names (refs : Refs) (E : Source.Env) (scope : Option String)
    (i : Input) (owner : LocalOwner) (out : List (String × Source.STy))
    (h : locals refs E scope i owner = some out) :
    ∃ L, localTable i.base.request owner = some L ∧ out.map Prod.fst = L.map Prod.fst := by
  obtain ⟨L, hl, hw⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨L, hl, walk_names refs E scope i owner L 0 out hw⟩

def entry (T : Tables) (R : CallSpellExt.Registry) (refs : Refs)
    (i : Input) : Option Recursive.Contextual.Entry := do
  let r := i.base.request
  let u ← (Decode.Metadata.unit T R r.contract).toOption
  let L ← locals refs u.env (some contractName) i (FrameReading.owner r)
  let s ← Decode.Metadata.Slots.read T R r u.env L
  let C : Source.Ctx :=
    { env := u.env, scope := some contractName, locals := [],
      rets := s.rets, msgValue := s.msgValue }
  pure (C, .body, L)

theorem entry_frozen (T : Tables) (R : CallSpellExt.Registry) (refs : Refs)
    (i : Input) (e : Recursive.Contextual.Entry)
    (h : MarkedFrames.entry T R refs i.base = some e) : entry T R refs i = some e := by
  simp only [MarkedFrames.entry, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨u, hu, L, hl, s, hs, h⟩ := h
  cases h
  simp [entry, hu, locals_frozen refs u.env (some contractName) i _ L hl, hs]

/-- The same original raw body and metadata registry. Fixed tables, independent
association, recursive correspondence and full Request coverage remain open. -/
def body (T : Tables) (R : CallSpellExt.Registry) (refs : Refs)
    (i : Input) : Option SourceProgram :=
  (entry T R refs i).bind fun e => Recursive.Contextual.body T
    (Decode.Metadata.registry T R i.base.request.contract) e i.base.request.input.raw

theorem body_frozen (T : Tables) (R : CallSpellExt.Registry) (refs : Refs)
    (i : Input) (p : SourceProgram)
    (h : MarkedFrames.body T R refs i.base = some p) : body T R refs i = some p := by
  obtain ⟨e, he, hp⟩ := Option.bind_eq_some_iff.mp h
  exact Option.bind_eq_some_iff.mpr ⟨e, entry_frozen T R refs i e he, hp⟩

/-- Source inference follows the independently supplied location, including calldata. -/
example (E : Source.Env) (scope : Option String) :
    read E scope (ReferenceLocation.Packet.control .calldata) .caller 0 = some
      ⟨"xs", .array .bool, [], .calldata, .array (.elem .bool) .none,
        .array .calldata .bool none⟩ ∧
    ReferenceDecode.Rep { vars := [] } [] E scope "" .calldata
      (.ref (.array .bool)) (.array .calldata .bool none) := by
  have h : read E scope (ReferenceLocation.Packet.control .calldata) .caller 0 = some
      ⟨"xs", .array .bool, [], .calldata, .array (.elem .bool) .none,
        .array .calldata .bool none⟩ := rfl
  exact ⟨h, read_rep E scope _ .caller 0 _ h (by simp [ReferenceDecode.structsRef, ReferenceDecode.structsTy])⟩

/-- Both locations reach complete actual frames over the same successful Request. -/
example (refs : Refs) (E : Source.Env) (scope : Option String) :
    locals refs E scope (ReferenceLocation.Packet.control .memory) .caller =
      some [("xs", .array .memory .bool none)] ∧
    locals refs E scope (ReferenceLocation.Packet.control .calldata) .caller =
      some [("xs", .array .calldata .bool none)] ∧
    (ReferenceLocation.Packet.project (ReferenceLocation.Packet.control .calldata)).Succeeds :=
  ⟨rfl, rfl, ReferenceLocation.succeeds _⟩

/-- A missing new location does not erase an already successful storage slot. -/
example (refs : Refs) (E : Source.Env) (scope : Option String)
    (i : Input) (owner : LocalOwner) (index : Nat) (L : ECtx)
    (hl : localTable i.base.request owner = some L)
    (hi : L[index]? = some ("xs", .alias (.array .bool) [])) :
    slot refs E scope i owner index = some (.array .storage .bool none) := by
  apply slot_frozen
  simp only [StorageReading.slot, Option.bind_eq_bind, hl, Option.bind_some, hi]
  have hr : StorageReading.read E scope i.base owner index = some
      ⟨"xs", .array .bool, [], .array (.elem .bool) .none, .array .storage .bool none⟩ :=
    (StorageReading.read_eq_some E scope i.base owner index _).mpr ⟨L, hl, hi, rfl, rfl, rfl⟩
  change (StorageReading.read E scope i.base owner index).map (·.ty) = _
  rw [hr]
  rfl

/-- Empty bodies already accepted by the previous component remain exactly equal. -/
example (T : Tables) (R : CallSpellExt.Registry) (refs : Refs)
    (i : Input) (C : Source.Ctx) (L : List (String × Source.STy))
    (he : MarkedFrames.entry T R refs i.base = some (C, .body, L))
    (hr : i.base.request.input.raw = []) : body T R refs i = some
      ⟨C.env, C.rets, C.inModifier, .body, Source.tysOf L, Source.tysOf L, .nil⟩ := by
  apply body_frozen T R refs i
  simp only [MarkedFrames.body, he, Option.bind_some, hr]
  rfl

/-- Actual frame names and count remain exact after located decoding. -/
theorem entry_names (T : Tables) (R : CallSpellExt.Registry) (refs : Refs)
    (i : Input) (C : Source.Ctx) (k : Source.SCtx) (L : List (String × Source.STy))
    (h : entry T R refs i = some (C, k, L)) :
    L.map Prod.fst = (Decode.Metadata.ctxLocals i.base.request).map Prod.fst ∧
      L.length = (Decode.Metadata.ctxLocals i.base.request).length := by
  simp only [entry, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨u, _, L', hl, s, _, hout⟩ := h
  cases hout
  obtain ⟨original, ho, hn⟩ := locals_names refs u.env (some contractName) i
    (FrameReading.owner i.base.request) L hl
  rw [FrameReading.owner_table] at ho
  cases ho
  exact ⟨hn, by simpa only [List.length_map] using congrArg List.length hn⟩

/-- The actual new calldata reading reaches a complete intrinsic empty program. -/
example (refs : Refs) : ∃ p,
    body Decode.tables1 [] refs (ReferenceLocation.Packet.control .calldata) = some p ∧
    p.before = [.array .calldata .bool none] ∧ p.after = [.array .calldata .bool none] := by
  exact ⟨_, rfl, rfl, rfl⟩

/-- No unused local is trimmed by a newly located empty-body reading. -/
example (T : Tables) (R : CallSpellExt.Registry) (refs : Refs)
    (i : Input) (C : Source.Ctx) (L : List (String × Source.STy))
    (he : entry T R refs i = some (C, .body, L)) (hr : i.base.request.input.raw = []) :
    body T R refs i = some
      ⟨C.env, C.rets, C.inModifier, .body, Source.tysOf L, Source.tysOf L, .nil⟩ ∧
      L.length = (Decode.Metadata.ctxLocals i.base.request).length := by
  constructor
  · simp only [body, he, Option.bind_some, hr]; rfl
  · exact (entry_names T R refs i C .body L he).2

/-- Missing location data still refuses an ambiguous memory-shaped frame. -/
example (refs : Refs) (E : Source.Env) (scope : Option String) :
    locals refs E scope (ReferenceLocation.Packet.unresolved (ReferenceLocation.input .memory))
      .caller = none := rfl

/-- Nested function metadata is not ignored after a location has been supplied. -/
example (E : Source.Env) (scope : Option String) (i : Input)
    (owner : LocalOwner) (index : Nat) (L : ECtx)
    (hl : localTable i.base.request owner = some L)
    (hi : L[index]? = some ("xs", .mem (.array .uint) [("[]#function()", 0)])) :
    read E scope i owner index = none := by
  have hu : ReferenceDecode.unread [("[]#function()", 0)] "" (.ref (.array .uint)) ≠ none := by decide
  cases hp : ReferenceLocation.Packet.read i owner index <;>
    simp [read, hl, hi, memory, hp, hu]

end LocatedFrames

namespace Fixed

/-- Opaque reference spelling must not introduce a function-type constructor
outside the retained Part tree's annotation stream. This syntax check follows
array elements and mapping values; it is not nominal-layout provenance. -/
def referenceShape : Source.Syn .typeName → Bool
  | .fnType .. => false
  | .array t _ | .mapping _ _ t _ => referenceShape t
  | _ => true

/-- Parse exactly the retained UTF-8 bytes with the landed checked grammar.
Failure is a decoder gap, never a restriction on Request.Succeeds. Function
annotations belong to the independently supplied packet, not this opaque reader. -/
def reference (text : String) : Option (Source.Syn .typeName) := do
  let t ← (Frontend.Checked.parseType text.toUTF8.data.toList).toOption
  if referenceShape t then some t else none

theorem reference_eq_some (text : String) (t : Source.Syn .typeName) :
    reference text = some t ↔
      Frontend.Checked.parseType text.toUTF8.data.toList = .ok t ∧ referenceShape t = true := by
  simp [reference, Option.bind_eq_some_iff, StorageReading.except_some]

/-- The selected spelling derives the tokens of the exact retained byte input;
this is grammar evidence, not original Source or model-type association. -/
theorem reference_derives (text : String) (t : Source.Syn .typeName)
    (h : reference text = some t) :
    ∃ ps, Frontend.Checked.lex text.toUTF8.data.toList = .ok ps ∧
      t.Derives (Frontend.Checked.tokensOf ps) ∧ t.prec = true :=
  Frontend.Checked.parseType_derives ((reference_eq_some text t).mp h).1

/-- Located components supply their location separately through Part.loc. -/
def refs : Refs := ⟨reference, reference⟩

/-- One fixed executable choice of tables, call spelling and reference reader.
Environment correspondence, registry well-formedness, independent association
and full successful-domain coverage remain unproved. -/
def candidate (i : ReferenceLocation.Packet.Input) : Option SourceProgram :=
  LocatedFrames.body Decode.tablesT [Version.AddressEnvironment.spelling] refs i

/-- Fixed partial decoder: every landed address-version success wins exactly.
Only its refusal reaches the new actual-frame reader on the same input. The
legacy branch retains its own scoped-loop policy; it is not rewritten here. -/
def decode (i : ReferenceLocation.Packet.Input) : Option SourceProgram :=
  match Version.AddressEnvironment.decode i.base.request with
  | some p => some p
  | none => candidate i

theorem preserves (i : ReferenceLocation.Packet.Input) (p : SourceProgram)
    (h : Version.AddressEnvironment.decode i.base.request = some p) :
    decode i = some p := by simp only [decode, h]

/-- The original frozen decoder's complete Source program is unchanged. -/
theorem preserves_frozen (i : ReferenceLocation.Packet.Input) (p : SourceProgram)
    (h : Decode.decode i.base.request = some p) : decode i = some p :=
  preserves i p (Version.AddressEnvironment.preserves h)

/-- Even arbitrary extra packet data cannot displace a frozen primitive program. -/
example (packet : List ReferenceLocation.Packet.Entry) :
    let r : Request := ⟨{ vars := [] }, ⟨.ofPrefixes "se" "sp" "ie" "mv", none, [],
      { funs := [] }, ⟨([( "b", .val .bool 256 [])], 0), {}⟩⟩, none⟩
    let i : ReferenceLocation.Packet.Input := ⟨unresolved WithMetadata.Occurrence r, packet⟩
    ∃ p, decode i = some p ∧ p.before = [.bool] ∧ p.after = [.bool] := by
  dsimp only
  exact ⟨_, preserves_frozen _ _ rfl, rfl, rfl⟩

/-- Both branches consume this same Request; no unrelated fallback input is supplied. -/
theorem decode_eq_some (i : ReferenceLocation.Packet.Input) (p : SourceProgram) :
    decode i = some p ↔ Version.AddressEnvironment.decode i.base.request = some p ∨
      (Version.AddressEnvironment.decode i.base.request = none ∧ candidate i = some p) := by
  cases h : Version.AddressEnvironment.decode i.base.request <;> simp [decode, h]

/-- The new branch retains the exact entry, original raw statements and fixed registry.
This equation deliberately does not assert an independent Source association. -/
theorem new_branch (i : ReferenceLocation.Packet.Input) (p : SourceProgram)
    (old : Version.AddressEnvironment.decode i.base.request = none)
    (h : decode i = some p) :
    ∃ e, LocatedFrames.entry Decode.tablesT [Version.AddressEnvironment.spelling] refs i = some e ∧
      Recursive.Contextual.body Decode.tablesT
        (Decode.Metadata.registry Decode.tablesT [Version.AddressEnvironment.spelling] i.base.request.contract)
        e i.base.request.input.raw = some p := by
  have hc : candidate i = some p := by
    rcases (decode_eq_some i p).mp h with hp | ⟨_, hp⟩
    · rw [old] at hp; cases hp
    · exact hp
  exact Option.bind_eq_some_iff.mp hc

/-- A retained compound reference leaf is actually parsed and checked. -/
private theorem reference_array : (reference "bool[]").isSome = true := by
  change (if referenceShape (.array (.elem .bool) .none) then
    some (.array (.elem .bool) .none : Source.Syn .typeName) else none).isSome = true
  simp [referenceShape]

/-- Opaque syntax cannot smuggle an unrecorded function annotation into the type tree. -/
example : reference "function() external view" = none := by
  change (if referenceShape (.fnType .nil (some .external) (some .view) .nil) then
    some (.fnType .nil (some .external) (some .view) .nil : Source.Syn .typeName) else none) = none
  simp [referenceShape]

/-- UTF-8, not the lossy byte truncation of individual Unicode code points. -/
example : "é".toUTF8.data.toList = [195, 169] := by rfl

/-- Fixed decoding reaches the actual located calldata program without parameters. -/
example : ∃ p, decode (ReferenceLocation.Packet.control .calldata) = some p ∧
    p.before = [.array .calldata .bool none] ∧ p.after = [.array .calldata .bool none] := by
  exact ⟨_, rfl, rfl, rfl⟩

/-- On the fixed new branch, the actual empty input remains the selected raw body. -/
example (p : SourceProgram)
    (h : decode (ReferenceLocation.Packet.control .calldata) = some p) :
    ∃ e, LocatedFrames.entry Decode.tablesT [Version.AddressEnvironment.spelling] refs
        (ReferenceLocation.Packet.control .calldata) = some e ∧
      Recursive.Contextual.body Decode.tablesT
        (Decode.Metadata.registry Decode.tablesT [Version.AddressEnvironment.spelling] { vars := [] }) e [] = some p :=
  new_branch _ p rfl h

/-- Parsed references retain the checked grammar evidence even before type inference. -/
example : ∃ t ps, reference "bool[]" = some t ∧
    Frontend.Checked.lex "bool[]".toUTF8.data.toList = .ok ps ∧
    t.Derives (Frontend.Checked.tokensOf ps) ∧ t.prec = true := by
  cases h : reference "bool[]" with
  | none => have ha := reference_array; simp [h] at ha
  | some t =>
    obtain ⟨ps, hl, hd, hp⟩ := reference_derives _ _ h
    exact ⟨t, ps, rfl, hl, hd, hp⟩

/-- Change only the two ambient flags in the existing request; all positional
annotations, locations, metadata, locals and raw statements are retained. -/
def withAmbient (i : ReferenceLocation.Packet.Input) (u : Bool) (mode : Option OFMode) :
    ReferenceLocation.Packet.Input :=
  { i with base := { i.base with request := { i.base.request with
      input := { i.base.request.input with scope :=
        { i.base.request.input.scope with unchecked := u, overflow := mode } } } } }

/-- The current candidate does not inspect ambient mode flags. This exposes an
association obligation, not a proof that ambient modes are semantically irrelevant. -/
theorem candidate_withAmbient (i : ReferenceLocation.Packet.Input) (u : Bool)
    (mode : Option OFMode) : candidate (withAmbient i u mode) = candidate i := by
  have hw (E : Source.Env) (scope : Option String) (owner : LocalOwner)
      (L : ECtx) : ∀ index,
      LocatedFrames.walk refs E scope (withAmbient i u mode) owner index L =
        LocatedFrames.walk refs E scope i owner index L := by
    induction L with
    | nil => intro index; rfl
    | cons head rest ih =>
      intro index
      simp only [LocatedFrames.walk, ih]
      rfl
  simp only [candidate, LocatedFrames.body, LocatedFrames.entry, LocatedFrames.locals]
  simp only [withAmbient, localTable, FrameReading.owner] at hw ⊢
  simp only [hw]
  rfl

/-- Nondefault flags select this same candidate for every request and packet.
The legacy branch refuses these flags; this is not an admission criterion. -/
theorem decode_withAmbient (i : ReferenceLocation.Packet.Input) (u : Bool)
    (mode : Option OFMode) (h : u = true ∨ mode ≠ none) :
    decode (withAmbient i u mode) = candidate i := by
  rw [← candidate_withAmbient i u mode]
  have hp : Decode.plain (withAmbient i u mode).base.request = false := by
    rcases h with rfl | hm
    · simp [Decode.plain, withAmbient]
    · cases mode with
      | none => exact False.elim (hm rfl)
      | some m => simp [Decode.plain, withAmbient]
  have hr (raw : List RawStmt) :
      Decode.plain { (withAmbient i u mode).base.request with input :=
        { (withAmbient i u mode).base.request.input with raw := raw } } = false := hp
  simp only [decode, Version.AddressEnvironment.decode, Decode.decode, hp,
    Bool.false_eq_true, ↓reduceIte, Version.AddressEnvironment.candidate,
    Decode.Calls.decode, Decode.WithExpr.decode, hr]

namespace RawModes

/-- Direct one-local input: ambient mode and operator spelling are independent. -/
def request (u : Bool) (mode : Option OFMode) (raw : List RawStmt) : Request :=
  ⟨{ vars := [] }, ⟨.ofPrefixes "se" "sp" "ie" "mv", none, raw,
    { funs := [], unchecked := u, overflow := mode },
    ⟨([("x", .val .uint)], 1), {}⟩⟩, none⟩

def bump : RawStmt := .assign (.name "x") (.binop .add (.name "x") (.num 1))

def input (u : Bool) (mode : Option OFMode) (raw : List RawStmt) :
    ReferenceLocation.Packet.Input :=
  ReferenceLocation.Packet.unresolved (unresolved WithMetadata.Occurrence (request u mode raw))

/-- Nondefault ambient flags select the new reader, preserving its exact output. -/
theorem ambient (u : Bool) (mode : Option OFMode) (raw : List RawStmt)
    (h : u = true ∨ mode ≠ none) :
    decode (input u mode raw) = candidate (input false none raw) := by
  exact decode_withAmbient (input false none raw) u mode h

/-- The selected program retains the complete uint frame at both ends. -/
theorem ordinary : ∃ p, candidate (input false none [bump]) = some p ∧
    p.before = [Source.Agreement.sourceTy .uint] ∧
    p.after = [Source.Agreement.sourceTy .uint] := ⟨_, rfl, rfl, rfl⟩

/-- Explicit ignoring regions are still a gap of this fixed partial decoder. -/
theorem explicit_ignoring : decode (input false none [.checked .ignoring [bump]]) = none := rfl

example : ∃ p, decode (input true none [bump]) = some p ∧
    p.before = [Source.Agreement.sourceTy .uint] ∧
    p.after = [Source.Agreement.sourceTy .uint] := by
  simpa only [ambient _ _ [bump] (Or.inl rfl)] using ordinary

example : ∃ p, decode (input false (some .ignoring) [bump]) = some p ∧
    p.before = [Source.Agreement.sourceTy .uint] ∧
    p.after = [Source.Agreement.sourceTy .uint] := by
  simpa only [ambient false (some .ignoring) [bump] (Or.inr (by decide))] using ordinary

example : decode (input false none [.checked .ignoring [bump]]) ≠
    decode (input false (some .ignoring) [bump]) := by
  obtain ⟨p, hp, _, _⟩ := ordinary
  rw [explicit_ignoring, ambient false (some .ignoring) [bump] (Or.inr (by decide)), hp]
  exact Option.noConfusion

/-- Actual lowering preserves this ordinary raw add and the entire snapshot,
regardless of ambient flags. This alone is not Request.Succeeds. -/
theorem lowering (u : Bool) (mode : Option OFMode) :
    SuccessfulProductionRun (request u mode [bump]).input
      ⟨[bump], (request u mode [bump]).input.before⟩ := by
  simp only [SuccessfulProductionRun, request, lowerLoops, lowerList.eq_def, lowerStmt.eq_def, bump]
  rfl

/-- The explicit ignoring region survives lowering, including its body and mode. -/
theorem lowering_region :
    SuccessfulProductionRun (request false none [.checked .ignoring [bump]]).input
      ⟨[.checked .ignoring [bump]], (request false none [.checked .ignoring [bump]]).input.before⟩ := by
  simp only [SuccessfulProductionRun, request, lowerLoops, lowerList.eq_def, lowerStmt.eq_def, bump]
  rfl

/-- The refusal is downstream of a genuine lowering success, not a lowering filter. -/
example : SuccessfulProductionRun (request false none [.checked .ignoring [bump]]).input
      ⟨[.checked .ignoring [bump]], (request false none [.checked .ignoring [bump]]).input.before⟩ ∧
    decode (input false none [.checked .ignoring [bump]]) = none :=
  ⟨lowering_region, explicit_ignoring⟩

example : SuccessfulProductionRun (request true (some .ignoring) [bump]).input
      ⟨[bump], (request true (some .ignoring) [bump]).input.before⟩ ∧
    (decode (input true (some .ignoring) [bump])).isSome = true := by
  refine ⟨lowering _ _, ?_⟩
  obtain ⟨p, hp, _, _⟩ := ordinary
  rw [ambient _ _ [bump] (Or.inl rfl), hp]
  rfl

/-- The actual direct request succeeds through lowering, intrinsic elaboration
and placement under the existing open kernel hypothesis, for every ambient mode. -/
theorem succeeds (hk : Solidity.Goals.elabKernelTotal) (u : Bool) (mode : Option OFMode) :
    (request u mode [bump]).Succeeds := by
  letI : FreshNames := RawAddKernel.names
  have he : elabStmtsP RawAddKernel.contract [RawAddKernel.statement]
      { funs := [], unchecked := u, overflow := mode } (RawAddKernel.locals, 1) {} =
      .ok ((RawAddKernel.parts, (RawAddKernel.locals, 1)), {}) := by
    rw [show elabStmtsP RawAddKernel.contract [RawAddKernel.statement] = (do
      let P ← elabStmtP RawAddKernel.contract RawAddKernel.statement
      let Q ← elabStmtsP RawAddKernel.contract []
      pure (P ++ Q)) from (hk.1 RawAddKernel.contract).1.2.1 _ []]
    rw [elabStmtsP_nil]
    dsimp only [Bind.bind, ReaderT.bind, StateT.bind, Except.bind]
    rw [RawAddKernel.elaborated hk]
    rfl
  refine ⟨⟨[bump], (request u mode [bump]).input.before⟩,
    (request u mode [bump]).input.before, RawAddKernel.parts, ?_, lowering u mode, he, ?_⟩
  case refine_2 => rfl

/-- The newly read ambient-ignoring add is an actual successful pipeline, not
an input admitted by a decoder-success or frontend-origin premise. -/
example (hk : Solidity.Goals.elabKernelTotal) :
    (request false (some .ignoring) [bump]).Succeeds ∧
      (decode (input false (some .ignoring) [bump])).isSome = true := by
  refine ⟨succeeds hk _ _, ?_⟩
  obtain ⟨p, hp, _, _⟩ := ordinary
  rw [ambient false (some .ignoring) [bump] (Or.inr (by decide)), hp]
  rfl

end RawModes

end Fixed

namespace CarrierCoherence
/-- H7462 obstruction: successful direct requests and function-marker readings
need not satisfy Binding. The carrier is already in Request: this is a reader
gap, not missing annotations. Existing readers remain unchanged. -/
def request (p : PrimTy) : Request :=
  { FunctionMutability.request .pure with input :=
    { (FunctionMutability.request .pure).input with
      before := ⟨([("f", .val p 256 LocalReading.rows)], 0), {}⟩ } }
def input (p : PrimTy) (m : Source.Mutability) : Input WithMetadata.Occurrence :=
  ⟨request p, (LocalReading.packet m).entries⟩
def output (p : PrimTy) (m : Source.Mutability) : LocalReading.Reading :=
  { LocalReading.output m with original := .val p 256 LocalReading.rows }
theorem succeeds (p : PrimTy) : (request p).Succeeds :=
  ⟨_, _, _, _, AnnotationInputProposal.empty_caller_pipeline (request p) rfl rfl⟩
theorem read (refs : Refs) (E : Source.Env) (scope : Option String)
    (p : PrimTy) (m : Source.Mutability) : LocalReading.read refs E scope (input p m) .caller 0 0 = some (output p m) := by
  obtain ⟨L, marker, hl, hs, hp, hm, hf, ht, hty⟩ :=
    (LocalReading.read_eq_some _ _ _ _ _ _ _ _).mp
      (LocalReading.packet_read refs E scope m)
  apply (LocalReading.read_eq_some _ _ _ _ _ _ _ _).mpr
  exact ⟨[("f", .val p 256 LocalReading.rows)], marker, rfl, rfl, hp, hm, hf, ht, hty⟩
theorem boolean_not_binding (m : Source.Mutability) :
    ¬ SuccessfulExpr.Capture.Binding (.val .bool 256 LocalReading.rows)
      (.fn false [] [] (some m)) := by
  have scalar_ne_fn : ∀ {original ty},
      SuccessfulExpr.Capture.ScalarBinding original ty →
        ty ≠ .fn false [] [] (some m) := by
    intro original ty h; cases h with
    | ofKind k ws hm =>
      cases k with
      | boolean => intro heq; cases heq
      | integer i => intro heq; cases heq
      | address payable => cases payable <;> (intro heq; cases heq)
      | bytes n hn => intro heq; cases heq
  intro h; cases h with
  | scalar hs => exact scalar_ne_fn hs rfl
example (refs : Refs) (E : Source.Env) (scope : Option String) (m : Source.Mutability) :
    (input .bool m).request.Succeeds ∧
      ∃ out, LocalReading.read refs E scope (input .bool m) .caller 0 0 = some out ∧
        ¬ SuccessfulExpr.Capture.Binding out.original out.ty :=
  ⟨succeeds .bool, output .bool m, read refs E scope .bool m, boolean_not_binding m⟩
end CarrierCoherence

end Solidity.Correctness.Lowering.Total.Decode.FullDomain.V2

/-! # The fixed concrete full-domain loop decoder (H2010/H3765 increment)

One fixed `Recursive.Contextual.Contexts` value and the decoder over it.
Both readers take the entry of a declaration body from the landed declaration
(`Metadata.unit`), parameter and return-slot (`Callee.signature`, `Frame.mk?`)
decoders and the declaration's own retained header. The entry is `.body`:
`Request.elabScope` enters every callee body with `unchecked := false`, and
`Arms` enters recorded frames the same way; checkedness inside the body is
read by the traversal. No entry mode (constructor, self frame, modifiers,
overflow scope), metadata or input is guarded, filtered or replaced.
Refusals of the landed components (a constructor or unretained header, an
unreadable signature or unit) remain coverage gaps, not admission conditions.
Not claimed: `Request.Succeeds` coverage, the annotated-Source/erasure
association, carrier coherence, recorded-thunk correspondence or Binding. -/
namespace Solidity.Correctness.Lowering.Total.Decode.FullDomain.Concrete

open Recursive.Contextual (Entry Contexts)

/-- The fixed registry: the empty one of `Contextual.decode_frozen`; function
calls are spelled as written by the landed `Calls` reader. -/
abbrev R0 : CallSpellExt.Registry := []

/-- Entry of a declaration body: the contract's metadata unit environment, the
declaration's retained visibility and mutability, and its signature frame. -/
def declEntry (C : Contract) (d : FunDecl) : Option Entry := do
  let u ← (Metadata.unit tables1 R0 C).toOption
  let source ← d.sourceDecl
  let vis ← Callee.ordinaryVisibility source.callable
  let (ps, rs) ← Callee.signature d
  let f ← Source.Frame.mk? u.env (some contractName) ps rs .nil
    (Source.readsValue (some vis) (Callee.sourceMutability source.mutability)) false
  pure (f.ctx u.env (some contractName), .body, f.locals)

/-- **The fixed contexts.** An entered callee reads its own declaration; a
recorded frame reads the declaration `Contextual.recorded` selected for it. -/
def contexts : Contexts :=
  ⟨fun r c => declEntry r.contract c.declaration, fun r _ d => declEntry r.contract d⟩

/-- **The fixed concrete decoder.** -/
def decode (r : Request) : Option SourceProgram × List (RecFrame × Option SourceProgram) :=
  Recursive.Contextual.decode tables1 R0 contexts r

/-- The program reading of the request body. -/
def program (r : Request) : Option SourceProgram := (decode r).1

/-! ## Definitional laws -/

/-- Exact frame data: signature names and slots, retained header flags. -/
theorem declEntry_faithful {C : Contract} {d : FunDecl} {e : Entry}
    (h : declEntry C d = some e) :
    ∃ (u : Source.Syn .unit) (source : SourceFunction) (vis : Source.Visibility)
      (ps rs : Source.Syn (.list .param)) (f : Source.Frame), Metadata.unit tables1 R0 C = .ok u ∧
      d.sourceDecl = some source ∧ Callee.ordinaryVisibility source.callable = some vis ∧
      Callee.signature d = some (ps, rs) ∧
      f.names = d.params.map (fun p => some p.1) ∧ f.rnames = d.rets.map (fun p => some p.1) ∧
      Callee.Slots d.widths d.params f.ps ∧ Callee.Slots d.widths d.rets f.rs ∧
      f.msgValue = Source.readsValue (some vis) (Callee.sourceMutability source.mutability) ∧
      f.inModifier = false ∧ e = (f.ctx u.env (some contractName), .body, f.locals) := by
  simp only [declEntry, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  obtain ⟨u, hu, source, hs, vis, hv, ⟨ps, rs⟩, hsig, f, hf, rfl⟩ := h
  obtain ⟨g, hg, pn, rn, pts, rts, _, gm, gi⟩ := Callee.signature_frame hsig u.env
    (some contractName) .nil
    (Source.readsValue (some vis) (Callee.sourceMutability source.mutability)) false
  obtain rfl : f = g := Option.some.inj (hf.symm.trans hg)
  refine ⟨u, source, vis, ps, rs, f, ?_, hs, hv, hsig, pn, rn, pts, rts, gm, gi, rfl⟩
  cases hU : Metadata.unit tables1 R0 C <;> simp_all [Except.toOption]

/-- Every entry is the checked body context. -/
theorem declEntry_body {C : Contract} {d : FunDecl} {Γ : Source.Ctx} {k : Source.SCtx}
    {L : List (String × Source.STy)} (h : declEntry C d = some (Γ, k, L)) : k = .body := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he⟩ := declEntry_faithful h
  cases he; rfl

/-- **Caller branch.** -/
theorem program_caller {r : Request} (h : r.callee = none) :
    program r = Recursive.caller tables1 (Calls.expr tables1 R0) r := by
  simp only [program, decode, Recursive.Contextual.decode, h]

/-- **Entered branch**: the actual body at the read entry, with no mode guard. -/
theorem program_entered {r : Request} {c : CalleeRequest} (h : r.callee = some c) :
    program r = (declEntry r.contract c.declaration).bind
      (fun e => Recursive.Contextual.body tables1 R0 e r.input.raw) := by
  simp only [program, decode, Recursive.Contextual.decode, h]; rfl

/-- Nested loop bodies and `unchecked` items reach `Source` unchanged by the
lexical pass: inserting it changes neither successes nor refusals. -/
theorem program_entered_lexical {r : Request} {c : CalleeRequest} (h : r.callee = some c) :
    program r = Recursive.Contextual.enteredWithLexicalScopes tables1 R0 contexts r c := by
  rw [Recursive.Contextual.enteredWithLexicalScopes_eq, program_entered h]; rfl

/-- An entered success is typed at the checked body context of its declaration. -/
theorem program_entered_control {r : Request} {c : CalleeRequest} {p : SourceProgram}
    (h : r.callee = some c) (hp : program r = some p) : p.control = .body := by
  rw [program_entered h] at hp
  obtain ⟨⟨Γ, k, L⟩, he, hb⟩ := Option.bind_eq_some_iff.mp hp
  rw [declEntry_body he] at hb
  simp only [Recursive.Contextual.body, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at hb
  obtain ⟨_, _, _, _, rfl⟩ := hb
  rfl

/-- **Recorded frames**: each original frame, in order, with its reading. -/
theorem frames_eq (r : Request) : (decode r).2 =
    Recursive.Contextual.frames tables1 R0 contexts r r.input.scope.recs := rfl

theorem frames_original (r : Request) : (decode r).2.map Prod.fst = r.input.scope.recs :=
  Recursive.Contextual.frames_original _ _ _ _ _

/-- A recorded frame reads the selected declaration's body at its own entry. -/
theorem recorded_eq (r : Request) (rf : RecFrame) :
    Recursive.Contextual.recorded tables1 R0 contexts r rf =
      (Semantics.lookupBy rf.name (r.callee.map (·.scope) |>.getD r.input.scope.funs)).bind
        (fun d => (declEntry r.contract d).bind
          (fun e => Recursive.Contextual.body tables1 R0 e d.body)) := rfl

/-- **Frozen successes** are preserved exactly. -/
theorem program_frozen {r : Request} {s : SourceProgram} (h : Decode.decode r = some s) :
    program r = some s := Recursive.Contextual.decode_frozen contexts h

/-- **Agreement with `decodeV2`** on the caller branch. -/
theorem program_decodeV2 {r : Request} (h : r.callee = none) :
    program r = (Recursive.decodeV2 tables1 R0 r).1 := by
  rw [program_caller h, Recursive.decodeV2_program, Recursive.decode_caller h]

end Solidity.Correctness.Lowering.Total.Decode.FullDomain.Concrete
