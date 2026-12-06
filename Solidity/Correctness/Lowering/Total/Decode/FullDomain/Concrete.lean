import Solidity.Correctness.Lowering.Total.Decode.FullDomain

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

end Solidity.Correctness.Lowering.Total.Decode.FullDomain.V2
