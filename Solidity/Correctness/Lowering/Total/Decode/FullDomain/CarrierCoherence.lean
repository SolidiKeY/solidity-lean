import Solidity.Correctness.Lowering.Total.Decode.FullDomain.Concrete

/-! H7462: coherent local-carrier reading for the function-marker reader.

`LocalReading.read` never inspects the primitive and width of the `LocalTy` it
retains.  This module characterizes that gap exactly and adds versioned readers
next to the unchanged ones.  The carrier is the Request's own; no annotation is
invented and no Request is excluded.  The remaining `Binding` obligation is
carrier-independent (marker rows against the inferred type: the reference
reader `refs` and the marker spelling); it is stated, not assumed.  The target
`Solidity.Goals.lowerLoopsCorrect` remains Unstated. -/
namespace Solidity.Correctness.Lowering.Total.Decode.FullDomain.V2.LocalCarrier

open FunctionTypeDecode
open SuccessfulExpr.Capture (Binding ScalarBinding TypeWitness)

/-- The Request's own carrier of a function-typed local: a full-width `uint`
slot.  The marker rows are not inspected here; `LocalReading.read` reads them. -/
def carrier : LocalTy → Bool
  | .val .uint 256 _ => true
  | _ => false

/-- A carrier and its marker rows determine the slot. -/
theorem carrier_eq {t : LocalTy} (h : carrier t = true) : t = .val .uint 256 t.shape := by
  unfold carrier at h
  split at h
  · rfl
  · cases h

/-- `readSig` reads function types only, whatever the retained text. -/
theorem readSig_fn {s : String} {p : Part Unit} (h : readSig s = some p) :
    ∃ ext P R, p = .fn ext () P R := by
  unfold readSig at h
  split at h
  next hf =>
    rw [show part (s.length + 1) s = node (part s.length) (fnParts? s) from by
      show (if fnTy? s then _ else _) = _
      rw [if_pos hf]] at h
    cases hp : fnParts? s with
    | none => rw [hp] at h; cases h
    | some x =>
      obtain ⟨ps, rs, ext⟩ := x
      rw [hp] at h
      simp only [node, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨P, _, R, _, rfl⟩ := h
      exact ⟨ext, P, R, rfl⟩
  next => cases h

/-- Every success of the unchanged reader infers a Source function type.
This is an equation of the reader, not an assumption on its input. -/
theorem read_fn {refs : Refs} {E : Source.Env} {scope : Option String}
    {i : Input WithMetadata.Occurrence} {owner : LocalOwner} {slot row : Nat} {out}
    (h : LocalReading.read refs E scope i owner slot row = some out) :
    ∃ ext args rets m, out.ty = .fn ext args rets m := by
  obtain ⟨_, _, _, _, _, _, _, ht, hty⟩ := (LocalReading.read_eq_some _ _ _ _ _ _ _ _).mp h
  obtain ⟨hr, hs⟩ := (TypeReading.read_eq_some _ _ _ _ _).mp ht
  obtain ⟨e, _, _, hsig, _⟩ := (WithMetadata.readAt_eq_some _ _ _).mp hr
  obtain ⟨ext, P, R, he⟩ := readSig_fn hsig
  cases htree : out.tree with
  | elem _ | named _ | located _ _ => rw [htree] at he; cases he
  | fn ext' a ps rs =>
    rw [htree] at hs
    simp only [TypeReading.annotate, Part.typeName, Option.pure_def, Option.bind_eq_bind,
      Option.bind_eq_some_iff, Option.some.injEq] at hs
    obtain ⟨P', _, R', _, hsp⟩ := hs
    rw [← hsp] at hty
    simp only [Source.Syn.ty, Source.Syn.tys] at hty
    split at hty
    next τ heq =>
      split at heq
      · cases heq; exact ⟨_, _, _, _, (Option.some.inj hty).symm⟩
      · cases heq
    next => cases hty

/-- A common type witness of a Source function type has the value model `uint`. -/
theorem witness_fn {C : Contract} {S : Source.Ctx} {loc raw model rows t τ}
    (h : TypeWitness C S loc raw model rows t τ) {ext args rets m}
    (hτ : τ = .fn ext args rets m) : model = .uint := by
  cases h with
  | atom spelling _ _ => cases spelling <;> cases hτ
  | function => rfl
  | enumeration | structureType | array | fixed | mapping | bytesMapping | stringMapping =>
    cases hτ

/-- **Carrier inversion.** Only a full-width `uint` slot binds a Source function
type: no scalar, enumeration or reference binding has one. -/
theorem binding_fn {original : LocalTy} {ext args rets m}
    (h : Binding original (.fn ext args rets m)) : carrier original = true := by
  generalize hτ : Source.STy.fn ext args rets m = τ at h
  cases h with
  | scalar hs =>
    cases hs with
    | ofKind k ws hm =>
      cases k with
      | address payable => cases payable <;> cases hτ
      | boolean | integer _ | bytes _ _ => cases hτ
  | enumeration => cases hτ
  | function => rfl
  | storage C S w => cases witness_fn w hτ.symm
  | memory C S loc _ w => cases witness_fn w hτ.symm

/-- **H7462, exactly.** On every success of the unchanged reader, in particular
on every successful Request, the output satisfies `Binding` exactly when the
Request's own carrier is the function carrier and the marker rows bind the
inferred type.  The second conjunct does not mention the carrier's primitive
or width: it is the separate reference and spelling obligation. -/
theorem read_binding_iff {refs : Refs} {E : Source.Env} {scope : Option String}
    {i : Input WithMetadata.Occurrence} {owner : LocalOwner} {slot row : Nat} {out}
    (h : LocalReading.read refs E scope i owner slot row = some out) :
    Binding out.original out.ty ↔
      carrier out.original = true ∧ Binding (.val .uint 256 out.original.shape) out.ty := by
  obtain ⟨ext, args, rets, m, hty⟩ := read_fn h
  constructor
  · intro hb
    have hc : carrier out.original = true := binding_fn (hty ▸ hb)
    exact ⟨hc, carrier_eq hc ▸ hb⟩
  · rintro ⟨hc, hb⟩
    rw [carrier_eq hc]
    exact hb

/-- The precise refusal: any other carrier under a read marker violates `Binding`. -/
theorem read_not_binding {refs : Refs} {E : Source.Env} {scope : Option String}
    {i : Input WithMetadata.Occurrence} {owner : LocalOwner} {slot row : Nat} {out}
    (h : LocalReading.read refs E scope i owner slot row = some out)
    (hc : carrier out.original = false) : ¬ Binding out.original out.ty := fun hb => by
  rw [((read_binding_iff h).mp hb).1] at hc
  cases hc

/-- Versioned coherent reader, next to the unchanged `LocalReading.read`: the
same reading, refused exactly when the Request's own carrier is not the
function carrier.  It supplies no annotation and replaces no failure. -/
def readCoherent (refs : Refs) (E : Source.Env) (scope : Option String)
    (i : Input WithMetadata.Occurrence) (owner : LocalOwner) (slot row : Nat) :
    Option LocalReading.Reading :=
  (LocalReading.read refs E scope i owner slot row).filter fun out => carrier out.original

section Reader

variable (refs : Refs) (E : Source.Env) (scope : Option String)
  (i : Input WithMetadata.Occurrence) (owner : LocalOwner) (slot row : Nat)

theorem readCoherent_eq_some (out : LocalReading.Reading) :
    readCoherent refs E scope i owner slot row = some out ↔
      LocalReading.read refs E scope i owner slot row = some out ∧
        carrier out.original = true := by
  simp [readCoherent, Option.filter_eq_some_iff]

/-- Exact refusal: the unchanged reader's own refusal, or an incoherent carrier. -/
theorem readCoherent_eq_none :
    readCoherent refs E scope i owner slot row = none ↔
      LocalReading.read refs E scope i owner slot row = none ∨
        ∃ out, LocalReading.read refs E scope i owner slot row = some out ∧
          carrier out.original = false := by
  cases h : LocalReading.read refs E scope i owner slot row with
  | none => simp [readCoherent, h]
  | some out => cases hc : carrier out.original <;> simp [readCoherent, h, Option.filter, hc]

/-- Agreement: wherever the unchanged output satisfies `Binding`, it is kept. -/
theorem readCoherent_agrees (out : LocalReading.Reading)
    (h : LocalReading.read refs E scope i owner slot row = some out)
    (hb : Binding out.original out.ty) :
    readCoherent refs E scope i owner slot row = some out :=
  (readCoherent_eq_some refs E scope i owner slot row out).mpr
    ⟨h, ((read_binding_iff h).mp hb).1⟩

/-- Soundness of the carrier: a coherent output is a function slot with the
read marker, and satisfies `Binding` exactly when its marker rows bind the
inferred type.  The H7462 carrier gap is closed; no other obligation is added. -/
theorem readCoherent_sound (out : LocalReading.Reading)
    (h : readCoherent refs E scope i owner slot row = some out) :
    out.original = .val .uint 256 out.original.shape ∧
      (Binding out.original out.ty ↔ Binding (.val .uint 256 out.original.shape) out.ty) := by
  obtain ⟨hr, hc⟩ := (readCoherent_eq_some refs E scope i owner slot row out).mp h
  exact ⟨carrier_eq hc, (read_binding_iff hr).trans (and_iff_right hc)⟩

end Reader

/-- A frozen primitive reading is a scalar binding of that same slot. -/
theorem frozen_binding {original : LocalTy} {ty : Source.STy}
    (h : Decode.localTy original = some ty) : Binding original ty := by
  unfold Decode.localTy at h
  split at h
  next p =>
    cases h
    cases p with
    | bool => exact .scalar (.ofKind .boolean [] rfl)
    | uint => exact .scalar (.ofKind (.integer Source.IntTy.u256) [] rfl)
    | int => exact .scalar (.ofKind (.integer { Source.IntTy.u256 with signed := true }) [] rfl)
  next => cases h

/-- Versioned local-type entry point, next to the unchanged `LocalReading.slot`:
frozen primitive successes are kept; only their refusal reaches the coherent
function reader. -/
def slotCoherent (refs : Refs) (E : Source.Env) (scope : Option String)
    (i : Input WithMetadata.Occurrence) (owner : LocalOwner) (index row : Nat) :
    Option (String × Source.STy) := do
  let L ← localTable i.request owner
  let (name, original) ← L[index]?
  match Decode.localTy original with
  | some ty => some (name, ty)
  | none => (readCoherent refs E scope i owner index row).map fun out => (out.name, out.ty)

section Slot

variable (refs : Refs) (E : Source.Env) (scope : Option String)
  (i : Input WithMetadata.Occurrence) (owner : LocalOwner) (index row : Nat)

theorem slotCoherent_frozen (L : ECtx) (name : String) (original : LocalTy) (ty : Source.STy)
    (hl : localTable i.request owner = some L) (hs : L[index]? = some (name, original))
    (ht : Decode.localTy original = some ty) :
    slotCoherent refs E scope i owner index row = some (name, ty) := by
  simp [slotCoherent, hl, hs, ht]

theorem slotCoherent_function (L : ECtx) (name : String) (original : LocalTy)
    (hl : localTable i.request owner = some L) (hs : L[index]? = some (name, original))
    (ht : Decode.localTy original = none) :
    slotCoherent refs E scope i owner index row =
      (readCoherent refs E scope i owner index row).map (fun out => (out.name, out.ty)) := by
  simp [slotCoherent, hl, hs, ht]

/-- A reading retains exactly the selected slot of the Request's table. -/
theorem read_slot {L : ECtx} {name : String} {original : LocalTy} {out : LocalReading.Reading}
    (hl : localTable i.request owner = some L) (hs : L[index]? = some (name, original))
    (h : LocalReading.read refs E scope i owner index row = some out) :
    out.name = name ∧ out.original = original := by
  obtain ⟨L', _, hl', hs', _⟩ := (LocalReading.read_eq_some _ _ _ _ _ _ _ _).mp h
  cases hl.symm.trans hl'
  cases hs.symm.trans hs'
  exact ⟨rfl, rfl⟩

/-- Exact success: the selected slot, with its frozen scalar reading or its
coherent function reading.  Nothing is read from another slot. -/
theorem slotCoherent_some (name : String) (ty : Source.STy)
    (h : slotCoherent refs E scope i owner index row = some (name, ty)) :
      ∃ L original, localTable i.request owner = some L ∧
        L[index]? = some (name, original) ∧
        (Decode.localTy original = some ty ∨ Decode.localTy original = none ∧
          ∃ out, readCoherent refs E scope i owner index row = some out ∧ out.ty = ty) := by
  cases hl : localTable i.request owner with
  | none => simp [slotCoherent, hl] at h
  | some L =>
    cases hs : L[index]? with
    | none => simp [slotCoherent, hl, hs] at h
    | some entry =>
      obtain ⟨n, original⟩ := entry
      cases ht : Decode.localTy original with
      | some τ =>
        rw [slotCoherent_frozen refs E scope i owner index row L n original τ hl hs ht] at h
        cases h
        exact ⟨L, original, rfl, hs, .inl ht⟩
      | none =>
        rw [slotCoherent_function refs E scope i owner index row L n original hl hs ht] at h
        obtain ⟨out, ho, hx⟩ := Option.map_eq_some_iff.mp h
        cases hx
        have hr := ((readCoherent_eq_some refs E scope i owner index row out).mp ho).1
        obtain ⟨hn, _⟩ := read_slot refs E scope i owner index row hl hs hr
        exact ⟨L, original, rfl, hn ▸ hs, .inr ⟨ht, out, ho, rfl⟩⟩

/-- Soundness: a versioned success is a `Binding` of the selected slot exactly
when, for a function reading, its marker rows bind the inferred type; a frozen
scalar reading is a `Binding` outright. -/
theorem slotCoherent_sound (name : String) (ty : Source.STy)
    (h : slotCoherent refs E scope i owner index row = some (name, ty)) :
    ∃ L original, localTable i.request owner = some L ∧ L[index]? = some (name, original) ∧
      (Binding original ty ↔
        Decode.localTy original = some ty ∨ Binding (.val .uint 256 original.shape) ty) := by
  obtain ⟨L, original, hl, hs, ht | ⟨ht, out, ho, rfl⟩⟩ :=
    slotCoherent_some refs E scope i owner index row name ty h
  · exact ⟨L, original, hl, hs, fun _ => .inl ht, fun _ => frozen_binding ht⟩
  · have hr := ((readCoherent_eq_some refs E scope i owner index row out).mp ho).1
    obtain ⟨_, ho'⟩ := read_slot refs E scope i owner index row hl hs hr
    subst ho'
    refine ⟨L, _, hl, hs, fun hb => .inr ((readCoherent_sound refs E scope i owner index row out
      ho).2.mp hb), fun hb => ?_⟩
    rcases hb with hf | hb
    · rw [ht] at hf; cases hf
    · exact (readCoherent_sound refs E scope i owner index row out ho).2.mpr hb

/-- The versioned entry point never succeeds where the unchanged one refuses,
and never returns a different name or type. -/
theorem slotCoherent_slot (name : String) (ty : Source.STy)
    (h : slotCoherent refs E scope i owner index row = some (name, ty)) :
    LocalReading.slot refs E scope i owner index row = some (name, ty) := by
  obtain ⟨L, original, hl, hs, ht | ⟨ht, out, ho, rfl⟩⟩ :=
    slotCoherent_some refs E scope i owner index row name ty h
  · exact LocalReading.slot_frozen refs E scope i owner index row L name original ty hl hs ht
  · have hr := ((readCoherent_eq_some refs E scope i owner index row out).mp ho).1
    obtain ⟨hn, _⟩ := read_slot refs E scope i owner index row hl hs hr
    rw [LocalReading.slot_function refs E scope i owner index row L name original hl hs ht,
      hr, ← hn]
    rfl

/-- Agreement: an unchanged success whose slot satisfies `Binding` is kept. -/
theorem slotCoherent_agrees (L : ECtx) (name : String) (original : LocalTy) (ty : Source.STy)
    (hl : localTable i.request owner = some L) (hs : L[index]? = some (name, original))
    (h : LocalReading.slot refs E scope i owner index row = some (name, ty))
    (hb : Binding original ty) :
    slotCoherent refs E scope i owner index row = some (name, ty) := by
  cases ht : Decode.localTy original with
  | some τ =>
    rw [LocalReading.slot_frozen refs E scope i owner index row L name original τ hl hs ht] at h
    cases h
    exact slotCoherent_frozen refs E scope i owner index row L name original ty hl hs ht
  | none =>
    rw [LocalReading.slot_function refs E scope i owner index row L name original hl hs ht] at h
    obtain ⟨out, hr, hx⟩ := Option.map_eq_some_iff.mp h
    cases hx
    obtain ⟨_, ho⟩ := read_slot refs E scope i owner index row hl hs hr
    rw [slotCoherent_function refs E scope i owner index row L _ original hl hs ht,
      readCoherent_agrees refs E scope i owner index row out hr (ho ▸ hb)]
    rfl

end Slot

end Solidity.Correctness.Lowering.Total.Decode.FullDomain.V2.LocalCarrier
