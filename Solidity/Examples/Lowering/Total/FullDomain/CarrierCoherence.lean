import Solidity.Correctness.Lowering.Total.ConstructorPlacement
import Solidity.Correctness.Lowering.Total.FunctionTypeRoundTrip.Nat
import Solidity.Semantics.ExecutionObservation
import Solidity.Correctness.Lowering.Total.LoopExhaustionReference
import Solidity.Goals.ElabTotal
import Solidity.Correctness.Lowering.Sim.Expr.Operand
import Solidity.Correctness.Lowering.Total.Decode.Casts
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr
import Solidity.Correctness.Lowering.Total.Decode.SuccessfulStmt.Steps
import Solidity.Lowering.V07.AddressConversions
import Solidity.Frontend.Checked.Check

/-! Kernel-checked controls for the coherent local-carrier reading. -/
namespace Solidity.Examples.Lowering.Total.FullDomain.CarrierCoherence
open Solidity.Correctness.Lowering.Total
open Solidity.Correctness.Lowering.Total.Decode.FullDomain
open Solidity.Correctness.Lowering.Total.Decode.FullDomain.V2
open Solidity.Correctness.Lowering.Total.Decode.FullDomain.V2.LocalCarrier
open Decode.SuccessfulExpr.Capture (Binding TypeSpelling ParamSpelling)
open FunctionTypeDecode

section Fixture
variable (refs : Refs) (E : Source.Env) (scope : Option String) (m : Source.Mutability)

/-- The fixture's marker row is the canonical zero-argument internal spelling. -/
private theorem fixtureMarker (p : PrimTy) :
    fnRow? (V2.CarrierCoherence.output p m).original.shape "" = some (fnTyStr [] [] false) :=
  FunctionTypeRoundTrip.fnRow?_marker ""
    (FunctionTypeParserLaws.fnTy?_fnTyStr _ _ false) 0 []

/-- The versioned entry point reaches the function reader at the fixture slot. -/
private theorem slot_function (p : PrimTy) :
    slotCoherent refs E scope (V2.CarrierCoherence.input p m) .caller 0 0 =
      (readCoherent refs E scope (V2.CarrierCoherence.input p m) .caller 0 0).map
        fun out => (out.name, out.ty) :=
  slotCoherent_function refs E scope _ .caller 0 0
    [("f", (V2.CarrierCoherence.output p m).original)] "f" _ rfl rfl rfl

/-- **The coherent-carrier request, refused exactly.** The successful direct Request with
a `bool` local under a function marker is refused by both versioned readers.
The existing example still holds: the unchanged reader succeeds on it with an
output violating `Binding` (also by `V2.CarrierCoherence.boolean_not_binding`). -/
example : (V2.CarrierCoherence.input .bool m).request.Succeeds ∧
    readCoherent refs E scope (V2.CarrierCoherence.input .bool m) .caller 0 0 = none ∧
    slotCoherent refs E scope (V2.CarrierCoherence.input .bool m) .caller 0 0 = none ∧
    LocalReading.read refs E scope (V2.CarrierCoherence.input .bool m) .caller 0 0 =
      some (V2.CarrierCoherence.output .bool m) ∧
    ¬ Binding (V2.CarrierCoherence.output .bool m).original
      (V2.CarrierCoherence.output .bool m).ty := by
  have hr := V2.CarrierCoherence.read refs E scope .bool m
  have hn : readCoherent refs E scope (V2.CarrierCoherence.input .bool m) .caller 0 0 = none :=
    (readCoherent_eq_none refs E scope _ .caller 0 0).mpr (.inr ⟨_, hr, rfl⟩)
  refine ⟨V2.CarrierCoherence.succeeds .bool, hn, ?_, hr, read_not_binding hr rfl⟩
  rw [slot_function, hn]; rfl

/-- **A coherent function-typed local.** The successful Request with the
`uint` carrier keeps the unchanged reading, annotation included, and that
reading satisfies `Binding` outright. -/
example : (V2.CarrierCoherence.input .uint m).request.Succeeds ∧
    readCoherent refs E scope (V2.CarrierCoherence.input .uint m) .caller 0 0 =
      LocalReading.read refs E scope (V2.CarrierCoherence.input .uint m) .caller 0 0 ∧
    slotCoherent refs E scope (V2.CarrierCoherence.input .uint m) .caller 0 0 =
      some ("f", .fn false [] [] (some m)) ∧
    Binding (V2.CarrierCoherence.output .uint m).original
      (V2.CarrierCoherence.output .uint m).ty := by
  have hr := V2.CarrierCoherence.read refs E scope .uint m
  have hb : Binding (V2.CarrierCoherence.output .uint m).original
      (V2.CarrierCoherence.output .uint m).ty :=
    .function { env := E, scope := scope, locals := [] } none (some m) .nil .nil rfl rfl
      (fixtureMarker m .uint)
  have hc := readCoherent_agrees refs E scope _ .caller 0 0 _ hr hb
  refine ⟨V2.CarrierCoherence.succeeds .uint, hc.trans hr.symm, ?_, hb⟩
  rw [slot_function, hc]; rfl

end Fixture

/-- A direct Request whose only local is a frozen primitive without rows. -/
def scalarRequest (p : PrimTy) : Request := { FunctionMutability.request .pure with input :=
  { (FunctionMutability.request .pure).input with before := ⟨([("b", .val p)], 0), {}⟩ } }

/-- **A coherent scalar local.** For every packet, the versioned entry point
keeps the frozen reading, which is a `Binding`; no marker or annotation is
consumed. -/
example (refs : Refs) (E : Source.Env) (scope : Option String) (p : PrimTy)
    (entries : List (Entry WithMetadata.Occurrence)) (row : Nat) :
    (scalarRequest p).Succeeds ∧
    slotCoherent refs E scope ⟨scalarRequest p, entries⟩ .caller 0 row =
      some ("b", Source.Agreement.sourceTy p) ∧
    slotCoherent refs E scope ⟨scalarRequest p, entries⟩ .caller 0 row =
      LocalReading.slot refs E scope ⟨scalarRequest p, entries⟩ .caller 0 row ∧
    Binding (.val p 256 []) (Source.Agreement.sourceTy p) := by
  have hs := slotCoherent_agrees refs E scope ⟨scalarRequest p, entries⟩ .caller 0 row
    [("b", .val p 256 [])] "b" _ _ rfl rfl
    (LocalReading.slot_frozen refs E scope _ .caller 0 row _ "b" _ _ rfl rfl rfl)
    (frozen_binding rfl)
  exact ⟨⟨_, _, _, _, AnnotationInputProposal.empty_caller_pipeline _ rfl rfl⟩, hs,
    hs.trans (slotCoherent_slot refs E scope _ .caller 0 row _ hs).symm,
    frozen_binding rfl⟩

namespace Residual

/-! What carrier coherence does not give.  A marker with a named component `T`
is read through the supplied reference reader; one answering `bool` yields an
output violating `Binding` although Request, packet and carrier cohere.  The
second conjunct of `read_binding_iff` needs `refs` related to the marker
spelling: a semantic input delta, reported for review, not assumed here. -/

private def tree (m : Source.Mutability) : Part V2.Mutability :=
  .fn false (some m) (.cons (.named "T") .nil) .nil
private def text : String := (tree .pure).spell
private def rows : List (String × Nat) := [("#" ++ text, 0)]
def request : Request := { FunctionMutability.request .pure with input :=
  { (FunctionMutability.request .pure).input with
    before := ⟨([("f", .val .uint 256 rows)], 0), {}⟩ } }
def input (m : Source.Mutability) : Input WithMetadata.Occurrence :=
  ⟨request, [⟨.inl (.inl ⟨.caller, 0, 0, ""⟩), text, [some m]⟩]⟩
/-- A reference reader answering every unlocated name with one elementary type. -/
def refsTo (e : Source.Elem) : Refs := ⟨fun _ => some (.elem e), fun _ => none⟩
def output (e : Source.Elem) (m : Source.Mutability) : LocalReading.Reading :=
  ⟨"f", .val .uint 256 rows, tree m,
    .fnType (.cons (.param (.elem e) none none) .nil) none (some m) .nil,
    .fn false [e.ty .memory] [] (some m)⟩

theorem read (E : Source.Env) (scope : Option String) (e : Source.Elem) (m : Source.Mutability) :
    LocalReading.read (refsTo e) E scope (input m) .caller 0 0 = some (output e m) := by
  have hm : fnRow? rows "" = some text := FunctionTypeRoundTrip.fnRow?_marker ""
    (FunctionTypeParserLaws.fnTy?_fnTyStr _ _ false) 0 []
  apply (LocalReading.read_eq_some _ _ _ _ _ _ _ _).mpr
  refine ⟨[("f", .val .uint 256 rows)], text, rfl, rfl, rfl, hm, hm, ?_, rfl⟩
  apply (TypeReading.read_eq_some _ _ _ _ _).mpr
  refine ⟨(WithMetadata.readAt_eq_some _ _ _).mpr
    ⟨⟨.inl (.inl ⟨.caller, 0, 0, ""⟩), text, [some m]⟩, by simp [input], hm, ?_⟩, rfl⟩
  exact (attachment_exact _ _).mp (readAnnotated_fn_roundtrip (α := V2.Mutability)
    (ext := false) (a := some m) (ps := .cons (.named "T") .nil) (rs := .nil)
    ⟨⟨(by decide : FunctionTypeRoundTrip.NamedOk "T"), True.intro⟩, True.intro⟩)

/-- A spelled type denotes one Source type; only the `bool` atom denotes `bool`. -/
private theorem spelled {raw t} (h : TypeSpelling raw t) (E : Source.Env)
    (scope : Option String) (loc : Source.DataLoc) {a} (ht : t.tys E scope loc = some a) :
    a.length = 1 ∧ (a = [.bool] → raw = .named "bool") := by
  cases h with
  | atom hs =>
    cases ht
    refine ⟨rfl, fun hb => ?_⟩
    cases hs <;> first | rfl | (simp [Source.Elem.ty] at hb)
  | nominal path =>
    simp only [Source.Syn.tys, Option.map_eq_some_iff] at ht
    obtain ⟨τ, hτ, rfl⟩ := ht
    refine ⟨rfl, fun hb => ?_⟩
    cases hb
    simp only [Source.Env.userTy] at hτ
    split at hτ
    · split at hτ <;> cases hτ
    · cases hτ
  | array _ | fixed _ _ | mapping _ _ | function _ _ _ _ =>
    simp only [Source.Syn.tys] at ht
    repeat' split at ht
    all_goals first | (cases ht; exact ⟨rfl, fun hb => by cases hb⟩) | cases ht

/-- Spelled parameters denote one type each: no type, no parameter; the single
type `bool`, exactly the `bool` spelling at some location. -/
private theorem params {ss P} (h : ParamSpelling ss P) (E : Source.Env)
    (scope : Option String) {a} (ht : P.tys E scope .memory = some a) :
    (a = [] → ss = []) ∧ (a = [.bool] → ∃ loc ss' P', ParamSpelling ss' P' ∧
      ss = FunctionTypeRefs.Entry.key ⟨.named "bool", loc⟩ :: ss' ∧
      P'.tys E scope .memory = some []) := by
  cases h with
  | nil => cases ht; exact ⟨fun _ => rfl, fun hb => by cases hb⟩
  | cons loc hT hrest =>
    simp only [Source.Syn.tys] at ht
    split at ht
    next _ _ x y hx hy =>
      cases ht
      obtain ⟨hlen, hbool⟩ := spelled hT E scope _ hx
      obtain ⟨τ, rfl⟩ : ∃ τ, x = [τ] := by
        cases x with
        | nil => cases hlen
        | cons τ r => cases r with
          | nil => exact ⟨τ, rfl⟩
          | cons _ _ => simp at hlen
      refine ⟨fun hb => (by cases hb), fun hb => ?_⟩
      cases hb
      cases hbool rfl
      exact ⟨loc, _, _, hrest, rfl, hy⟩
    next => cases ht

/-- **Checked obstruction.** One successful Request, one packet, a coherent
carrier: under a reference reader answering `T` with `bool`, both the unchanged
and the coherent reader succeed and the output violates `Binding`.  Carrier
coherence alone is therefore not sound for `Binding`. -/
theorem not_binding (m : Source.Mutability) :
    ¬ Binding (output .bool m).original (output .bool m).ty := by
  have hm : fnRow? rows "" = some text := FunctionTypeRoundTrip.fnRow?_marker ""
    (FunctionTypeParserLaws.fnTy?_fnTyStr _ _ false) 0 []
  intro h
  generalize ho : (output .bool m).original = original at h
  generalize hτ : (output .bool m).ty = τ at h
  cases h with
  | scalar hs =>
    cases hs with
    | ofKind k _ _ => cases k with
      | address payable => cases payable <;> cases hτ
      | boolean | integer _ | bytes _ _ => cases hτ
  | enumeration => cases hτ
  | storage | memory => cases ho
  | function S vis mutability hP hR hp hr hf =>
    cases ho
    injection hτ with hext hargs hrets _
    subst hargs hrets
    obtain ⟨loc, _, _, hrest, rfl, hy⟩ := (params hP _ _ hp).2 rfl
    cases (params hrest _ _ hy).1 rfl
    cases (params hR _ _ hr).1 rfl
    rw [hm, ← hext] at hf
    have hf := Option.some.inj hf
    revert hf
    cases loc with
    | none => decide
    | some l => cases l <;> decide

example (E : Source.Env) (scope : Option String) (m : Source.Mutability) :
    (input m).request.Succeeds ∧
    readCoherent (refsTo .bool) E scope (input m) .caller 0 0 = some (output .bool m) ∧
    ¬ Binding (.val .uint 256 (output .bool m).original.shape) (output .bool m).ty := by
  have hc := (readCoherent_eq_some _ E scope _ .caller 0 0 _).mpr ⟨read E scope .bool m, rfl⟩
  exact ⟨⟨_, _, _, _, AnnotationInputProposal.empty_caller_pipeline request rfl rfl⟩, hc,
    mt (readCoherent_binding_iff _ E scope _ .caller 0 0 _ hc).2.mpr (not_binding m)⟩

end Residual

end Solidity.Examples.Lowering.Total.FullDomain.CarrierCoherence
