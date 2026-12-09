import Solidity.Correctness.Lowering.Total.Decode.FullDomain.CarrierCoherence

/-! Kernel-checked controls for the H7462 coherent local-carrier reading.
The fixtures are the unchanged ones of `Concrete.lean` (`V2.CarrierCoherence`). -/
namespace Solidity.Examples.Lowering.Total.FullDomain.CarrierCoherence
open Solidity.Correctness.Lowering.Total
open Solidity.Correctness.Lowering.Total.Decode.FullDomain
open Solidity.Correctness.Lowering.Total.Decode.FullDomain.V2
open Solidity.Correctness.Lowering.Total.Decode.FullDomain.V2.LocalCarrier
open Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Capture (Binding)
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

/-- No Source type at all binds a `bool` slot carrying rows: the refusal below
loses no binding, whatever the annotations. -/
private theorem bool_rows {original : LocalTy} {τ : Source.STy} (h : Binding original τ)
    {ws : List (String × Nat)} (heq : original = .val .bool 256 ws) : ws = [] := by
  cases h with
  | scalar hs =>
    cases hs with
    | ofKind k ws' hm =>
      cases k with
      | boolean => cases heq; exact hm
      | integer i =>
        cases hi : i.signed <;> simp [Decode.SuccessfulExpr.Capture.ScalarKind.prim, hi] at heq
      | address _ | bytes _ _ => cases heq
  | enumeration | function | storage | memory => cases heq

/-- **H7462, resolved by exact refusal.** The successful direct Request with a
`bool` local under a function marker is refused by both versioned readers,
while the unchanged reader still succeeds; no Source type binds that slot. -/
example : (V2.CarrierCoherence.input .bool m).request.Succeeds ∧
    readCoherent refs E scope (V2.CarrierCoherence.input .bool m) .caller 0 0 = none ∧
    slotCoherent refs E scope (V2.CarrierCoherence.input .bool m) .caller 0 0 = none ∧
    (LocalReading.read refs E scope (V2.CarrierCoherence.input .bool m) .caller 0 0).isSome ∧
    ∀ τ, ¬ Binding (V2.CarrierCoherence.output .bool m).original τ := by
  have hr := V2.CarrierCoherence.read refs E scope .bool m
  have hn : readCoherent refs E scope (V2.CarrierCoherence.input .bool m) .caller 0 0 = none :=
    (readCoherent_eq_none refs E scope _ .caller 0 0).mpr (.inr ⟨_, hr, rfl⟩)
  refine ⟨V2.CarrierCoherence.succeeds .bool, hn, ?_, by rw [hr]; rfl, fun τ hb => ?_⟩
  · rw [slot_function, hn]; rfl
  · exact absurd (bool_rows hb rfl) (List.cons_ne_nil _ _)

/-- The refusal is exactly the carrier: `int` is refused as `bool` is. -/
example : readCoherent refs E scope (V2.CarrierCoherence.input .int m) .caller 0 0 = none ∧
    ¬ Binding (V2.CarrierCoherence.output .int m).original
      (V2.CarrierCoherence.output .int m).ty :=
  ⟨(readCoherent_eq_none refs E scope _ .caller 0 0).mpr
      (.inr ⟨_, V2.CarrierCoherence.read refs E scope .int m, rfl⟩),
    read_not_binding (V2.CarrierCoherence.read refs E scope .int m) rfl⟩

/-- **A coherent function-typed local.** The same successful Request with its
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
    .function { env := E, scope := scope, locals := [] } none (some m) .nil .nil rfl rfl (fixtureMarker m .uint)
  have hc := readCoherent_agrees refs E scope _ .caller 0 0 _ hr hb
  refine ⟨V2.CarrierCoherence.succeeds .uint, hc.trans hr.symm, ?_, hb⟩
  rw [slot_function, hc]; rfl

/-- **The existing H7462 example, for the unchanged reader.** -/
example : (V2.CarrierCoherence.input .bool m).request.Succeeds ∧
    ∃ out, LocalReading.read refs E scope (V2.CarrierCoherence.input .bool m) .caller 0 0 =
        some out ∧ ¬ Binding out.original out.ty :=
  ⟨V2.CarrierCoherence.succeeds .bool, _, V2.CarrierCoherence.read refs E scope .bool m,
    V2.CarrierCoherence.boolean_not_binding m⟩

end Fixture

/-- A direct Request whose only local is a frozen primitive without rows. -/
def scalarRequest (p : PrimTy) : Request :=
  { FunctionMutability.request .pure with input :=
    { (FunctionMutability.request .pure).input with
      before := ⟨([("b", .val p 256 [])], 0), {}⟩ } }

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
  have hs := slotCoherent_frozen refs E scope ⟨scalarRequest p, entries⟩ .caller 0 row
    [("b", .val p 256 [])] "b" _ _ rfl rfl rfl
  exact ⟨⟨_, _, _, _, AnnotationInputProposal.empty_caller_pipeline (scalarRequest p) rfl rfl⟩,
    hs, hs.trans (slotCoherent_slot refs E scope _ .caller 0 row _ _ hs).symm,
    frozen_binding rfl⟩

namespace Residual

/-! The obligation that remains after carrier coherence.  A marker with a named
component `T` is read through the supplied reference reader: one successful
Request and one packet, with a coherent carrier, infer different Source types
under different `refs`.  Relating `refs` to the marker spelling is the second
conjunct of `read_binding_iff`, not a carrier question. -/

private def tree (m : Source.Mutability) : Part V2.Mutability :=
  .fn false (some m) (.cons (.named "T") .nil) .nil
private def text : String := (tree .pure).spell
private def rows : List (String × Nat) := [("#" ++ text, 0)]
def request : Request :=
  { FunctionMutability.request .pure with input :=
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

theorem read (E : Source.Env) (scope : Option String) (e : Source.Elem)
    (m : Source.Mutability) :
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

/-- One successful Request, one packet, one coherent carrier: the coherent
reader keeps both readings, and their Source types differ with `refs` alone. -/
example (E : Source.Env) (scope : Option String) (m : Source.Mutability) :
    (input m).request.Succeeds ∧
    readCoherent (refsTo .bool) E scope (input m) .caller 0 0 = some (output .bool m) ∧
    readCoherent (refsTo .address) E scope (input m) .caller 0 0 =
      some (output .address m) ∧
    (output .bool m).original = (output .address m).original ∧
    (output .bool m).ty ≠ (output .address m).ty :=
  ⟨⟨_, _, _, _, AnnotationInputProposal.empty_caller_pipeline request rfl rfl⟩,
    (readCoherent_eq_some _ E scope _ .caller 0 0 _).mpr ⟨read E scope .bool m, rfl⟩,
    (readCoherent_eq_some _ E scope _ .caller 0 0 _).mpr ⟨read E scope .address m, rfl⟩,
    rfl, fun h => by cases h⟩

end Residual

end Solidity.Examples.Lowering.Total.FullDomain.CarrierCoherence
