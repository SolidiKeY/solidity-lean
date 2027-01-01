import Solidity.Correctness.Elab.KnotStable.RankClosed.EncoderAnyRank
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryStatementValue

/-!
# Reached encoder statements at the entry value

The selector, standard and packed routes all satisfy `EncoderAnyRank.Reached.encoded`.
For this syntax, the entry value agrees with the landed value at every scheme
(`encoded_value`), even with extra roots for unchecked push power updates.
`transfer` carries a leading drop over at the reached statement and its original
encoder call, at their common reader. `leading_drop` discharges the comparison
using the paid encoder and the output count bound at the same knot.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EncoderGeneratedValue

open Semantics ElabV2 ElabV3 ElabAgree HoistBuiltinDecreases
open HoistBuiltinDecreases.Encodings (isEncoder)
open DispatchReserve (Scheme roots scheme value)
open EncodingRoute (Paid)
open EncoderAnyRank (Reached Transfer)
open EntryStatementValue (Base base_roots encoded_quiet valueAt withErrors)
open OutputCodings (Silent count)

variable {r extra : RawStmt → List RawExpr} {s : RawStmt}

private theorem push_roots_eq
    (support : ∀ t, (t matches .pushOpAssign .pow ..) = false → extra t = [])
    {V : RawExpr → Prop} (enc : Encoded V s) :
    s.flatMapDeep (withErrors fun t => r t ++ extra t) = s.flatMapDeep (withErrors r) := by
  induction enc with
  | word | memory | assign | byte =>
    rw [RawStmt.flatMapDeep_eq, RawStmt.flatMapDeep_eq]
    simp (disch := rfl) only [withErrors, support, RawStmt.blocks, List.flatMap_nil, List.append_nil]
  | loop _ _ ih =>
    rw [RawStmt.flatMapDeep_eq, RawStmt.flatMapDeep_eq]
    simp (disch := rfl) only [withErrors, support, List.append_nil,
      RawStmt.blocks, List.flatMap_cons, List.flatMap_nil]
    rw [List.flatMap_def, List.flatMap_def, List.map_congr_left ih]

/-- The entry and landed values agree on encoder statements. The base, custom-error
and push-power readers find no statement roots, including inside the loops. -/
theorem encoded_value (base : Base r)
    (support : ∀ t, (t matches .pushOpAssign .pow ..) = false → extra t = [])
    {V : RawExpr → Prop} (enc : Encoded V s) (S : ElabScope → Scheme) (sc : ElabScope) :
    EntryStatementValue.entryValue (fun t => r t ++ extra t) S (.stmt s) sc = value S (.stmt s) sc := by
  have quiet := encoded_quiet enc
  have entryNone := quiet (withErrors r) fun t h => by
    rw [withErrors, base t (by cases t <;> first | rfl | cases h)]
    cases t <;> first | rfl | cases h
  have landedNone := quiet roots fun t h => base_roots.2.1 t
    (by cases t <;> first | rfl | cases h)
  rw [← base_roots.2.2 S]
  simp only [EntryStatementValue.entryValue, valueAt,
    push_roots_eq (r := r) support enc, entryNone, landedNone]

variable [FreshNames] {C : Contract} {k : DecodeKnot C} {f : String} {args : List RawExpr}
  {sc : ElabScope} {u head : ElabScope → String → Nat}

/-- The strict leading comparison transfers at each statement reached at the same
knot as the output count bound, using the original parent and reader. -/
theorem transfer (base : Base r)
    (support : ∀ t, (t matches .pushOpAssign .pow ..) = false → extra t = [])
    (paid : Paid u) (builtin : sc.funs.all (·.1 != f) = true) (selected : isEncoder f = true)
    (out : OutputsWithin (fun e a => count (u sc) a ≤ count (u sc) e) k) :
    let S := fun sc => scheme (u sc) (head sc) .leading
    Transfer k (value S) (EntryStatementValue.entryValue (fun t => r t ++ extra t) S) f args sc := by
  intro S s reached low
  have enc := reached.encoded (paid sc f selected builtin).hash out
  change EntryStatementValue.entryValue (fun t => r t ++ extra t) S (.stmt s) sc < value S (.hoist (.call f args)) sc
  rw [encoded_value base support enc]
  exact low

/-- At every reached encoder statement the entry value of the leading scheme
drops strictly from its parent encoder call. -/
theorem leading_drop (base : Base r)
    (support : ∀ t, (t matches .pushOpAssign .pow ..) = false → extra t = [])
    (paid : Paid u) (builtin : sc.funs.all (·.1 != f) = true) (selected : isEncoder f = true)
    (out : OutputsWithin (fun e a => count (u sc) a ≤ count (u sc) e) k)
    (reached : Reached k f args sc s) :
    let S := fun sc => scheme (u sc) (head sc) .leading
    EntryStatementValue.entryValue (fun t => r t ++ extra t) S (.stmt s) sc <
      EntryStatementValue.entryValue (fun t => r t ++ extra t) S (.hoist (.call f args)) sc :=
  transfer base support paid builtin selected out s reached
    (EncoderAnyRank.leading_drop paid builtin selected out reached)

-- Specialize to the measured knot using its own output count bound.
example {α : Type} [WellFoundedRelation α] [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : Call → ElabScope → α) (base : Base r)
    (support : ∀ t, (t matches .pushOpAssign .pow ..) = false → extra t = [])
    (paid : Paid u) (silent : ∀ sc f, Silent f → u sc f = 0)
    (builtin : sc.funs.all (·.1 != f) = true) (selected : isEncoder f = true)
    (reached : Reached (knotWith μ C) f args sc s) :
    let S := fun sc => scheme (u sc) (head sc) .leading
    EntryStatementValue.entryValue (fun t => r t ++ extra t) S (.stmt s) sc <
      EntryStatementValue.entryValue (fun t => r t ++ extra t) S (.hoist (.call f args)) sc :=
  leading_drop base support paid builtin selected
    (fun e reader v run => (SliceCodings.outputsWithin_count μ C silent e reader v run).1 sc) reached

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EncoderGeneratedValue.encoded_value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms encoded_value
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EncoderGeneratedValue.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms transfer
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EncoderGeneratedValue.leading_drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms leading_drop

end Solidity.ElabKnotLaws.RankClosed.EncoderGeneratedValue
