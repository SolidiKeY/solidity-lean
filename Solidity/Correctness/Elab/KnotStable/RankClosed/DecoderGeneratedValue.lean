import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryEnumNames
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryStatementValue
import Solidity.Correctness.Elab.KnotStable.RankClosed.RankTransfer

/-!
# Decoder-generated statements under augmented charges

`generated_roots` covers the memory copy and the decoded syntax of both the block and the bytes
cases, including loop bodies. `value_eq` transfers the old value to the augmented value of every
statement in that traversal. `statement` supplies the guarded generated-statement clause of
`DecodeLexLift.DecodeBounds` after comparing the prefix before the leading count.
-/

namespace Solidity.ElabKnotLaws.RankClosed.DecoderGeneratedValue

open Semantics ElabV2 ElabAgree
open HoistBuiltinDecreases.Decode (DecodeGenerated)
open HoistBuiltinDecreases.CallEntry (Decoded)
open DecodeLexLift (Undeclared)
open DispatchReserve (Scheme scheme value)
open EntryStatementValue (valueAt)
open EntryEnumNames (spread wide)
open OutputCodings (count)
open SliceDecodeCosts (Converts)
open StatementLexLift (Stays)

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {e : RawExpr} {s t : RawStmt}
  {rs : RawStmt → List RawExpr} {sc : ElabScope}

/-- Only calls, tries, sends, custom errors and the power update of a push can have roots. -/
def Supported (rs : RawStmt → List RawExpr) : Prop :=
  ∀ t, (t matches .call .. | .tryCall .. | .send .. | .requireErr .. | .revertErr ..
    | .pushOpAssign .pow _ _) = false → rs t = []

/-- The entry roots can be extended with power roots supported on push updates. -/
theorem supported_entry {power : RawStmt → List RawExpr} (base : EntryStatementValue.Base rs)
    (powerOnly : ∀ t, (t matches .pushOpAssign .pow _ _) = false → power t = []) :
    Supported (fun t => EntryStatementValue.withErrors rs t ++ power t) := by
  intro t outside
  have noBase : rs t = [] := base t (by cases t <;> first | rfl | cases outside)
  have noError : EntryStatementValue.errorRoots t = [] := by
    cases t <;> first | rfl | cases outside
  have noPower : power t = [] := powerOnly t (by
    cases t with
    | pushOpAssign op b r => cases op <;> first | rfl | cases outside
    | _ => rfl)
  simp only [EntryStatementValue.withErrors, noBase, noError, noPower, List.nil_append]

private theorem decoded_roots {V : RawExpr → Prop} (support : Supported rs)
    (h : Decoded V s) : s.flatMapDeep rs = [] := by
  induction h with
  | loop _ _ ih =>
    rw [RawStmt.flatMapDeep_eq, support _ rfl]
    simp only [RawStmt.blocks, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact List.flatMap_eq_nil_iff.mpr ih
  | decl | memory | allocate | assign | require | sign | revert =>
    rw [RawStmt.flatMapDeep_eq, support _ rfl] <;> rfl

variable [FreshNames]

/-- Every statement visited by a decoder-generated statement contributes an empty list of roots. -/
theorem generated_roots (support : Supported rs) (g : DecodeGenerated C R e s) :
    s.flatMapDeep rs = [] := by
  obtain ⟨args, rfl⟩ : ∃ args, e = .call abiDecodeName args := by cases g <;> exact ⟨_, rfl⟩
  obtain ⟨_, _, _, _, _, ⟨_, _, _, rfl⟩ | decoded⟩ := DecodeCodings.generated_named g
  · rw [RawStmt.flatMapDeep_eq, support _ rfl] <;> rfl
  · exact decoded_roots support decoded

omit [FreshNames] in
private theorem nested_nil {f : RawStmt → List RawExpr} {s t : RawStmt}
    (inside : t ∈ s.flatMapDeep fun u => [u])
    (empty : s.flatMapDeep f = []) : t.flatMapDeep f = [] := by
  rw [RawStmt.flatMapDeep_eq] at inside
  simp only [List.singleton_append, List.mem_cons, List.mem_flatMap] at inside
  rcases inside with rfl | ⟨b, hb, u, hu, inside⟩
  · exact empty
  · rw [RawStmt.flatMapDeep_eq] at empty
    have children := (List.append_eq_nil_iff.mp empty).2
    exact nested_nil inside (List.flatMap_eq_nil_iff.mp (List.flatMap_eq_nil_iff.mp children b hb) u hu)
termination_by sizeOf s
decreasing_by exact SurfacePlainRun.sizeOf_blocks hb hu

/-- The augmented and landed values agree at the generated statement and every descendant,
for any scheme. Ordinary expression and loop charges still apply. -/
theorem value_eq (S : ElabScope → Scheme) (support : Supported rs) (g : DecodeGenerated C R e s)
    (inside : t ∈ s.flatMapDeep fun u => [u]) : valueAt rs S (.stmt t) sc = value S (.stmt t) sc := by
  simp only [valueAt, value, Scheme.weight, nested_nil inside (generated_roots support g),
    nested_nil inside (DecoderReservedComparisons.generated_roots g)]

/-- The generated statement does not raise the augmented leading value and strictly drops the
spread. Conversion comparisons include every enum allowed by `Converts C`. -/
theorem components {c d h : ElabScope → String → Nat}
    (support : Supported rs) (paid : 0 < d sc abiDecodeName)
    (names : ∀ f, Converts C f → c sc f ≤ c sc abiDecodeName)
    (keep : ∀ e a, R e a → count (c sc) a ≤ count (c sc) e ∧ wide (d sc) a ≤ wide (d sc) e)
    (g : DecodeGenerated C R e s) :
    let S := fun sc => scheme (c sc) (h sc) .leading
    valueAt rs S (.stmt s) sc ≤ valueAt rs S (.hoist e) sc ∧
      spread d (.stmt s) sc < spread d (.hoist e) sc := by
  dsimp only
  rw [value_eq _ support g (by rw [RawStmt.flatMapDeep_eq]; exact .head _)]
  exact ⟨EntryEnumNames.generated_lead names (fun e a r => (keep e a r).1) g,
    EntryEnumNames.generated_drops paid (fun e a r => (keep e a r).2) g⟩

/-- The generated-statement clause with an earlier rank and arbitrary payment and tail components.
The earlier rank must drop or tie at the guarded generated statement. -/
theorem statement {α : Type} [WellFoundedRelation α]
    {front : Call → ElabScope → α} {payment tail : Call → ElabScope → Nat}
    {c d h : ElabScope → String → Nat}
    {augmented : ElabScope → RawStmt → List RawExpr}
    (support : ∀ sc, Supported (augmented sc))
    (inner : ∀ sc, Undeclared sc abiDecodeName →
      0 < d sc abiDecodeName ∧ ∀ f, Converts C f → c sc f ≤ c sc abiDecodeName)
    (keep : ∀ e a, R e a → ∀ sc, count (c sc) a ≤ count (c sc) e ∧ wide (d sc) a ≤ wide (d sc) e)
    (earlier : ∀ sc e s, Undeclared sc abiDecodeName → DecodeGenerated C R e s →
      Stays front (.stmt s) sc (front (.hoist e) sc)) :
    let A := fun i sc => valueAt (augmented sc) (fun sc => scheme (c sc) (h sc) .leading) i sc
    let p := RankTransfer.fronted front A (spread d) payment tail
    ∀ sc e s, Undeclared sc abiDecodeName → DecodeGenerated C R e s →
      WellFoundedRelation.rel (p (.stmt s) sc) (p (.hoist e) sc) := by
  intro A p sc e s free g
  obtain ⟨paid, names⟩ := inner sc free
  obtain ⟨lead, drop⟩ := components (h := h) (support sc) paid names (fun e a r => keep e a r sc) g
  exact RankTransfer.front_iff.mpr (.inr ⟨earlier sc e s free g,
    RankTransfer.inserted_below (q := tail) _ _ _ _ (.component lead drop)⟩)

/-- info: 'Solidity.ElabKnotLaws.RankClosed.DecoderGeneratedValue.supported_entry' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms supported_entry
/-- info: 'Solidity.ElabKnotLaws.RankClosed.DecoderGeneratedValue.generated_roots' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms generated_roots
/-- info: 'Solidity.ElabKnotLaws.RankClosed.DecoderGeneratedValue.value_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms value_eq
/-- info: 'Solidity.ElabKnotLaws.RankClosed.DecoderGeneratedValue.components' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms components
/-- info: 'Solidity.ElabKnotLaws.RankClosed.DecoderGeneratedValue.statement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms statement

end Solidity.ElabKnotLaws.RankClosed.DecoderGeneratedValue
