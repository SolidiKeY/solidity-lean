import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryEncodeDecode
import Solidity.Correctness.Elab.KnotStable.RankClosed.RankInsert

/-!
# Encoder inputs below the opened-slice component

`replacement_stays_iff` separates the operand bounds from the three replacement tolls.
`nesting_input_stays` discharges all of them for the opened-slice count.
`entry_inserted_input` and `entry_added_input` supply the input comparison of
`EncoderAnyRank.encoding_field` at the original encoder call and reader.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EncoderInputTransfer
open Semantics ElabV2 ElabV3
open ElabAgree.HoistBuiltinDecreases.Encodings (EncodeInput isEncoder)
open OutputCodings (callWeights)
open EntryRawPrelude (depth nesting)

variable {sc : ElabScope} {f : String} {args : List RawExpr}

/-- The only additional comparisons for an expression-weight replacement at this parent. -/
structure ReplacementTolls (w : ExprWeights) (f : String) (args : List RawExpr) : Prop where
  number : args ≠ [] → w.atom ≤ w.call f + exprPotentials w args
  signature : ∀ s rest, f = "abi.encodeWithSignature" → args = s :: rest →
    w.binary .shr + max (w.call "keccak256" + exprPotential w s) w.atom ≤
      w.call f + max (exprPotential w s) (exprPotentials w rest)
  functionValue : ∀ g t, f = "abi.encodeCall" → args = [.name g, t] →
    w.binary .sub + (w.binary .mul + (w.binary .div + w.atom)) ≤
      w.call f + max w.atom (exprPotential w t)

private theorem signature_weight (w : ExprWeights) (s : RawExpr) :
    exprPotential w (.binop .shr (.call "keccak256" [s]) (.num 224)) =
      w.binary .shr + max (w.call "keccak256" + exprPotential w s) w.atom := by
  simp only [exprPotential, exprPotentials, Nat.max_zero]

private theorem function_weight (w : ExprWeights) (g : String) :
    exprPotential w (.binop .sub (.name g)
      (.binop .mul (.binop .div (.name g) (.num selShift)) (.num selShift))) =
      w.binary .sub + (w.binary .mul + (w.binary .div + w.atom)) := by
  simp only [exprPotential, Nat.max_self]
  omega

/-- At a selected encoder, these tolls are necessary and sufficient. The ordinary arguments,
markers, tuple members and receiver are bounded by the maximum of the original operands. -/
theorem replacement_stays_iff (w : ExprWeights) (selected : isEncoder f = true) :
    (∀ a, EncodeInput (.call f args) a →
      exprPotential w a ≤ exprPotential w (.call f args)) ↔ ReplacementTolls w f args := by
  constructor
  · intro stays
    constructor
    · intro nonempty
      cases args with
      | nil => exact (nonempty rfl).elim
      | cons a rest => exact stays _ (.number selected a rest 0)
    · rintro s rest rfl rfl
      have low := stays _ (.signature s rest)
      rw [signature_weight] at low
      exact low
    · rintro g t rfl rfl
      have low := stays _ (.functionValue g t)
      rw [function_weight] at low
      simpa only [exprPotential, exprPotentials, Nat.max_zero] using low
  · intro tolls a input
    have marked {g : String} {a : RawExpr} {xs : List RawExpr} (ha : .call g [a] ∈ xs) :
        exprPotential w a ≤ exprPotentials w xs :=
      Nat.le_trans (Nat.le_trans (argument_le w List.mem_cons_self) (Nat.le_add_left _ _))
        (argument_le w ha)
    have tuple {t : RawExpr} {xs : List RawExpr} :
        exprPotentials w xs ≤ exprPotentials w [t, .tuple xs] :=
      Nat.le_trans (Nat.le_add_left _ _)
        (argument_le w (a := .tuple xs) (List.mem_cons_of_mem _ List.mem_cons_self))
    cases input with
    | argument ha => exact Nat.le_trans (argument_le w ha) (Nat.le_add_left _ _)
    | marked ha => exact Nat.le_trans (marked ha) (Nat.le_add_left _ _)
    | member ha => exact Nat.le_trans (Nat.le_trans (argument_le w ha) tuple) (Nat.le_add_left _ _)
    | markedMember ha => exact Nat.le_trans (Nat.le_trans (marked ha) tuple) (Nat.le_add_left _ _)
    | number => exact tolls.number (List.cons_ne_nil _ _)
    | receiver _ m _ _ =>
      exact Nat.le_trans (Nat.le_add_left _ _) <|
        Nat.le_trans (argument_le w (a := .field a m) List.mem_cons_self) (Nat.le_add_left _ _)
    | signature s rest =>
      rw [signature_weight]
      exact tolls.signature s rest rfl rfl
    | functionValue g t =>
      rw [function_weight]
      simpa only [exprPotential, exprPotentials, Nat.max_zero] using
        tolls.functionValue g t rfl rfl

/-- Nonincrease of a front component at the same parent and reader as the encoding field. -/
abbrev FrontStays (D : Call → ElabScope → Nat) : Prop :=
  ∀ sc f args a, sc.funs.all (·.1 != f) = true → isEncoder f = true →
    EncodeInput (.call f args) a → D (.hoist a) sc ≤ D (.hoist (.call f args)) sc

/-- The strict input comparison of the encoding field. -/
abbrev InputBelow {α : Type} [WellFoundedRelation α] (p : Call → ElabScope → α) : Prop :=
  ∀ sc f args a, sc.funs.all (·.1 != f) = true → isEncoder f = true →
    EncodeInput (.call f args) a → RankInsert.Low p (.hoist a) sc (.hoist (.call f args)) sc

/-- For a replacement scheme, the tolls are read at the guarded parent in its original scope. -/
theorem scheme_front_stays_iff (S : ElabScope → DispatchReserve.Scheme) :
    FrontStays (DispatchReserve.value S) ↔
      ∀ sc f args, sc.funs.all (·.1 != f) = true → isEncoder f = true →
        ReplacementTolls (S sc).w f args := by
  constructor
  · intro front sc f args undeclared selected
    exact (replacement_stays_iff (S sc).w selected).mp
      (fun a input => front sc f args a undeclared selected input)
  · intro tolls sc f args a undeclared selected input
    exact (replacement_stays_iff (S sc).w selected).mpr
      (tolls sc f args undeclared selected) a input

/-- On hoists, the head table is unused. At call-only weights the sole potentially positive
replacement toll is the signature's hash call, which the parent charge can pay. -/
theorem depth_stays_of_hash {d h : ElabScope → String → Nat}
    (hash : ∀ sc, d sc "keccak256" ≤ d sc "abi.encodeWithSignature") :
    FrontStays (depth d h) := by
  refine (scheme_front_stays_iff (fun sc => DispatchReserve.scheme (d sc) (h sc) .leading)).mpr ?_
  intro sc f args _ _
  change ReplacementTolls (callWeights (d sc)) f args
  constructor
  · intro _
    exact Nat.zero_le _
  · rintro s rest rfl rfl
    change 0 + max (d sc "keccak256" + exprPotential (callWeights (d sc)) s) 0 ≤
      d sc "abi.encodeWithSignature" +
        max (exprPotential (callWeights (d sc)) s) (exprPotentials (callWeights (d sc)) rest)
    simp only [Nat.zero_add, Nat.max_zero]
    exact Nat.add_le_add (hash sc) (Nat.le_max_left _ _)
  · intro g t _ _
    exact Nat.zero_le _

/-- The landed opened-slice component stays for every encoder input. -/
theorem nesting_input_stays {h : ElabScope → String → Nat} :
    FrontStays (depth (fun _ => nesting) h) :=
  depth_stays_of_hash (fun _ => by decide)

section Transfer
variable {ε β ζ : Type} [WellFoundedRelation ε] [WellFoundedRelation β]
  [WellFoundedRelation ζ] {E : Call → ElabScope → ε} {B : Call → ElabScope → β}
  {q : Call → ElabScope → ζ} {D : Call → ElabScope → Nat}
  {u h : ElabScope → String → Nat}

/-- With a strict leading drop, the front comparison is enough for the inserted rank. -/
theorem inserted_input (paid : EncodingRoute.Paid u) (front : FrontStays D) :
    InputBelow (RankInsert.inserted D (depth u h) E B q) := by
  intro sc f args a undeclared selected input
  have leading : RankInsert.Low (depth u h) (.hoist a) sc (.hoist (.call f args)) sc :=
    EncodingRoute.input_count (paid sc f selected undeclared) input
  exact (RankInsert.inserted_of_first leading).mpr
    (StatementLexLift.stays_nat_iff.mpr (front sc f args a undeclared selected input))

/-- The same comparison transfers when the front is folded into the leading component. -/
theorem added_input (paid : EncodingRoute.Paid u) (front : FrontStays D) :
    InputBelow (RankInsert.added D (depth u h) E B q) := by
  intro sc f args a undeclared selected input
  have leading : depth u h (.hoist a) sc < depth u h (.hoist (.call f args)) sc :=
    EncodingRoute.input_count (paid sc f selected undeclared) input
  refine (RankInsert.added_iff_inserted (front sc f args a undeclared selected input)
    (Nat.le_of_lt leading)).mpr ?_
  exact inserted_input paid front sc f args a undeclared selected input

variable {K : ElabScope → String → Prop} {dHead : ElabScope → String → Nat}

/-- The leading charges of `EntryEncodeDecode.entry_input` with the landed front inserted. -/
theorem entry_inserted_input (names : EntryEncodeDecode.Names K) (counts : EntryEncodeDecode.Counts u) :
    InputBelow (RankInsert.inserted (depth (fun _ => nesting) dHead)
      (depth (EntryEncodeDecode.lead K u) h) E B q) :=
  inserted_input (EntryEncodeDecode.lead_paid names counts) nesting_input_stays

/-- The same input comparison with the landed front added to the leading charges. -/
theorem entry_added_input (names : EntryEncodeDecode.Names K) (counts : EntryEncodeDecode.Counts u) :
    InputBelow (RankInsert.added (depth (fun _ => nesting) dHead)
      (depth (EntryEncodeDecode.lead K u) h) E B q) :=
  added_input (EntryEncodeDecode.lead_paid names counts) nesting_input_stays

end Transfer

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EncoderInputTransfer.replacement_stays_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms replacement_stays_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EncoderInputTransfer.scheme_front_stays_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms scheme_front_stays_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EncoderInputTransfer.depth_stays_of_hash' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms depth_stays_of_hash
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EncoderInputTransfer.nesting_input_stays' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms nesting_input_stays
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EncoderInputTransfer.inserted_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms inserted_input
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EncoderInputTransfer.added_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms added_input
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EncoderInputTransfer.entry_inserted_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entry_inserted_input
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EncoderInputTransfer.entry_added_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entry_added_input
end Solidity.ElabKnotLaws.RankClosed.EncoderInputTransfer
