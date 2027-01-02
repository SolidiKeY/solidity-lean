import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryLastComponent
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryRank
import Solidity.Correctness.Elab.KnotStable.RankClosed.RankInsert

/-!
# Scoped operands of encoder calls

The operand constructor of ScopedRequest uses membership in the call's argument
list at every scope (`request_iff`). The encoder's depth is zero (`depth_reset`).
At `closing p q`, a positive operand depth requires a strict drop of `p`. When
the operand depth is zero, a tie of `p` allows `q` to decide (`closing_iff`).

An undeclared encoder adds a positive leading charge (`undeclared_transfer`).
A declared encoder adds zero to both entry schemes. In that case the operand
must be strictly below the argument-list maximum in one of the schemes, or have
depth zero with a trailing drop (`declared_closing_iff`). The declared singleton
witness ties both schemes and rises in depth.

The transfer applies to any earlier rank at the same reader. FinalEntry chooses
that rank and supplies any remaining comparisons.
-/
namespace Solidity.ElabKnotLaws.RankClosed.ScopedEncoderOperandTransfer
open Semantics ElabV2 ElabV3 ElabAgree
open HoistBuiltinDecreases (operands)
open DispatchReserve (Scheme charge charge_le scheme_call value)
open EntryLastComponent (closing counted depth encoder toll)
open Correctness.Lowering.Total.FunctionTypeParserLaws (startsWith_lit)
open Correctness.Lowering.Total.FunctionTypeRoundTrip (natL bytesL bytesTy?_mk)
open RankInsert (Low)
open ScopedEntryRoute (ScopedRequest)
open StatementLexLift (Stays stays_nat_iff)
open TailLexLift renaming pair → lex

variable {C : Contract} {sc : ElabScope} {f : String} {args : List RawExpr} {a : RawExpr}

/-- At an encoder call, the scoped requests are exactly its direct operands. -/
theorem request_iff (enc : encoder f = true) :
    ScopedRequest C sc (.call f args) a ↔ a ∈ args := by
  constructor
  · intro h
    cases h with
    | operand mem => exact mem
    | ecrecover _ _ => exact ((by decide : encoder "ecrecover" ≠ true) enc).elim
  · exact fun mem => .operand (show a ∈ operands (.call f args) from mem)

private theorem builtin (enc : encoder f = true) : encodeBuiltin f = true := by
  rcases Bool.or_eq_true_iff.mp enc with h | h
  · rw [beq_iff_eq.mp h]; decide
  · exact h

private theorem names (enc : encoder f = true) :
    counted f = false ∧ f ∉ ["abi.decode", abiDecodeName, "#sliceDecode"] ∧
      f ≠ callValueName ∧ RaisedEntry.partners f = [] ∧
      SlicePayment.sliced LoopPayment.hoistWeights.call f = 0 := by
  have table : ∀ g ∈ ["abi.encode", "abi.encodePacked", "string.concat", "bytes.concat",
      "abi.encodeWithSelector", "abi.encodeWithSignature", "abi.encodeCall"],
        (g.data.take 5 = "bytes".data → natL (g.data.drop 5) = none) ∧
        g.data.take 12 ≠ "#bytesPrefix".data ∧
        g ∉ ["abi.decode", abiDecodeName, "#sliceDecode"] ∧ g ≠ callValueName ∧
        RaisedEntry.partners g = [] ∧ SlicePayment.sliced LoopPayment.hoistWeights.call g = 0 := by decide
  obtain ⟨notBytes, notPrefix, other, own, partners, payment⟩ := table f (List.contains_iff_mem.mp (builtin enc))
  have noType : bytesTy? f = none := by
    rw [show bytesTy? f = _ from bytesTy?_mk f.data, bytesL]
    split
    · rw [notBytes ‹_›]
    · rfl
  have noPrefix : f.startsWith "#bytesPrefix" = false :=
    (startsWith_lit f.data "#bytesPrefix").trans (decide_eq_false notPrefix)
  exact ⟨by rw [counted, noType, noPrefix, beq_eq_false_iff_ne.mpr own]; rfl, other, own, partners, payment⟩

/-- The counted branch of toll is unreachable for these spellings. -/
theorem depth_reset (enc : encoder f = true) : depth (.call f args) = (0, 0) := by
  simp only [depth, toll, (names enc).1, enc, Bool.false_eq_true, if_false, if_true]

/-- At the reset, the direct depth comparison holds exactly for an operand of depth zero. -/
theorem depth_le_iff (enc : encoder f = true) :
    EntryLastComponent.Le (depth a) (depth (.call f args)) ↔ depth a = (0, 0) := by
  rw [depth_reset enc]
  obtain ⟨x, y⟩ := depth a
  simp only [EntryLastComponent.Le, Prod.mk.injEq]
  omega

private theorem not_lt_zero (d : Nat × Nat) :
    ¬ WellFoundedRelation.rel d ((0, 0) : Nat × Nat) := by
  intro h
  rcases Prod.lex_def.mp h with h | ⟨_, h⟩
  · exact Nat.not_lt_zero _ h
  · exact Nat.not_lt_zero _ h

private theorem prefix_depth_iff {α : Type} [WellFoundedRelation α] {x y : α} {d : Nat × Nat} :
    WellFoundedRelation.rel (x, d) (y, ((0, 0) : Nat × Nat)) ↔ WellFoundedRelation.rel x y :=
  Prod.lex_def.trans ⟨fun h => h.elim id fun h => (not_lt_zero d h.2).elim, Or.inl⟩

/-- Exact comparison at the operand and its parent, with both ranks read in
the same scope. The trailing component can decide only when the earlier rank
ties and the operand also has zero depth. -/
theorem closing_iff {α : Type} [WellFoundedRelation α] {p : Call → ElabScope → α}
    {q : Call → ElabScope → Nat} (enc : encoder f = true) :
    Low (closing p q) (.hoist a) sc (.hoist (.call f args)) sc ↔
      Low p (.hoist a) sc (.hoist (.call f args)) sc ∨
      p (.hoist a) sc = p (.hoist (.call f args)) sc ∧ depth a = (0, 0) ∧
        q (.hoist a) sc < q (.hoist (.call f args)) sc := by
  refine StatementLexLift.rel_iff.trans ?_
  change
    (WellFoundedRelation.rel (p (.hoist a) sc, depth a)
        (p (.hoist (.call f args)) sc, depth (.call f args)) ∨
      (p (.hoist a) sc, depth a) = (p (.hoist (.call f args)) sc, depth (.call f args)) ∧
        q (.hoist a) sc < q (.hoist (.call f args)) sc) ↔ _
  rw [depth_reset enc, prefix_depth_iff, Prod.mk.injEq, and_assoc]

/-- With a trailing drop already available, the earlier rank must stay at
depth zero and must strictly drop at positive depth. -/
theorem transfer_iff {α : Type} [WellFoundedRelation α] {p : Call → ElabScope → α}
    {q : Call → ElabScope → Nat} (enc : encoder f = true)
    (trailing : q (.hoist a) sc < q (.hoist (.call f args)) sc) :
    Low (closing p q) (.hoist a) sc (.hoist (.call f args)) sc ↔
      if depth a = (0, 0) then Stays p (.hoist a) sc (p (.hoist (.call f args)) sc)
      else Low p (.hoist a) sc (.hoist (.call f args)) sc := by
  rw [closing_iff enc]
  by_cases zero : depth a = (0, 0) <;> simp only [zero, trailing, if_true, if_false, and_true, and_false,
    or_false, Stays]

/-- An operand can only keep or lower the value of a scheme. The operand
case of EntryScoped.member_le needs neither lightness nor a hash guard. -/
theorem scheme_le (S : ElabScope → Scheme) (mem : a ∈ args) :
    value S (.hoist a) sc ≤ value S (.hoist (.call f args)) sc :=
  part_potential_le _ _ _ (BuiltinCodings.operand_part
    (show a ∈ operands (.call f args) from mem))

/-- The exact earlier comparison for a pair of schemes when the parent charges
are zero. Membership ensures neither scheme rises. -/
theorem zero_charge_iff {S T : ElabScope → Scheme} (mem : a ∈ args)
    (first : (S sc).w.call f = 0) (second : (T sc).w.call f = 0) :
    Low (lex (value S) (value T)) (.hoist a) sc (.hoist (.call f args)) sc ↔
      exprPotential (S sc).w a < exprPotentials (S sc).w args ∨
      exprPotential (T sc).w a < exprPotentials (T sc).w args := by
  have low := argument_le (S sc).w mem
  refine StatementLexLift.rel_iff.trans ?_
  change (value S (.hoist a) sc < value S (.hoist (.call f args)) sc ∨
    value S (.hoist a) sc = value S (.hoist (.call f args)) sc ∧
      value T (.hoist a) sc < value T (.hoist (.call f args)) sc) ↔ _
  simp only [value, exprPotential, first, second, Nat.zero_add]
  omega

/-- The landed leading charge pays for every argument of an undeclared encoder,
with no restriction on the operand's depth. -/
theorem undeclared_leading_lt (enc : encoder f = true)
    (free : sc.funs.all (·.1 != f) = true) (mem : a ∈ args) :
    value EntryRank.leading (.hoist a) sc < value EntryRank.leading (.hoist (.call f args)) sc := by
  refine argument_lt (EntryRank.leading sc).w f ?_ mem
  have low := (charge_le (K := RaisedEntry.Raised sc) (r := 1) (DecodeDeclaredSlice.leadV2 sc) f).1
  rw [DecodeDeclaredSlice.leadV2_other (names enc).2.1, LeadingCount.lead_encoder (builtin enc) free] at low
  simpa only [EntryRank.leading, RaisedEntry.entry, scheme_call] using low

/-- An undeclared encoder drops with the depth appended whenever the earlier
rank puts the landed leading scheme first, with any well-founded suffix. -/
theorem undeclared_transfer {α : Type} [WellFoundedRelation α] (p : Call → ElabScope → α)
    (q : Call → ElabScope → Nat) (enc : encoder f = true)
    (free : sc.funs.all (·.1 != f) = true) (mem : a ∈ args) :
    Low (closing (lex (value EntryRank.leading) p) q) (.hoist a) sc (.hoist (.call f args)) sc :=
  (closing_iff enc).mpr (.inl (Prod.lex_def.mpr (.inl (undeclared_leading_lt enc free mem))))

/-- A declared spelling of an encoder has neither of the entry call charges. -/
theorem declared_charges (enc : encoder f = true) (declared : sc.funs.any (·.1 == f) = true) :
    (EntryRank.leading sc).w.call f = 0 ∧ (RaisedEntry.payment sc).w.call f = 0 := by
  obtain ⟨_, other, own, partners, payment⟩ := names enc
  have notRaised : ¬ RaisedEntry.Raised sc f := by
    rintro (eq | ⟨⟨g, hg, free⟩, _, _⟩)
    · exact own eq
    · simp only [partners, List.mem_singleton] at hg
      subst g
      have absent : sc.funs.all (·.1 != f) = false := by simpa using declared
      change sc.funs.all (·.1 != f) = true at free
      exact Bool.noConfusion (absent.symm.trans free)
  simp only [EntryRank.leading, RaisedEntry.payment, RaisedEntry.entry, scheme_call, charge,
    if_neg notRaised, DecodeDeclaredSlice.leadV2_other other, LeadingCount.lead_declared declared,
    payment, and_self]

/-- The exact comparison for declared encoder operands at the entry schemes.
A trailing drop can settle a zero-depth operand; any deeper operand needs strict
slack below the argument-list maximum in one of the two schemes. -/
theorem declared_closing_iff {q : Call → ElabScope → Nat} (enc : encoder f = true)
    (declared : sc.funs.any (·.1 == f) = true) (mem : a ∈ args) :
    Low (closing (lex (value EntryRank.leading) (value RaisedEntry.payment)) q)
      (.hoist a) sc (.hoist (.call f args)) sc ↔
      (exprPotential (EntryRank.leading sc).w a < exprPotentials (EntryRank.leading sc).w args ∨
        exprPotential (RaisedEntry.payment sc).w a < exprPotentials (RaisedEntry.payment sc).w args) ∨
      depth a = (0, 0) ∧ q (.hoist a) sc < q (.hoist (.call f args)) sc := by
  let p := lex (value EntryRank.leading) (value RaisedEntry.payment)
  have charges := declared_charges enc declared
  have cmp := zero_charge_iff (S := EntryRank.leading) (T := RaisedEntry.payment) mem charges.1 charges.2
  have stay : Stays p (.hoist a) sc (p (.hoist (.call f args)) sc) :=
    RankInsert.pair_stays_iff.mpr ⟨stays_nat_iff.mpr (scheme_le EntryRank.leading mem), fun _ =>
      stays_nat_iff.mpr (scheme_le RaisedEntry.payment mem)⟩
  rw [closing_iff enc]
  exact ⟨fun h => h.imp cmp.mp And.right,
    fun h => h.elim (Or.inl ∘ cmp.mpr) fun tail => stay.elim Or.inl fun tie => .inr ⟨tie, tail⟩⟩

private abbrev shortCircuit : RawExpr := .binop .and (.name "p") (.name "q")
private abbrev declaredEncode := LeadingCount.declares "abi.encode"

/-- The unconditional scoped request with a singleton short-circuit argument
rises from (0, 0) to (0, 1) in depth. Neither earlier entry scheme can decide
it, since its argument already attains the maximum in both. -/
theorem declared_singleton_witness (C : Contract) (q : Call → ElabScope → Nat) :
    ScopedRequest C declaredEncode (.call "abi.encode" [shortCircuit]) shortCircuit ∧
      depth shortCircuit = (0, 1) ∧ depth (.call "abi.encode" [shortCircuit]) = (0, 0) ∧
      ¬ Low (closing (lex (value EntryRank.leading) (value RaisedEntry.payment)) q)
        (.hoist shortCircuit) declaredEncode (.hoist (.call "abi.encode" [shortCircuit])) declaredEncode := by
  have mem : shortCircuit ∈ [shortCircuit] := List.mem_singleton_self _
  have positive : depth shortCircuit = (0, 1) := by decide
  refine ⟨(request_iff (by decide)).mpr mem, positive, depth_reset (by decide), ?_⟩
  rw [declared_closing_iff (by decide) (by decide) mem]
  simp only [exprPotentials, Nat.max_zero, Nat.lt_irrefl, or_self, positive,
    Prod.mk.injEq, Nat.one_ne_zero, and_false, false_and, not_false_eq_true]

end Solidity.ElabKnotLaws.RankClosed.ScopedEncoderOperandTransfer
