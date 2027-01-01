import Solidity.Correctness.Elab.KnotStable.RankClosed.EarlyGeneratedReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryLastComponent
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryScoped
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryTupleLast
import Solidity.Correctness.Elab.KnotStable.RankClosed.RankInsert

/-!
# Rank transfers for scoped byte prefixes

`prefixWord`, `prefixBytes` and `prefixStep` supply the byte-prefix cases used by
`ScopedEntryRoute.bytesPrefix_below`. The inserted components use `EarlierAt`, the
word's payment uses `WordPayment`, and the generated statements use `GeneratedPayment`.
`generatedPayment_of_scheme` lifts the existing generated-statement cost comparison
to the payment scheme. FinalEntry is responsible for instantiating the common components
and assembling the scoped early bounds.
-/
namespace Solidity.ElabKnotLaws.RankClosed.ScopedBytePrefixTransfer

open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.HoistBuiltinDecreases
open DispatchReserve (Scheme value scheme)
open EntryLastComponent (Shallow closing keeps)
open RankInsert (Low inserted)
open RankPotential (Within)
open StatementLexLift (Stays stays_nat_iff)

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {S : ElabScope → Scheme}
  {δ ε : Type} [WellFoundedRelation δ] [WellFoundedRelation ε]
  {D : Call → ElabScope → δ} {E : Call → ElabScope → ε} {B : Call → ElabScope → Nat}
  {sc : ElabScope} {f w b x : String} {a a' : RawExpr} {n : Nat} {s : RawStmt}

/-- The common rank shape at the three prefix sites. -/
noncomputable abbrev rank (D : Call → ElabScope → δ) (S : ElabScope → Scheme)
    (E : Call → ElabScope → ε) (B : Call → ElabScope → Nat) (C : Contract) :=
  inserted D (value S) E B (closing EntryTupleLast.turn (FreshCallValue.refined C))

/-- The extra leading component stays. The inserted component stays if it
reaches a tie in both preceding components. -/
def EarlierAt (D : Call → ElabScope → δ) (S : ElabScope → Scheme) (E : Call → ElabScope → ε)
    (sc : ElabScope) (child parent : Call) : Prop :=
  Stays D child sc (D parent sc) ∧ (D child sc = D parent sc →
    value S child sc = value S parent sc → Stays E child sc (E parent sc))

/-- Payment at the exact final word conversion, in the scope that takes the builtin route. -/
def WordPayment (B : Call → ElabScope → Nat) : Prop :=
  ∀ (sc : ElabScope) (f : String) (a : RawExpr) (n : Nat) (w : String),
    sc.funs.all (·.1 != f) = true → f.startsWith "#bytesPrefix" = true → n ≤ 32 →
    B (.hoist (.call (tyName .uint (8 * n)) [.name w])) sc ≤ B (.hoist (.call f [a])) sc

/-- Payment for the successful byte capture and each statement emitted by the prefix.
FinalEntry can supply these fields from its scoped generated-statement comparison. -/
structure GeneratedPayment (R : RawExpr → RawExpr → Prop) (B : Call → ElabScope → Nat) : Prop where
  bytes : ∀ (sc : ElabScope) (f : String) (a a' : RawExpr) (x : String),
    sc.funs.all (·.1 != f) = true → f.startsWith "#bytesPrefix" = true →
    R (HoistBytesPrefix.operand a) a' →
    B (.stmt (.declMemory (.named "bytes") x (some a'))) sc ≤ B (.hoist (.call f [a])) sc
  step : ∀ (sc : ElabScope) (f : String) (a : RawExpr) (n : Nat) (w b : String) (s : RawStmt),
    sc.funs.all (·.1 != f) = true → f.startsWith "#bytesPrefix" = true → n ≤ 32 →
    s ∈ HoistBytesPrefix.stmts w b n → B (.stmt s) sc ≤ B (.hoist (.call f [a])) sc

/-- The word payment for a scheme that meets the scoped charges. -/
theorem wordPayment_of_meets {T : ElabScope → Scheme} (meets : ∀ sc, EntryScoped.Meets (T sc) sc) :
    WordPayment (value T) :=
  fun sc _ a _ w free hf hn =>
    EntryScoped.early_le (meets sc) (fun _ => free) (.prefixWord a w hf hn)

/-- The generated payment uses the landed cost comparison at the scope's charges.
Its lift to the scheme uses the absence of dispatch roots in the emitted statements. -/
theorem generatedPayment_of_scheme {u h : ElabScope → String → Nat}
    (word : ∀ sc f n, f.startsWith "#bytesPrefix" = true → n ≤ 32 → u sc (tyName .uint (8 * n)) ≤ u sc f)
    (keep : ∀ sc e a, R e a → SlicePayment.cost (u sc) a ≤ SlicePayment.cost (u sc) e) :
    GeneratedPayment R (value fun sc => scheme (u sc) (h sc) .payment) := by
  have pay {sc f a s} (generated : EarlyGenerated R (.call f [a]) s) :
      value (fun sc => scheme (u sc) (h sc) .payment) (.stmt s) sc ≤
        value (fun sc => scheme (u sc) (h sc) .payment) (.hoist (.call f [a])) sc := by
    have charge : SlicePayment.stmtCost (u sc) s ≤ SlicePayment.cost (u sc) (.call f [a]) :=
      BuiltinLoopPaymentCharges.earlyGenerated_cost (word sc) (keep sc) generated
    simpa only [value, Scheme.weight, EarlyGeneratedReserve.roots_eq generated, LoopCodings.most,
      Nat.max_zero, scheme, Nat.one_mul, SlicePayment.stmtCost] using charge
  exact ⟨fun _ _ _ _ x _ hf out => pay (.prefixBytes x hf out),
    fun _ _ a _ _ _ _ _ hf hn hs => pay (.prefixStep a hf hn hs)⟩

private theorem transfer {child parent : Call} (earlier : EarlierAt D S E sc child parent)
    (leading : value S child sc ≤ value S parent sc) (payment : B child sc ≤ B parent sc)
    (turn : EntryTupleLast.turn child sc = EntryTupleLast.turn parent sc)
    (depth : EntryLastComponent.Le (EntryLastComponent.level child) (EntryLastComponent.level parent))
    (last : FreshCallValue.refined C child sc < FreshCallValue.refined C parent sc) :
    Low (rank D S E B C) child sc parent sc := by
  apply (RankInsert.inserted_of_replaced (q' := closing EntryTupleLast.turn (FreshCallValue.refined C))
    (keeps (.inr turn) depth last)).mpr
  exact ⟨earlier.1, fun front => ⟨stays_nat_iff.mpr leading, fun lead =>
    ⟨earlier.2 front lead, fun _ => stays_nat_iff.mpr payment⟩⟩⟩

private theorem prefix_not_encoder (hf : f.startsWith "#bytesPrefix" = true) :
    EntryLastComponent.encoder f = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  simp only [EntryLastComponent.encoder, encodeBuiltin, Bool.or_eq_true, beq_iff_eq,
    List.contains_iff_mem, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (rw [HoistConditional.prefix_first_ne_export _ _ (by decide) (by decide)] at hf; contradiction)

/-- Transfer the exact final cast at the parent that emitted the word. -/
theorem prefixWord (meets : EntryScoped.Meets (S sc) sc) (pay : WordPayment B)
    (free : sc.funs.all (·.1 != f) = true) (hf : f.startsWith "#bytesPrefix" = true) (hn : n ≤ 32)
    (earlier : EarlierAt D S E sc (.hoist (.call (tyName .uint (8 * n)) [.name w]))
      (.hoist (.call f [a]))) :
    Low (rank D S E B C) (.hoist (.call (tyName .uint (8 * n)) [.name w])) sc (.hoist (.call f [a])) sc := by
  let cast : RawExpr := .call (tyName .uint (8 * n)) [.name w]
  let parent : RawExpr := .call f [a]
  have request : EarlyRequest parent cast := .prefixWord a w hf hn
  have guard : ScopedEntryRoute.Undeclared (fun _ => true) sc parent := fun _ => free
  have depth : EntryLastComponent.Le (EntryLastComponent.depth cast) (EntryLastComponent.depth parent) :=
    EntryLastComponent.member_level (C := C) (.inr request) (by
      intro g args eq
      change RawExpr.call f [a] = .call g args at eq
      cases eq
      exact prefix_not_encoder hf)
  exact transfer earlier (EntryScoped.early_le meets guard request)
    (pay sc f a n w free hf hn) rfl depth ((RefinedPotential.refined_early C).request _ _ _ request)

private theorem generated {s : RawStmt} (meets : EntryScoped.Meets (S sc) sc)
    (count : ∀ e v, R e v → exprPotential (S sc).w v ≤ exprPotential (S sc).w e)
    (shallow : Shallow R) (within : ∀ e v, R e v → Within C e v)
    (site : EarlyGenerated R (.call f [a]) s)
    (earlier : EarlierAt D S E sc (.stmt s) (.hoist (.call f [a])))
    (payment : B (.stmt s) sc ≤ B (.hoist (.call f [a])) sc)
    (turn : EntryTupleLast.turn (.stmt s) sc = EntryTupleLast.turn (.hoist (.call f [a])) sc) :
    Low (rank D S E B C) (.stmt s) sc (.hoist (.call f [a])) sc :=
  transfer earlier (EntryScoped.statement_le meets count (.inr site)) payment turn
    (EntryLastComponent.generated_level shallow (.inr site))
    ((RankPotential.LexLift.early_narrow within (RefinedPotential.refined_early C)).statement _ _ _ site)

/-- Transfer the bytes declaration with the successful output of the unwrapped operand. -/
theorem prefixBytes (meets : EntryScoped.Meets (S sc) sc)
    (count : ∀ e v, R e v → exprPotential (S sc).w v ≤ exprPotential (S sc).w e)
    (shallow : Shallow R) (within : ∀ e v, R e v → Within C e v) (pay : GeneratedPayment R B)
    (free : sc.funs.all (·.1 != f) = true) (hf : f.startsWith "#bytesPrefix" = true)
    (out : R (HoistBytesPrefix.operand a) a')
    (earlier : EarlierAt D S E sc (.stmt (.declMemory (.named "bytes") x (some a'))) (.hoist (.call f [a]))) :
    Low (rank D S E B C) (.stmt (.declMemory (.named "bytes") x (some a'))) sc (.hoist (.call f [a])) sc := by
  refine generated meets count shallow within (.prefixBytes x hf out) earlier (pay.bytes sc f a a' x free hf out) ?_
  simp [EntryTupleLast.turn, EntryTupleLast.deep_flat, RawStmt.blocks, EntryTupleLast.source?]

/-- Transfer the word declaration and every emitted byte step. -/
theorem prefixStep (meets : EntryScoped.Meets (S sc) sc) (pay : GeneratedPayment R B)
    (free : sc.funs.all (·.1 != f) = true) (hf : f.startsWith "#bytesPrefix" = true) (hn : n ≤ 32)
    (hs : s ∈ HoistBytesPrefix.stmts w b n)
    (earlier : EarlierAt D S E sc (.stmt s) (.hoist (.call f [a]))) :
    Low (rank D S E B C) (.stmt s) sc (.hoist (.call f [a])) sc := by
  refine generated (R := fun _ _ => False) meets nofun nofun nofun (.prefixStep a hf hn hs) earlier
    (pay.step sc f a n w b s free hf hn hs) ?_
  simp only [HoistBytesPrefix.stmts, List.mem_cons, List.mem_map] at hs
  rcases hs with rfl | ⟨i, _, rfl⟩
  · simp [EntryTupleLast.turn, EntryTupleLast.deep_flat, RawStmt.blocks, EntryTupleLast.source?]
  · exact EntryTupleLast.prefix_ties

/-- info: 'Solidity.ElabKnotLaws.RankClosed.ScopedBytePrefixTransfer.wordPayment_of_meets' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms wordPayment_of_meets
/-- info: 'Solidity.ElabKnotLaws.RankClosed.ScopedBytePrefixTransfer.generatedPayment_of_scheme' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms generatedPayment_of_scheme
/-- info: 'Solidity.ElabKnotLaws.RankClosed.ScopedBytePrefixTransfer.prefixWord' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms prefixWord
/-- info: 'Solidity.ElabKnotLaws.RankClosed.ScopedBytePrefixTransfer.prefixBytes' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms prefixBytes
/-- info: 'Solidity.ElabKnotLaws.RankClosed.ScopedBytePrefixTransfer.prefixStep' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms prefixStep

end Solidity.ElabKnotLaws.RankClosed.ScopedBytePrefixTransfer
