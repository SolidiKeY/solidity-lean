import Solidity.Correctness.Elab.KnotStable.RankClosed.EncoderGeneratedLeading
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryEnumNames
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryRawPrelude
import Solidity.Correctness.Elab.KnotStable.RankClosed.NestedBuiltinLift

/-!
# The encoder field at a rank in any transitive well-founded order

`EncoderGeneratedLeading.statements_below` has the statements of an encoder below its call at
`pair (pair d m) q`, where `d` is the leading count. Here the rank `p` is any.

* `Reached`: what runs of the selector, standard and packed routes request, each from any state, for any
  markers, after some run of the preparation or of the argument hoister. The name `f` does not select
  the route, so this can be more than the call's own route requests. `statementsBelow_iff`:
  `EncoderCodings.StatementsBelow` asks a decrease at exactly these.
* `leading_drop`: the leading count drops at each of them, for an undeclared encoder with paid charges
  at a knot whose outputs do not raise the count.
* `Transfer d p`: at the reached statements of one call, a drop of `d` is a drop of `p`.
  `statements_below_of_transfer` has `StatementsBelow` at `p` from it.
* `Transfer.behind`, `Transfer.ahead`: it stays when a component is put after `p`, and when a component
  in `Nat` that does not rise at the reached statements is put before `p`.
* `depth_stays`: `EntryRawPrelude.depth` does not rise there, at charges free on `uint8` and
  `keccak256` that outputs do not raise. `nesting_stays`: so at `nesting`, at every measured knot.
* `encoding_field`: the field `RankCompose.OpenRoutes.encoding` at `p`, from `MemberScoped`,
  `OutputsWithin`, the comparison of the encoder inputs and `Transfer`.
* `ahead_trans`, `repaired_trans`, `ahead_repaired_trans`: the orders of four and five components.

`member`, `out`, `input`, `paid`, the count premise on outputs and `Transfer` stay hypotheses, for
the plan step `et3r-rank-closed-final-coders`. No charge and no final rank is chosen here, the other
fields of `OpenRoutes` are not treated, and `Solidity.Goals.elabKernelTotal` stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EncoderAnyRank
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.HoistConditional ElabAgree.HoistBuiltinDecreases
open HoistBuiltinDecreases.Encodings (EncodeInput isEncoder)
open HoistEncodeConditional (EncodingM)
open DispatchReserve (scheme value roots weight_le)
open EncoderCodings EncodingRoute OutputCodings
open EntryRawPrelude (ahead ahead_iff depth nesting)
open RankPotential.LexLift (lex_trans)

variable {C : Contract} {k : DecodeKnot C} {f : String} {args : List RawExpr} {sc : ElabScope}
  {s : RawStmt} {n : Nat}

/-! ## The statements that a run reaches -/

/-- `s` is requested by the packed plan, run from this state: the requests that `Packed.Below`
bounds. -/
def PlanReaches (k : DecodeKnot C) {β : Type} (x : Packed.Plan C β) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) (s : RawStmt) : Prop :=
  match x with
  | .pure _ => False
  | .effect y next => ∃ v st' memo', y sc st memo = .ok ((v, st'), memo') ∧
      PlanReaches k (next v) sc st' memo' s
  | .stmt t next => s = t ∨ ∃ v st' memo', k (.stmt t) sc st memo = .ok ((v, st'), memo') ∧
      PlanReaches k (next v) sc st' memo' s

theorem packed_below_iff {α : Type} [WellFoundedRelation α] {μ : Call → ElabScope → α} {level : α}
    {β : Type} (x : Packed.Plan C β) (st : ECtx × Nat) (memo : CallMemo) :
    Packed.Below μ level k x sc st memo ↔
      ∀ s, PlanReaches k x sc st memo s → WellFoundedRelation.rel (μ (.stmt s) sc) level := by
  induction x generalizing st memo with
  | pure => exact ⟨fun _ _ h => h.elim, fun _ => trivial⟩
  | effect y next ih =>
    exact ⟨fun B s ⟨v, st', m', run, h⟩ => (ih v st' m').mp (B v st' m' run) s h,
      fun all v st' m' run => (ih v st' m').mpr fun s h => all s ⟨v, st', m', run, h⟩⟩
  | stmt t next ih =>
    refine ⟨fun B s h => ?_, fun all => ⟨all t (.inl rfl), fun v st' m' run =>
      (ih v st' m').mpr fun s h => all s (.inr ⟨v, st', m', run, h⟩)⟩⟩
    rcases h with rfl | ⟨v, st', m', run, h⟩
    · exact B.1
    · exact (ih v st' m').mp (B.2 v st' m' run) s h

/-- What holds at every request of a plan holds at those that a run reaches. -/
theorem PlanReaches.holds {Φ : RawStmt → Prop} {β : Type} {x : Packed.Plan C β} {Q : β → Prop}
    (h : planHolds Φ x Q) {st : ECtx × Nat} {memo : CallMemo}
    (reached : PlanReaches k x sc st memo s) : Φ s := by
  induction x generalizing st memo with
  | pure => exact reached.elim
  | effect y next ih =>
    obtain ⟨v, st', m', run, reached⟩ := reached
    exact ih v (h v ⟨_, _, _, _, _, run⟩) reached
  | stmt t next ih =>
    rcases reached with rfl | ⟨v, st', m', -, reached⟩
    · exact h.1
    · exact ih v (h.2 v) reached

variable [FreshNames]

/-- **The statements that `StatementsBelow` bounds** for `f args` at the knot `k`: those of the standard
encoder after a run of the selector preparation, and those of the standard and of the packed encoder
after a run of the argument hoister. Each encoder runs from any state, and all three count for every
`f`, whichever route production selects. -/
inductive Reached (k : DecodeKnot C) (f : String) (args : List RawExpr) (sc : ElabScope)
    (s : RawStmt) : Prop
  | selector {P sel rest marks st memo site sc' st' memo'}
      (run : ElabAgree.Out sc (selectorPreparation k f args) (P, sel, rest, marks))
      (h : (EncodingM.standard false rest marks (some sel)).reaches (fun s => k (.stmt s))
        sc st memo site s sc' st' memo')
  | standard {v strs marks st memo site sc' st' memo'}
      (run : ElabAgree.Out sc ((callBodyRec C k).hoistArgs (prepared args)) v)
      (h : (EncodingM.standard strs (encodeRestored (encodeInputs args) v.2) marks none).reaches
        (fun s => k (.stmt s)) sc st memo site s sc' st' memo')
  | packed {v strs marks st memo}
      (run : ElabAgree.Out sc ((callBodyRec C k).hoistArgs (prepared args)) v)
      (h : PlanReaches k (Packed.encode C strs (encodeRestored (encodeInputs args) v.2) marks none)
        sc st memo s)

private theorem standard_scope {strs vals marks sel st memo site sc' st' memo'}
    (h : (EncodingM.standard strs vals marks sel : EncodingM C _).reaches (fun s => k (.stmt s))
      sc st memo site s sc' st' memo') : sc' = sc :=
  ((EncoderStatements.standard_covered (V := fun _ => True) strs vals marks sel (fun _ _ => trivial)
    (fun _ _ => trivial) _ sc st memo).1 _ _ _ _ _ h).1

/-- **`StatementsBelow` asks a decrease at exactly the reached statements**, in any order. -/
theorem statementsBelow_iff {α : Type} [WellFoundedRelation α] {μ : Call → ElabScope → α}
    {level : α} : StatementsBelow μ level k f args sc ↔
      ∀ s, Reached k f args sc s → WellFoundedRelation.rel (μ (.stmt s) sc) level := by
  refine ⟨fun B s h => ?_, fun all => ⟨fun P sel rest marks run st memo site s sc' st' memo' h => ?_,
    fun v run strs marks st memo => ⟨fun site s sc' st' memo' h => ?_,
      (packed_below_iff _ st memo).mpr fun s h => all s (.packed run h)⟩⟩⟩
  · cases h with
    | selector run h =>
      have low := B.1 _ _ _ _ run _ _ _ _ _ _ _ h
      rwa [standard_scope h] at low
    | standard run h =>
      have low := (B.2 _ run _ _ _ _).1 _ _ _ _ _ h
      rwa [standard_scope h] at low
    | packed run h => exact (packed_below_iff _ _ _).mp (B.2 _ run _ _ _ _).2 s h
  · cases standard_scope h; exact all s (.selector run h)
  · cases standard_scope h; exact all s (.standard run h)

/-! ## The leading count at a reached statement -/

/-- A reached statement is an encoder's, over expressions that count no more than the arguments. -/
theorem Reached.encoded {u : String → Nat} (hash : u "keccak256" = 0)
    (out : OutputsWithin (fun e a => count u a ≤ count u e) k) (h : Reached k f args sc s) :
    Encoded (count u · ≤ exprPotentials (callWeights u) args) s := by
  have inputs := (counts_le (u := u) (es := args)).mp (Nat.le_refl _)
  cases h with
  | selector run h =>
    have ⟨hs, hr⟩ := preparation_le out hash inputs run
    exact ((EncoderStatements.standard_covered _ _ _ _ hr (fun _ e => by cases e; exact hs)
      _ _ _ _).1 _ _ _ _ _ h).2
  | standard run h =>
    exact ((EncoderStatements.standard_covered _ _ _ _ (restored_le out inputs run) (by simp)
      _ _ _ _).1 _ _ _ _ _ h).2
  | packed run h =>
    exact h.holds (EncoderStatements.packed_covered _ _ _ (restored_le out inputs run))

omit [FreshNames] in
/-- **An encoder's statement costs a leading scheme no more than its expressions**, at any heads: it
makes no call statement, also inside its loops. -/
theorem leading_encoded {u head : ElabScope → String → Nat} (byte : u sc "uint8" = 0)
    {V : RawExpr → Prop} (hV : ∀ e, V e → count (u sc) e ≤ n) (h : Encoded V s) :
    value (fun sc => scheme (u sc) (head sc) .leading) (.stmt s) sc ≤ n := by
  rw [value, show (scheme (u sc) (head sc) .leading).unit = 0 from rfl, Nat.zero_mul, Nat.add_zero]
  induction h with
  | loop h h' ih =>
    have own := (stmtCount_le.mp (encoded_le byte hV (.loop h h'))).1
    exact weight_le.mpr ⟨own, Nat.zero_le _, by simpa only [RawStmt.blocks, List.forall_mem_cons,
      List.not_mem_nil, false_implies, implies_true, and_true] using ih⟩
  | word T x k h =>
    exact weight_le.mpr ⟨(stmtCount_le.mp (encoded_le byte hV (.word T x k h))).1, Nat.zero_le _, nofun⟩
  | memory T x h =>
    exact weight_le.mpr ⟨(stmtCount_le.mp (encoded_le byte hV (.memory T x h))).1, Nat.zero_le _, nofun⟩
  | assign h h' =>
    exact weight_le.mpr ⟨(stmtCount_le.mp (encoded_le byte hV (.assign h h'))).1, Nat.zero_le _, nofun⟩
  | byte n h h' =>
    exact weight_le.mpr ⟨(stmtCount_le.mp (encoded_le byte hV (.byte n h h'))).1, Nat.zero_le _, nofun⟩

variable {u head : ElabScope → String → Nat}

/-- **The leading count drops at every reached statement** of an undeclared encoder: the step inside
`EncoderGeneratedLeading.statements_below`. -/
theorem leading_drop (paid : Paid u) (builtin : sc.funs.all (·.1 != f) = true)
    (selected : isEncoder f = true)
    (out : OutputsWithin (fun e a => count (u sc) a ≤ count (u sc) e) k)
    (h : Reached k f args sc s) :
    value (fun sc => scheme (u sc) (head sc) .leading) (.stmt s) sc <
      value (fun sc => scheme (u sc) (head sc) .leading) (.hoist (.call f args)) sc :=
  have c := paid sc f selected builtin
  c.lt (leading_encoded c.byte (fun _ h => h) (h.encoded c.hash out))

/-! ## The transfer to another rank -/

section Transfer
variable {α β : Type} [WellFoundedRelation α] [WellFoundedRelation β] {p : Call → ElabScope → α}
  {d D : Call → ElabScope → Nat}

/-- **The transfer**: at the statements that the call `f args` reaches, a drop of `d` is one of `p`. -/
def Transfer (k : DecodeKnot C) (d : Call → ElabScope → Nat) (p : Call → ElabScope → α) (f : String)
    (args : List RawExpr) (sc : ElabScope) : Prop :=
  ∀ s, Reached k f args sc s → d (.stmt s) sc < d (.hoist (.call f args)) sc →
    WellFoundedRelation.rel (p (.stmt s) sc) (p (.hoist (.call f args)) sc)

theorem Transfer.self : Transfer k d d f args sc := fun _ _ low => low

/-- It stays when any component is put after the rank. -/
theorem Transfer.behind (h : Transfer k d p f args sc) (q : Call → ElabScope → β) :
    Transfer k d (TailLexLift.pair p q) f args sc :=
  fun s reached low => .left _ _ (h s reached low)

/-- **It stays when a component is put before the rank**, if that component does not rise at the
reached statements. -/
theorem Transfer.ahead (h : Transfer k d p f args sc)
    (stays : ∀ s, Reached k f args sc s → D (.stmt s) sc ≤ D (.hoist (.call f args)) sc) :
    Transfer k d (ahead D p) f args sc :=
  fun s reached low => (ahead_iff (h s reached low)).mpr (stays s reached)

/-- **`StatementsBelow` at any rank** to which the drop of the leading count transfers. -/
theorem statements_below_of_transfer (paid : Paid u) (builtin : sc.funs.all (·.1 != f) = true)
    (selected : isEncoder f = true)
    (out : OutputsWithin (fun e a => count (u sc) a ≤ count (u sc) e) k)
    (transfer : Transfer k (value fun sc => scheme (u sc) (head sc) .leading) p f args sc) :
    StatementsBelow (weightedRank C p) (weightedRank C p (.hoist (.call f args)) sc) k f args sc :=
  statementsBelow_iff.mpr fun s h =>
    lowerV2_stmt (transfer s h (leading_drop paid builtin selected out h))

end Transfer

/-! ## The count of nested slices does not rise -/

/-- **The component `depth` does not rise at a reached statement**, whether `sc` declares `f` or not. -/
theorem depth_stays {d h : ElabScope → String → Nat} (byte : d sc "uint8" = 0)
    (hash : d sc "keccak256" = 0)
    (out : OutputsWithin (fun e a => count (d sc) a ≤ count (d sc) e) k)
    (reached : Reached k f args sc s) :
    depth d h (.stmt s) sc ≤ depth d h (.hoist (.call f args)) sc :=
  Nat.le_trans (leading_encoded byte (fun _ h => h) (reached.encoded hash out)) (Nat.le_add_left _ _)

/-- **At `nesting` it needs no premise**, at every measured knot. -/
theorem nesting_stays {γ : Type} [WellFoundedRelation γ]
    [DecidableRel (WellFoundedRelation.rel (α := γ))] (μ : Call → ElabScope → γ)
    {h : ElabScope → String → Nat} (reached : Reached (knotWith μ C) f args sc s) :
    depth (fun _ => nesting) h (.stmt s) sc ≤
      depth (fun _ => nesting) h (.hoist (.call f args)) sc :=
  depth_stays (by decide) (by decide) (fun e sc' v run => (SliceCodings.outputsWithin_count μ C
    (fun _ => EntryRawPrelude.nesting_routes.2.2.1) e sc' v run).1 sc) reached

/-! ## The field -/

section Field
variable {α : Type} [WellFoundedRelation α] {p : Call → ElabScope → α}
  {R : RawExpr → RawExpr → Prop}

/-- **The field `OpenRoutes.encoding` at a rank in any transitive well-founded order.** -/
theorem encoding_field (trans : Transitive α) (member : ScopedEntryRoute.MemberScoped C R p)
    (out : OutputsWithin R k)
    (input : ∀ sc f args a, sc.funs.all (·.1 != f) = true → isEncoder f = true →
      EncodeInput (.call f args) a →
      WellFoundedRelation.rel (p (.hoist a) sc) (p (.hoist (.call f args)) sc))
    (paid : Paid u) (counts : ∀ sc, OutputsWithin (fun e a => count (u sc) a ≤ count (u sc) e) k)
    (transfer : ∀ sc f args, sc.funs.all (·.1 != f) = true → isEncoder f = true →
      Transfer k (value fun sc => scheme (u sc) (head sc) .leading) p f args sc) :
    ∀ f args sc st memo, sc.funs.all (·.1 != f) = true → isEncoder f = true →
      EncodingEntryBelow (weightedRank C p) (weightedRank C p (.hoist (.call f args)) sc)
        k f args sc st memo :=
  fun f args sc st memo builtin selected =>
    encoding_at_scope trans (member.structural sc) out builtin selected
      (fun a => input sc f args a builtin selected)
      (statements_below_of_transfer paid builtin selected (counts sc)
        (transfer sc f args builtin selected)) st memo

end Field

/-! ## Orders of four and five components -/

omit [FreshNames] in
/-- The order of `ahead D` before a rank of three components, `NestedBuiltinLift.nested_trans`. -/
theorem ahead_trans : Transitive (Nat × ((Nat × Nat) × Nat)) :=
  lex_trans Nat.lt_trans NestedBuiltinLift.nested_trans

omit [FreshNames] in
/-- The order of `EntryEnumNames.repaired`, with a component between the leading count and the payment. -/
theorem repaired_trans : Transitive (((Nat × Nat) × Nat) × Nat) :=
  lex_trans NestedBuiltinLift.nested_trans Nat.lt_trans

omit [FreshNames] in
/-- The order of `ahead D` before the latter. -/
theorem ahead_repaired_trans : Transitive (Nat × (((Nat × Nat) × Nat) × Nat)) :=
  lex_trans Nat.lt_trans repaired_trans

-- `encoding_field` has the type of the field `encoding`, here at both repairs together, which are five
-- components; the other fields come from `routes`. At a measured knot the transfer needs no premise.
example {γ : Type} [WellFoundedRelation γ] [DecidableRel (WellFoundedRelation.rel (α := γ))]
    (μ : Call → ElabScope → γ) {R : RawExpr → RawExpr → Prop} {D q : Call → ElabScope → Nat}
    {B : ElabScope → DispatchReserve.Scheme} {h : ElabScope → String → Nat} :
    let p := ahead (depth (fun _ => nesting) h)
      (EntryEnumNames.repaired (fun sc => scheme (u sc) (head sc) .leading) D B q)
    let k := knotWith μ C
    RankCompose.OpenRoutes C p k → ScopedEntryRoute.MemberScoped C R p → OutputsWithin R k →
    (∀ sc f args a, sc.funs.all (·.1 != f) = true → isEncoder f = true →
      EncodeInput (.call f args) a →
      WellFoundedRelation.rel (p (.hoist a) sc) (p (.hoist (.call f args)) sc)) →
    Paid u → (∀ sc f, Silent f → u sc f = 0) → RankCompose.OpenRoutes C p k :=
  fun routes member out input paid silent =>
    { routes with
      encoding := encoding_field ahead_repaired_trans member out input paid
        (fun sc e sc' v run => (SliceCodings.outputsWithin_count μ C silent e sc' v run).1 sc)
        fun _ _ _ _ _ => (((Transfer.self.behind D).behind (value B)).behind q).ahead fun _ =>
          nesting_stays μ }

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EncoderAnyRank.statementsBelow_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms statementsBelow_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EncoderAnyRank.statements_below_of_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms statements_below_of_transfer
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EncoderAnyRank.Transfer.ahead' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Transfer.ahead
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EncoderAnyRank.nesting_stays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms nesting_stays
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EncoderAnyRank.encoding_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms encoding_field
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EncoderAnyRank.ahead_repaired_trans' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms ahead_repaired_trans

end Solidity.ElabKnotLaws.RankClosed.EncoderAnyRank
