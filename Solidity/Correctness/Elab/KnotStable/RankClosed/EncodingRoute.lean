import Solidity.Correctness.Elab.KnotStable.RankCompose
import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.Encodings
import Solidity.Correctness.Elab.KnotStable.RankClosed.BuiltinCodings
import Solidity.Correctness.Elab.KnotStable.RankClosed.EncoderCodings
import Solidity.Correctness.Elab.KnotStable.RankClosed.LoopPayment

/-!
# The encoder route of the final rank

`Encodings.encoding_below` takes the inequalities of `EncodeInput` and `EncodeGenerated` in every
scope. A rank led by the pair of a count of codings and `LoopPayment.payment` does not meet those of
`EncodeGenerated` where the scope declares the encoder: the call counts nothing there and an
encoder's loop costs a unit (`declared_conflict`). `OpenRoutes.encoding` asks only for calls whose
name the scope does not declare.

* `encoding_at_scope`: `EncodingEntryBelow` for the seven encoders from inequalities at the call's
  own scope, in any transitive order.
* `input_count`: each of the eight constructors of `EncodeInput` counts less than an encoder call
  that is charged. `Leads.ahead` and `Ahead.pair` carry this to a rank with any later components.
* `encoding_route`: the field `OpenRoutes.encoding` at such a rank. `nested_encoding_route` is the
  instance at `pair (pair c m) q`, where `m` and `q` are any components in `Nat`, such as a loop
  payment and `potential C`.

The charges `u` are any that are `Paid`: those of `codings` (`codings_paid`), and those corrected at
`ecrecover` and `erc7201` (`reserved_paid`). The hypotheses that stay open are

* `structural`, the bounds of `MemberRequest C` and `Generated R` at the parents that are no
  ordinary call: `et3r-rank-closed-builtin-routes`, which uses this route, from
  `et3r-rank-closed-nested-builtin-lift` and the payment steps (`structural_of_bounds`). The full
  `BuiltinBoundsV2` is not asked: it includes the request of `ecrecover`, which rules out the
  uncorrected charges at a pair (`SliceCodings.codings_structural_impossible`);
* `out`, that is `OutputsWithin R k`: `et3r-rank-open-discharge`;
* `keep`, that `R` does not raise the count: a condition on the final `R`, chosen with `out`. For
  `codings` it is `CodingsWithin`, which `outputsWithin_codings` meets at the measured knot;
* `lead`, that the first component is the count: the choice of the final rank.

`premises_consistent` gives, for every contract, a nested rank and an `R` that meet all of these but
`out`, which it does not treat. Its `m` is constant, so it is no candidate for the final rank. The
other fields of `OpenRoutes` are not treated, and `Solidity.Goals.elabKernelTotal` stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EncodingRoute
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.HoistConditional ElabAgree.HoistBuiltinDecreases
open ElabAgree.HoistBuiltinDecreases.Encodings ElabAgree.HoistStructuralDecreases
open RankCompose OutputCodings EncoderCodings

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {α β : Type} [WellFoundedRelation α]
  [WellFoundedRelation β] {p : Call → ElabScope → α} {q : Call → ElabScope → β}
  {u : ElabScope → String → Nat} {sc : ElabScope} {f : String} {args : List RawExpr}

/-! ## The route at one scope -/

/-- The structural bounds at one scope are part of the landed ones. Those also ask for the
request of `ecrecover`, which no encoder reaches while it hoists its inputs. -/
theorem structural_of_bounds (B : BuiltinBoundsV2 (MemberRequest C) (Generated R) p)
    (sc : ElabScope) : StructuralBounds C R p sc :=
  ⟨fun _ _ _ ha => B.request sc _ _ (.operand ha),
    fun f ns args => B.request sc _ _ (.named f ns args),
    fun _ _ _ hs => B.statement sc _ _ hs⟩

section Route
variable [FreshNames] {k : DecodeKnot C}

/-- `inputs_reached` from the inequalities at the scope of the call. -/
theorem inputs_reached_at (trans : Transitive α) (S : StructuralBounds C R p sc)
    (out : OutputsWithin R k) {e : RawExpr}
    (input : ∀ a, EncodeInput e a → WellFoundedRelation.rel (p (.hoist a) sc) (p (.hoist e) sc))
    {γ : Type} {F : DecodeKnot C → ElabM γ}
    (agree : ∀ K, (∀ a, EncodeInput e a →
      Agree sc ((callBodyRec C k).hoist a) ((callBodyRec C K).hoist a)) → Agree sc (F k) (F K))
    (st : ECtx × Nat) (memo : CallMemo) (site : DecodeSite)
    (reached : DecodeReached k F sc st memo site) : LowerV2 C p e sc site.entry site.scope :=
  reached_of_agree (LowerV2 C p e sc) (fun K same => agree K (fun a ha =>
    hoist_agree_closed (Low := fun i => WellFoundedRelation.rel (p i sc) (p (.hoist e) sc))
      { operand := fun e nc low a ha => trans (S.operand e nc a ha) low
        named := fun f ns args low => trans (S.named f ns args) low
        statement := fun e nc low s hs => trans (S.statement e nc s hs) low }
      out (fun _ _ h => same _ _ (lowerV2_hoist h)) (fun _ h => same _ _ (lowerV2_stmt h))
      a (input a ha)) st memo) site reached

/-- **The seven encoders from the inequalities at the call's own scope**, in any transitive
order: those of the structural hoister, those of the inputs, and `StatementsBelow`. -/
theorem encoding_at_scope (trans : Transitive α) (S : StructuralBounds C R p sc)
    (out : OutputsWithin R k) (builtin : sc.funs.all (·.1 != f) = true)
    (selected : isEncoder f = true)
    (input : ∀ a, EncodeInput (.call f args) a →
      WellFoundedRelation.rel (p (.hoist a) sc) (p (.hoist (.call f args)) sc))
    (low : StatementsBelow (ElabV3.weightedRank C p)
      (ElabV3.weightedRank C p (.hoist (.call f args)) sc) k f args sc)
    (st : ECtx × Nat) (memo : CallMemo) :
    EncodingEntryBelow (ElabV3.weightedRank C p)
      (ElabV3.weightedRank C p (.hoist (.call f args)) sc) k f args sc st memo := by
  unfold EncodingEntryBelow
  rw [if_pos builtin]
  split
  · exact ⟨inputs_reached_at trans S out input
        (fun _ same => selectorPreparation_agree f args sc same) st memo,
      fun P sel rest marks s m run => low.1 P sel rest marks ⟨st, memo, s, m, run⟩ s m⟩
  split
  case isFalse h' h => exact absurd selected (by simp_all [isEncoder])
  refine ⟨fun marks s m _ => inputs_reached_at trans S out input
    (fun K same => hoistArgsWith_agree C _ _ sc _ fun x hx => ?_) s m,
    fun marks s m _ P args' s' m' run => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    split
    · cases args with
      | nil => cases ha
      | cons b bs => exact same _ (.number selected b bs 0)
    · exact same _ ((encodeInputs_mem ha).elim .argument fun ⟨_, h⟩ => .marked h)
  · have := low.2 (P, args') ⟨s, m, s', m', run⟩
    split
    · exact (this _ marks s' m').1
    · exact (this _ marks s' m').2

end Route

/-! ## A count in front -/

/-- A smaller count, at the charges `u sc`, is enough in `p`, for expressions and statements. -/
structure Ahead (p : Call → ElabScope → α) (u : ElabScope → String → Nat) : Prop where
  hoist : ∀ sc e a, count (u sc) a < count (u sc) e →
    WellFoundedRelation.rel (p (.hoist a) sc) (p (.hoist e) sc)
  stmt : ∀ sc e s, stmtCount (u sc) s < count (u sc) e →
    WellFoundedRelation.rel (p (.stmt s) sc) (p (.hoist e) sc)

/-- A first component that is the count is in front. -/
theorem _root_.Solidity.ElabKnotLaws.RankClosed.EncoderCodings.Leads.ahead
    {p : Call → ElabScope → Nat × β} (lead : Leads p u) : Ahead p u :=
  ⟨fun _ _ _ h => first_lt (by rwa [lead.hoist, lead.hoist]),
    fun _ _ _ h => first_lt (by rwa [lead.stmt, lead.hoist])⟩

/-- It stays in front of any later component. -/
theorem Ahead.pair (h : Ahead p u) (q : Call → ElabScope → β) :
    Ahead (fun i sc => (p i sc, q i sc)) u :=
  ⟨fun sc e a low => .left _ _ (h.hoist sc e a low),
    fun sc e s low => .left _ _ (h.stmt sc e s low)⟩

/-- **Every input of an encoder counts less than the call**, at each constructor of
`EncodeInput`, where the encoder is charged. -/
theorem input_count {u : String → Nat} (c : Charges u f) {a : RawExpr}
    (h : EncodeInput (.call f args) a) : count u a < count u (.call f args) := by
  have arg {a} (h : a ∈ args) : count u a ≤ exprPotentials (callWeights u) args := argument_le _ h
  have inner {g a} {as : List RawExpr} (h : .call g [a] ∈ as) :
      count u a ≤ exprPotentials (callWeights u) as :=
    Nat.le_trans (Nat.le_trans (argument_le _ List.mem_cons_self) (Nat.le_add_left _ _))
      (argument_le _ h)
  have tuple {t} {as : List RawExpr} (h : args = [t, .tuple as]) :
      exprPotentials (callWeights u) as ≤ exprPotentials (callWeights u) args := by
    subst h
    exact Nat.le_trans (Nat.le_add_left _ _) (argument_le _ (a := .tuple as) (by simp))
  refine c.lt ?_
  cases h with
  | argument h => exact arg h
  | marked h => exact inner h
  | member h => exact Nat.le_trans (argument_le _ h) (tuple rfl)
  | markedMember h => exact Nat.le_trans (inner h) (tuple rfl)
  | number => exact Nat.zero_le _
  | receiver => simpa only [parts] using arg (.head _)
  | signature s rest =>
    have := arg (.head _)
    have hash : count u (.call "keccak256" [s]) = count u s := by
      change u "keccak256" + max (count u s) 0 = _
      simp [c.hash]
    simpa only [parts, hash, Nat.max_zero] using this
  | functionValue g t => simp [parts]

theorem encoder_coder (h : isEncoder f = true) : f ∈ coders := by
  simp only [isEncoder, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;> decide

/-- What the route asks of the charges: an encoder that the scope does not declare is charged, a
cast to `uint8` and `keccak256` are not. -/
def Paid (u : ElabScope → String → Nat) : Prop :=
  ∀ sc f, isEncoder f = true → sc.funs.all (·.1 != f) = true → Charges (u sc) f

/-- The landed charges of `codings` are such charges. -/
theorem codings_paid : Paid codingCost := fun _ _ h => charges_codings (encoder_coder h)

/-- So are those corrected at `ecrecover` and `erc7201`. -/
theorem reserved_paid : Paid fun sc => BuiltinCodings.reserve (codingCost sc) := fun sc f h free =>
  have c := codings_paid sc f h free
  have same : BuiltinCodings.reserve (codingCost sc) f = codingCost sc f := by
    simp only [isEncoder, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;> rfl
  ⟨c.byte, c.hash, Nat.lt_of_lt_of_eq c.call same.symm⟩

section Field
variable [FreshNames] {k : DecodeKnot C}

/-- **The field `OpenRoutes.encoding`**, at any rank that a count is in front of. -/
theorem encoding_route (trans : Transitive α) (ahead : Ahead p u) (paid : Paid u)
    (structural : ∀ sc, StructuralBounds C R p sc) (out : OutputsWithin R k)
    (keep : ∀ e a, R e a → ∀ sc, count (u sc) a ≤ count (u sc) e) :
    ∀ f args sc st memo, sc.funs.all (·.1 != f) = true →
      (f == "abi.encodeWithSelector" || f == "abi.encodeWithSignature" || f == "abi.encodeCall" ||
        f == "abi.encode" || f == "abi.encodePacked" || f == "string.concat" ||
        f == "bytes.concat") = true →
      EncodingEntryBelow (ElabV3.weightedRank C p)
        (ElabV3.weightedRank C p (.hoist (.call f args)) sc) k f args sc st memo :=
  fun f _ sc st memo builtin selected =>
    have c := paid sc f selected builtin
    encoding_at_scope trans (structural sc) out builtin selected
      (fun a h => ahead.hoist sc _ a (input_count c h))
      (statements_drop (fun e _ v run => keep e _ (out e _ v run) sc) c
        fun s h => lowerV2_stmt (ahead.stmt sc _ s h)) st memo

/-- **The field at the nested rank**: the count `c`, then any `m`, then any `q`. -/
theorem nested_encoding_route {c m q : Call → ElabScope → Nat}
    (lead : Leads (CallLexLift.pair c m) u) (paid : Paid u)
    (structural : ∀ sc, StructuralBounds C R (StatementLexLift.pair (CallLexLift.pair c m) q) sc)
    (out : OutputsWithin R k) (keep : ∀ e a, R e a → ∀ sc, count (u sc) a ≤ count (u sc) e) :
    ∀ f args sc st memo, sc.funs.all (·.1 != f) = true →
      (f == "abi.encodeWithSelector" || f == "abi.encodeWithSignature" || f == "abi.encodeCall" ||
        f == "abi.encode" || f == "abi.encodePacked" || f == "string.concat" ||
        f == "bytes.concat") = true →
      EncodingEntryBelow (ElabV3.weightedRank C (StatementLexLift.pair (CallLexLift.pair c m) q))
        (ElabV3.weightedRank C (StatementLexLift.pair (CallLexLift.pair c m) q)
          (.hoist (.call f args)) sc) k f args sc st memo :=
  encoding_route (RankPotential.LexLift.lex_trans RankPotential.LexLift.pair_trans Nat.lt_trans)
    (lead.ahead.pair q) paid structural out keep

-- The conclusion is the field `encoding`, word for word.
example {c m : Call → ElabScope → Nat}
    (routes : OpenRoutes C
      (StatementLexLift.pair (CallLexLift.pair c m) (RankPotential.potential C)) k)
    (lead : Leads (CallLexLift.pair c m) codingCost)
    (structural : ∀ sc, StructuralBounds C CodingsWithin
      (StatementLexLift.pair (CallLexLift.pair c m) (RankPotential.potential C)) sc)
    (out : OutputsWithin CodingsWithin k) :
    OpenRoutes C (StatementLexLift.pair (CallLexLift.pair c m) (RankPotential.potential C)) k :=
  { routes with encoding := nested_encoding_route lead codings_paid structural out fun _ _ => id }

end Field

/-! ## Why the scope matters, and that the premises are consistent -/

/-- **The premise of `encoding_below` on generated statements fails at the nested rank with
`LoopPayment.payment`**, whatever the last component and `R` are: where `abi.encode` is declared,
`abi.encode()` and an empty loop both count zero, and the payment rises from zero to one. -/
theorem declared_conflict {c q : Call → ElabScope → Nat}
    (lead : Leads (CallLexLift.pair c LoopPayment.payment) codingCost) :
    ¬ BuiltinBoundsV2 EncodeInput (EncodeGenerated R)
      (StatementLexLift.pair (CallLexLift.pair c LoopPayment.payment) q) := fun E => by
  let sc : ElabScope := { funs := [("abi.encode", { params := [], body := [] })] }
  have low := E.statement sc (.call "abi.encode" []) (.whileLoop {} (.num 0) [])
    (.intro rfl (.loop (.num 0) nofun))
  have call : c (.hoist (.call "abi.encode" [])) sc = 0 :=
    (lead.hoist (.call "abi.encode" []) sc).trans (by decide)
  have loop : c (.stmt (.whileLoop {} (.num 0) [])) sc = 0 :=
    (lead.stmt (.whileLoop {} (.num 0) []) sc).trans (by decide)
  have paid : LoopPayment.payment (.hoist (.call "abi.encode" [])) sc = 0 ∧
      LoopPayment.payment (.stmt (.whileLoop {} (.num 0) [])) sc = 1 := by decide
  rcases StatementLexLift.rel_iff.mp low with h | ⟨h, _⟩
  · have := CallLexLift.falls_iff.mp h
    simp only [CallLexLift.Falls, call, loop, paid] at this
    omega
  · have := congrArg Prod.snd h
    simp only [paid] at this
    omega

/-- A statement generated at a parent that is no call has no statement call of a bare name, so
`stmtCount` is at most the maximum over its expressions. -/
theorem generated_count {u : String → Nat} {e : RawExpr} {s : RawStmt}
    (noncall : ∀ f args, e ≠ .call f args) (h : Generated R e s) :
    stmtCount u s ≤ LoopCodings.peak (count u) s := by
  have flat {s : RawStmt} (h : statementCallExprs s = s.exprs)
      (nested : ∀ b ∈ s.blocks, ∀ t ∈ b, stmtCount u t ≤ LoopCodings.peak (count u) t) :
      stmtCount u s ≤ LoopCodings.peak (count u) s := by
    have ⟨own, blocks⟩ := LoopCodings.peak_le.mp (Nat.le_refl (LoopCodings.peak (count u) s))
    exact stmtCount_le.mpr ⟨h ▸ own, fun b hb t ht =>
      Nat.le_trans (nested b hb t ht) (LoopCodings.peaks_le.mp (blocks b hb) t ht)⟩
  cases h with
  | array | bytes | hashBytes | recoverBytes | hashWord => exact (noncall _ _ rfl).elim
  | power _ _ body hs | conditional _ body hs =>
    cases body <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    all_goals first | (rcases hs with rfl | rfl) | (cases hs)
    all_goals repeat' first
      | (refine flat rfl ?_)
      | (simp only [RawStmt.blocks, List.forall_mem_cons, List.not_mem_nil, false_implies,
          implies_true, and_true, true_and])
      | (refine And.intro ?_ ?_)
  | _ => exact flat rfl (by
      simp [RawStmt.blocks, flat, statementCallExprs])

/-- **The premises on the rank and on `R` are consistent**, for every contract. -/
theorem premises_consistent (C : Contract) :
    ∃ (u : ElabScope → String → Nat) (c m : Call → ElabScope → Nat) (R : RawExpr → RawExpr → Prop),
      Leads (CallLexLift.pair c m) u ∧ Paid u ∧
      (∀ sc, StructuralBounds C R
        (StatementLexLift.pair (CallLexLift.pair c m) (RankPotential.potential C)) sc) ∧
      ∀ e a, R e a → ∀ sc, count (u sc) a ≤ count (u sc) e := by
  let u (sc : ElabScope) := BuiltinCodings.reserve (codingCost sc)
  let c : Call → ElabScope → Nat := fun i sc => match i with
    | .hoist e => count (u sc) e
    | .stmt s => stmtCount (u sc) s
    | .callRet .. => 0
  let R (e a : RawExpr) := (∀ sc, count (u sc) a ≤ count (u sc) e) ∧ RankPotential.Within C e a
  have B := structural_of_bounds (RankPotential.LexLift.bounds_narrow
    (R' := R) (fun _ _ h => h.2) (RankPotential.potential_bounds C))
  have falls {i j : Call} {sc : ElabScope} (h : c i sc ≤ c j sc)
      (h' : RankPotential.potential C i sc < RankPotential.potential C j sc) :
      WellFoundedRelation.rel
        (StatementLexLift.pair (CallLexLift.pair c fun _ _ => 0) (RankPotential.potential C) i sc)
        (StatementLexLift.pair (CallLexLift.pair c fun _ _ => 0) (RankPotential.potential C)
          j sc) :=
    StatementLexLift.rel_iff.mpr <| (Nat.lt_or_eq_of_le h).elim
      (fun h => .inl (CallLexLift.falls_iff.mpr (.of_drop h)))
      fun h => .inr ⟨by simp only [CallLexLift.pair, h], h'⟩
  have cond (sc : ElabScope) := BuiltinCodings.codings_reserved sc
  exact ⟨u, c, fun _ _ => 0, R, ⟨fun _ _ => rfl, fun _ _ => rfl⟩, reserved_paid, fun sc =>
    { operand := fun e nc a ha => falls
        (BuiltinCodings.member_request (C := C) (cond sc) (.operand ha)) ((B sc).operand e nc a ha)
      named := fun f ns args => falls
        (BuiltinCodings.member_request (C := C) (cond sc) (.named f ns args))
        ((B sc).named f ns args)
      statement := fun e nc s hs => falls
        (Nat.le_trans (generated_count nc hs)
          (BuiltinCodings.generated_value (cond sc) (fun e a h => h.1 sc) hs))
        ((B sc).statement e nc s hs) }, fun _ _ h => h.1⟩

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EncodingRoute.encoding_at_scope' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms encoding_at_scope
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EncodingRoute.input_count' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms input_count
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EncodingRoute.encoding_route' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms encoding_route
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EncodingRoute.nested_encoding_route' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms nested_encoding_route
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EncodingRoute.declared_conflict' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms declared_conflict
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EncodingRoute.premises_consistent' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms premises_consistent

end Solidity.ElabKnotLaws.RankClosed.EncodingRoute
