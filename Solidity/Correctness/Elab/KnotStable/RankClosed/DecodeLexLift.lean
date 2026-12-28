import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.Decode
import Solidity.Correctness.Elab.KnotStable.RankClosed.CallLexLift
import Solidity.Correctness.Elab.KnotStable.RankClosed.EncoderCosts
import Solidity.Correctness.Elab.KnotStable.RankClosed.OutputCodings

/-!
# The `abi.decode` route at a lexicographic pair, where the decoder's name is not declared

`decode_route` asks the inequalities of the decoder in every scope. The landed count `codings`,
which charges nothing for a name that the scope declares as a function, does not meet them as a
first component, whatever the second is (`unguarded_conflict`). `OpenRoutes.decode` speaks only of
scopes where the called name is not declared, and there the guarded ones are enough beside the
structural bounds.

* `DecodeBounds`: those inequalities, for a potential in any well-founded order. The
  unguarded bounds imply them (`DecodeBounds.of_unguarded`).
* `guarded_decode_route`: the field `OpenRoutes.decode` from them, for an arbitrary knot whose
  outputs lie in `R`, given a transitive order and the structural bounds, which are still asked in
  every scope.
* `pair_decode_bounds`: they hold at `pair d q` under `DecodeFalls`, which asks nothing of `q` at
  the generated statements. `pair_decode_bounds_iff` is what `DecodeBounds` says at the pair.
* `count_request`, `shadowed_drops`, `count_statement`: a `d` that is a nesting count of calls on
  expressions meets the parts of `DecodeFalls` on `d` where its charges meet `DecodeCharges`; the
  part on statements is proved from the hypothesis `values`, which is sufficient, not necessary. The landed `codings` has such charges
  (`codings_charges`).
* `pair_decode_route`: the field at the pair, from the hypotheses that its docstring lists.

`DecodeGenerated` admits more statements than one run emits, so these bounds suffice for the
route and are not shown to be necessary for it.

**Two corrections.** With `codings` itself as `d` on expressions, no `q` meets the structural
bounds that the route also needs: `ecrecover` requests an `abi.encode` (`codings_conflict`). It is
necessary to charge `ecrecover` at least as much as `abi.encode` (`recover_needed`). So the route is
stated for any charges with `DecodeCharges`, which say nothing about `ecrecover`.
`premises_consistent` gives charges and a pair that meet all premises on the potential together,
at a `d` that is zero on statements.

The hypothesis `values` can fail if `d` counts the initializer of a declaration: the decoder of an
enum `E` writes `E x = E(w);`, and an enum may have a charged name. Where `#abiDecode` is not
declared and `E` is not `bytes` or `string`, `values` then forces the charge of `E` to be zero
in that scope (`enum_uncharged`). So `values` is false for the contract with one enum, named
`abi.encode`, if such a scope charges that name (`enum_conflict`). This is about `values`, not about
the strict drop of `d`: that can still hold if `#abiDecode` is charged more than `E`.
`pair_decode_route_of_falls` asks instead that at each statement of `DecodeGenerated` `d` drops, or
`d` does not rise and `q` drops.

A scope that declares `#abiDecode` but not `abi.decode` still owes the request of `abi.decode`, and
no statement: the internal call is there a call of the declared function, which is another route.

**Everything at a pair is conditional on `d` and `q`.** No final potential is chosen, the
dedicated slice shapes and the encoders are not treated, and nothing here proves
`Solidity.Goals.elabKernelTotal`.
-/
namespace Solidity.ElabKnotLaws.RankClosed.DecodeLexLift
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.HoistConditional ElabAgree.HoistBuiltinDecreases
open ElabAgree.HoistBuiltinDecreases.Decode RankCompose CallLexLift OutputCodings
open Correctness.Lowering.Total

/-- `sc` declares no function of the name `f`: the guard of `OpenRoutes.decode`. -/
abbrev Undeclared (sc : ElabScope) (f : String) : Prop := sc.funs.all (·.1 != f) = true

variable {C : Contract} {R : RawExpr → RawExpr → Prop}

/-! ## The guarded inequalities, in any order -/

section Order
variable {α : Type} [WellFoundedRelation α] {p : Call → ElabScope → α} [FreshNames]

/-- **The inequalities of the decoder**, each asked only where the name of the call on its
larger side is not declared. Where only `#abiDecode` is declared, `request` is still asked and
`statement` is not. -/
structure DecodeBounds (C : Contract) (R : RawExpr → RawExpr → Prop)
    (p : Call → ElabScope → α) : Prop where
  request : ∀ sc e a, Undeclared sc "abi.decode" → DecodeRequest C e a →
    WellFoundedRelation.rel (p (.hoist a) sc) (p (.hoist e) sc)
  statement : ∀ sc e s, Undeclared sc abiDecodeName → DecodeGenerated C R e s →
    WellFoundedRelation.rel (p (.stmt s) sc) (p (.hoist e) sc)

/-- The landed bounds, asked in every scope, imply the guarded ones. -/
theorem DecodeBounds.of_unguarded
    (D : BuiltinBoundsV2 (DecodeRequest C) (DecodeGenerated C R) p) : DecodeBounds C R p :=
  ⟨fun sc e a _ => D.request sc e a, fun sc e s _ => D.statement sc e s⟩

/-- **The decode route from the guarded inequalities `D`**, in the form of `OpenRoutes.decode`, for
an arbitrary knot with outputs in `R`. The structural bounds `B` are asked in every scope, and the
order is transitive. The proof is that of `decode_below`, with the guard at each use. -/
theorem guarded_decode_route (trans : Transitive α)
    (B : BuiltinBoundsV2 (MemberRequest C) (Generated R) p) (D : DecodeBounds C R p)
    {k : DecodeKnot C} (out : OutputsWithin R k) :
    ∀ f args sc st memo, sc.funs.all (·.1 != f) = true →
      (f == "abi.decode" || f == abiDecodeName) = true →
      ∀ site, DecodeReached k (fun K => hoistDecode C K f args) sc st memo site →
        LowerV2 C p (.call f args) sc site.entry site.scope := by
  intro f args sc st memo free decoder
  refine reached_of_agree (LowerV2 C p (.call f args) sc) fun K same => ?_
  suffices Agree sc (hoistDecode C k f args) (hoistDecode C K f args) from this st memo
  simp only [Bool.or_eq_true, beq_iff_eq] at decoder
  rcases decoder with rfl | rfl
  · by_cases shape : ∃ b T, args = [b, T]
    · obtain ⟨b, T, rfl⟩ := shape
      exact abiDecodeWith_public_agree C _ _ _ _ _ _ _ _ sc b T fun single =>
        hoist_agreeV2 trans B out (D.request _ _ _ free (.internal b T single)) same
    · exact abiDecodeWith_refusal_agree C _ _ _ _ _ _ _ _ sc _ _
        (fun _ b T h => shape ⟨b, T, h⟩) fun h => (h rfl).elim
  · by_cases shape : ∃ b T i n, args = [b, T, .num i, .num n]
    · obtain ⟨b, T, i, n, rfl⟩ := shape
      have stmt {s} (h : DecodeGenerated C R (.call abiDecodeName [b, T, .num i, .num n]) s) :
          Agree sc (k (.stmt s)) (K (.stmt s)) :=
        same _ _ (lowerV2_stmt (D.statement _ _ _ free h))
      refine abiDecodeWith_agree C _ _ _ _ _ _ _ _ sc _ b T i n ?_ ?_ ?_ ?_
      · exact fun _ _ => hoist_agreeV2 trans B out
          (B.request _ _ _ (.operand (List.mem_cons_self ..))) same
      · exact fun _ ordinary P b' run => memBytes_agree b' fun x =>
          stmt (.copy _ _ _ x ordinary (out _ _ _ run))
      · exact fun _ d ss src other hs => elabStmtsPWith_agree C _ _ sc ss fun s h =>
          stmt (.block (.of_source src) other hs h)
      · rintro _ ty d rfl dyn src
        exact decodeBytes_agree ty d _ n fun o L x j s h =>
          stmt (.bytes o L x j (.of_source src) dyn h)
    · exact abiDecodeWith_refusal_agree C _ _ _ _ _ _ _ _ sc _ _
        (fun h => absurd h (by decide)) fun _ b T i n h => shape ⟨b, T, i, n, h⟩

end Order

/-! ## At a lexicographic pair -/

variable {d q : Call → ElabScope → Nat} [FreshNames]

/-- **The conditions on the two components.** From `abi.decode` to its internal call `d` does
not rise, and one of the two drops. From the internal call to a generated statement `d` drops,
and `q` is free. -/
structure DecodeFalls (C : Contract) (R : RawExpr → RawExpr → Prop)
    (d q : Call → ElabScope → Nat) : Prop where
  noRise : ∀ sc e a, Undeclared sc "abi.decode" → DecodeRequest C e a →
    d (.hoist a) sc ≤ d (.hoist e) sc
  drop : ∀ sc e a, Undeclared sc "abi.decode" → DecodeRequest C e a →
    q (.hoist a) sc < q (.hoist e) sc ∨ d (.hoist a) sc < d (.hoist e) sc
  statement : ∀ sc e s, Undeclared sc abiDecodeName → DecodeGenerated C R e s →
    d (.stmt s) sc < d (.hoist e) sc

/-- **The guarded inequalities at the pair.** -/
theorem pair_decode_bounds (h : DecodeFalls C R d q) : DecodeBounds C R (CallLexLift.pair d q) where
  request sc e a free r := falls_iff.mpr <| (h.drop sc e a free r).elim
    (fun low => .inr ⟨h.noRise sc e a free r, low⟩) .inl
  statement sc e s free g := falls_iff.mpr (.of_drop (h.statement sc e s free g))

/-- What the guarded inequalities say at the pair: an equivalence with `DecodeBounds`, which ranges
over all of `DecodeGenerated`, not with the route. -/
theorem pair_decode_bounds_iff : DecodeBounds C R (CallLexLift.pair d q) ↔
    (∀ sc e a, Undeclared sc "abi.decode" → DecodeRequest C e a →
      Falls d q sc (d (.hoist e) sc) (q (.hoist e) sc) (.hoist a)) ∧
    ∀ sc e s, Undeclared sc abiDecodeName → DecodeGenerated C R e s →
      Falls d q sc (d (.hoist e) sc) (q (.hoist e) sc) (.stmt s) :=
  ⟨fun D => ⟨fun sc e a free r => falls_iff.mp (D.request sc e a free r),
      fun sc e s free g => falls_iff.mp (D.statement sc e s free g)⟩,
    fun h => ⟨fun sc e a free r => falls_iff.mpr (h.1 sc e a free r),
      fun sc e s free g => falls_iff.mpr (h.2 sc e s free g)⟩⟩

/-! ## A nesting count of calls as the first component -/

/-- **What is assumed of the charges `u sc` of the decoders**; sufficient here, not shown to be
necessary. Where `abi.decode` is not declared it is
charged at least what `#abiDecode` is, and more if `#abiDecode` is declared. Where `#abiDecode`
is not declared it is charged. -/
structure DecodeCharges (u : ElabScope → String → Nat) : Prop where
  noRise : ∀ sc, Undeclared sc "abi.decode" → u sc abiDecodeName ≤ u sc "abi.decode"
  shadowed : ∀ sc, Undeclared sc "abi.decode" → ¬ Undeclared sc abiDecodeName →
    u sc abiDecodeName < u sc "abi.decode"
  charged : ∀ sc, Undeclared sc abiDecodeName → 0 < u sc abiDecodeName

omit [FreshNames] in
/-- The landed charges of `codings` are such charges. -/
theorem codings_charges : DecodeCharges codingCost := by
  have cost (sc : ElabScope) : ∀ f, f = "abi.decode" ∨ f = abiDecodeName →
      codingCost sc f = if Undeclared sc f then 1 else 0 := by
    rintro f (rfl | rfl) <;>
      simp only [codingCost, Undeclared, show coders.contains "abi.decode" = true from rfl,
        show coders.contains abiDecodeName = true from rfl, Bool.true_and,
        show ("abi.decode" == "#sliceDecode") = false from rfl,
        show (abiDecodeName == "#sliceDecode") = false from rfl, Bool.false_or]
  constructor <;> intro sc <;> rw [cost sc abiDecodeName (.inr rfl)] <;>
    try rw [cost sc "abi.decode" (.inl rfl)]
  · intro free; rw [if_pos free]; split <;> decide
  · intro free shadow; rw [if_pos free, if_neg shadow]; decide
  · intro free; rw [if_pos free]; decide

variable {u : ElabScope → String → Nat}

omit [FreshNames] in
/-- The count of a call: its charge and the largest count of its arguments. -/
theorem count_call (v : String → Nat) (f : String) (args : List RawExpr) :
    count v (.call f args) = v f + exprPotentials (callWeights v) args := by
  simp only [count, exprPotential]; rfl

omit [FreshNames] in
/-- The two numbers that the internal call adds count nothing. -/
theorem internal_args (v : String → Nat) (b T : RawExpr) (i n : Nat) :
    exprPotentials (callWeights v) [b, T, .num i, .num n] =
      exprPotentials (callWeights v) [b, T] := by
  simp only [exprPotentials, exprPotential, show (callWeights v).atom = 0 from rfl]; omega

omit [FreshNames] in
/-- **The count does not rise from `abi.decode` to its internal call.** -/
theorem count_request (c : DecodeCharges u) {sc : ElabScope} {e a : RawExpr}
    (free : Undeclared sc "abi.decode") : DecodeRequest C e a → count (u sc) a ≤ count (u sc) e
  | .internal b T _ => by
    rw [count_call, count_call, internal_args]
    exact Nat.add_le_add_right (c.noRise sc free) _

omit [FreshNames] in
/-- **Where only `#abiDecode` is declared, the count drops there**, so nothing is asked of `q`. -/
theorem shadowed_drops (c : DecodeCharges u) {sc : ElabScope} {e a : RawExpr}
    (free : Undeclared sc "abi.decode") (shadow : ¬ Undeclared sc abiDecodeName) :
    DecodeRequest C e a → count (u sc) a < count (u sc) e
  | .internal b T _ => by
    rw [count_call, count_call, internal_args]
    exact Nat.add_lt_add_right (c.shadowed sc free shadow) _

/-- **The named hypothesis on the generated statements**: the value `d (.stmt s) sc` of each is at
most the largest count of the call's arguments. How a statement is valued is left to `d`. Where
`d` counts the initializer of a declaration, it forces an enum of `C` other than `bytes` and
`string` to be uncharged in every scope that does not declare `#abiDecode` (`enum_uncharged`).
Together with a charge on `#abiDecode` (`DecodeCharges.charged`) it is sufficient for the strict
drop; it is not necessary. -/
def ValuesWithin (C : Contract) (R : RawExpr → RawExpr → Prop) (u : ElabScope → String → Nat)
    (d : Call → ElabScope → Nat) : Prop :=
  ∀ sc args s, Undeclared sc abiDecodeName → DecodeGenerated C R (.call abiDecodeName args) s →
    d (.stmt s) sc ≤ exprPotentials (callWeights (u sc)) args

/-- **So each generated statement is strictly below the count of the internal call.** -/
theorem count_statement (c : DecodeCharges u) (values : ValuesWithin C R u d) {sc : ElabScope}
    {e : RawExpr} {s : RawStmt} (free : Undeclared sc abiDecodeName)
    (g : DecodeGenerated C R e s) : d (.stmt s) sc < count (u sc) e := by
  obtain ⟨args, rfl⟩ : ∃ args, e = .call abiDecodeName args := by cases g <;> exact ⟨_, rfl⟩
  have := values sc args s free g
  have := c.charged sc free
  rw [count_call]; omega

/-- **The conditions at a count**: `q` must drop only where both names are undeclared. -/
theorem count_falls (c : DecodeCharges u) (hoist : ∀ sc e, d (.hoist e) sc = count (u sc) e)
    (values : ValuesWithin C R u d)
    (drop : ∀ sc e a, Undeclared sc "abi.decode" → Undeclared sc abiDecodeName →
      DecodeRequest C e a → q (.hoist a) sc < q (.hoist e) sc) : DecodeFalls C R d q where
  noRise sc e a free r := by rw [hoist, hoist]; exact count_request c free r
  drop sc e a free r := by
    by_cases shadow : Undeclared sc abiDecodeName
    · exact .inl (drop sc e a free shadow r)
    · rw [hoist, hoist]; exact .inr (shadowed_drops c free shadow r)
  statement sc e s free g := by rw [hoist]; exact count_statement c values free g

/-- **`OpenRoutes.decode` at the pair**, for an arbitrary knot. Here `d` is on expressions a
nesting count with charges `u` (`hoist`) that meet `DecodeCharges` (`charges`). Those of `codings`
do (`codings_charges`), but with them `bounds` is false (`codings_conflict`): `u` must charge
`ecrecover` at least what it charges `abi.encode` (`recover_needed`). One `R` serves
`bounds`, `out` and `values`. The hypotheses, and the plan step that is to supply each:

* `hoist`: the choice of `d` in `et3r-rank-potential-bounds-rest`;
* `charges`: `codings_charges` for `codingCost`. `DecodeCharges` reads the charges of the two
  decoders only, so `et3r-rank-closed-builtin-codings` may correct those of other names;
* `bounds`, the structural bounds at the pair: `et3r-rank-closed-builtin-codings` for `d`, and
  `et3r-rank-closed-lex-lift` for the pair;
* `out`, the outputs of the knot: landed at the measured knot by
  `et3r-rank-closed-output-codings`, as `outputs_count_zero` for charges that are zero on `Silent`
  calls (`outputsWithin_codings_weight` treats `codingCost` only, beside `Within C`). If `q` is the
  landed weight, `R` must also give `Within C` (`outputsWithin_knotWith`).
  `et3r-rank-closed-builtin-routes` applies it at the final `R`;
* `values`, the value of the decoder's blocks: assigned to `et3r-rank-closed-slice-decode-costs`,
  and not proved. Where it fails (`enum_conflict`), see `pair_decode_route_of_falls`;
* `drop`, the drop of `q` from `abi.decode` to the internal call:
  `et3r-rank-closed-slice-decode-costs`, for the landed weight (`SliceDecodeCosts.decode_internal`).

`et3r-rank-closed-builtin-routes` is to discharge them together at the final potential. This is one
field of one premise of `Solidity.Goals.elabKernelTotal`, and does not prove it. -/
theorem pair_decode_route (charges : DecodeCharges u)
    (hoist : ∀ sc e, d (.hoist e) sc = count (u sc) e)
    (bounds : BuiltinBoundsV2 (MemberRequest C) (Generated R) (CallLexLift.pair d q))
    {k : DecodeKnot C} (out : OutputsWithin R k) (values : ValuesWithin C R u d)
    (drop : ∀ sc e a, Undeclared sc "abi.decode" → Undeclared sc abiDecodeName →
      DecodeRequest C e a → q (.hoist a) sc < q (.hoist e) sc) :
    ∀ f args sc st memo, sc.funs.all (·.1 != f) = true →
      (f == "abi.decode" || f == abiDecodeName) = true →
      ∀ site, DecodeReached k (fun K => hoistDecode C K f args) sc st memo site →
        LowerV2 C (CallLexLift.pair d q) (.call f args) sc site.entry site.scope :=
  guarded_decode_route pair_transitive bounds
    (pair_decode_bounds (count_falls charges hoist values drop)) out

/-- **The same route where a generated statement only falls in the pair**: `d` drops, or `d` does
not rise and `q` drops. This replaces `values`, which implies it with `charges` and `hoist`
(`count_statement`). It is asked of every statement in `DecodeGenerated`, which admits more
statements than one run emits. -/
theorem pair_decode_route_of_falls (charges : DecodeCharges u)
    (hoist : ∀ sc e, d (.hoist e) sc = count (u sc) e)
    (bounds : BuiltinBoundsV2 (MemberRequest C) (Generated R) (CallLexLift.pair d q))
    {k : DecodeKnot C} (out : OutputsWithin R k)
    (statement : ∀ sc e s, Undeclared sc abiDecodeName → DecodeGenerated C R e s →
      Falls d q sc (d (.hoist e) sc) (q (.hoist e) sc) (.stmt s))
    (drop : ∀ sc e a, Undeclared sc "abi.decode" → Undeclared sc abiDecodeName →
      DecodeRequest C e a → q (.hoist a) sc < q (.hoist e) sc) :
    ∀ f args sc st memo, sc.funs.all (·.1 != f) = true →
      (f == "abi.decode" || f == abiDecodeName) = true →
      ∀ site, DecodeReached k (fun K => hoistDecode C K f args) sc st memo site →
        LowerV2 C (CallLexLift.pair d q) (.call f args) sc site.entry site.scope := by
  refine guarded_decode_route pair_transitive bounds
    (pair_decode_bounds_iff.mpr ⟨fun sc e a free r => ?_, statement⟩) out
  by_cases shadow : Undeclared sc abiDecodeName
  · exact .inr ⟨by rw [hoist, hoist]; exact count_request charges free r, drop sc e a free shadow r⟩
  · exact .of_drop (by rw [hoist, hoist]; exact shadowed_drops charges free shadow r)

-- The conclusion is the field `decode`, word for word.
example {k : DecodeKnot C} (routes : OpenRoutes C (CallLexLift.pair d q) k)
    (charges : DecodeCharges u)
    (hoist : ∀ sc e, d (.hoist e) sc = count (u sc) e)
    (bounds : BuiltinBoundsV2 (MemberRequest C) (Generated R) (CallLexLift.pair d q))
    (out : OutputsWithin R k) (values : ValuesWithin C R u d)
    (drop : ∀ sc e a, Undeclared sc "abi.decode" → Undeclared sc abiDecodeName →
      DecodeRequest C e a → q (.hoist a) sc < q (.hoist e) sc) :
    OpenRoutes C (CallLexLift.pair d q) k :=
  { routes with decode := pair_decode_route charges hoist bounds out values drop }

/-! ## Where the premises fail, and that they are consistent -/

omit [FreshNames] in
/-- **The structural bounds need `ecrecover` charged at least what `abi.encode` is**, in every scope
and for every `q`: the request of `ecrecover()` is `abi.encode()`. The two may be equal. -/
theorem recover_needed {G : RawExpr → RawStmt → Prop}
    (hoist : ∀ sc e, d (.hoist e) sc = count (u sc) e)
    (bounds : BuiltinBoundsV2 (MemberRequest C) G (CallLexLift.pair d q)) (sc : ElabScope) :
    u sc "abi.encode" ≤ u sc "ecrecover" := by
  have low := falls_iff.mp (bounds.request sc _ _ (.ecrecover []))
  simp only [Falls, hoist, count_call, exprPotentials] at low
  omega

omit [FreshNames] in
/-- **So no pair with `codings` as first component on expressions meets the structural bounds**,
whatever `q`, the generated statements and the values of statements are. -/
theorem codings_conflict {G : RawExpr → RawStmt → Prop}
    (hoist : ∀ sc e, d (.hoist e) sc = codings sc e) :
    ¬ BuiltinBoundsV2 (MemberRequest C) G (CallLexLift.pair d q) := fun bounds =>
  absurd (recover_needed (u := codingCost) hoist bounds { funs := [] }) (by decide)

omit [FreshNames] in
/-- **Nor does `codings` meet the unguarded bounds of the decoder**: where only `abi.decode` is
declared, `abi.decode(0, 0)` counts zero and its internal call one. -/
theorem unguarded_conflict {G : RawExpr → RawStmt → Prop}
    (hoist : ∀ sc e, d (.hoist e) sc = codings sc e) :
    ¬ BuiltinBoundsV2 (DecodeRequest C) G (CallLexLift.pair d q) := fun D => by
  have low := falls_iff.mp (D.request
    { funs := [("abi.decode", { params := [], body := [] })] } _ _
    (.internal (.num 0) (.num 0) rfl))
  simp only [Falls, hoist, codings, count_call, internal_args] at low
  revert low
  simp [codingCost, coders, abiDecodeName, exprPotentials, exprPotential, callWeights]

/-- **`values` forces the charge of an enum `E` of `C` to be zero**, in a scope that does not declare
`#abiDecode`, if `d` counts the initializers of declarations: the decoder declares `E x = E(w);`.
`bytes` and `string` are excluded (`word`): they have their own block. -/
theorem enum_uncharged {sc : ElabScope} {E : String} {ms : List Name}
    (values : ValuesWithin C R u d)
    (init : ∀ T x e, count (u sc) e ≤ d (.stmt (.decl T x (some e))) sc)
    (enum : lookupBy E C.enums = some ms) (word : dynBytesTy E = false)
    (free : Undeclared sc abiDecodeName) : u sc E = 0 := by
  have fresh : AbiDecodeFresh sc "se" (toString (Var.fresh "se" 0)) :=
    ⟨_, ⟨([], 0), {}, _, _, rfl⟩, rfl⟩
  obtain ⟨reads, v, read⟩ : ∃ reads v, abiDecodeAt "uint8" ("b" : ByteSrc)
      (toString (Var.fresh "se" 0)) (.num (32 * 0)) = some (reads, v) := by
    have narrow : narrowTy? "uint8" = some (.uint, 8) := by
      unfold narrowTy?
      rw [show "uint8".startsWith "uint" = true from
          (FunctionTypeParserLaws.Str.startsWith_mk "uint8".data "uint".data).trans rfl,
        show "uint8".drop 4 = ⟨['8']⟩ from FunctionTypeParserLaws.Str.drop_mk "uint8".data 4]
      simp only [if_true, FunctionTypeRoundTrip.toNat?_mk]
      rfl
    simp [abiDecodeAt, narrow]
  have low := values sc [.name "b", .name E, .num 0, .num 1] _ free
    (.block (.memory "b" fun _ _ _ h => nomatch h) (fun ty h => by cases h; exact word)
      (.enum E _ _ ms reads v rfl enum read fresh fresh)
      (List.mem_append_right _ (.tail _ (.head _))))
  have := Nat.le_trans (init _ _ _) low
  rw [count_call, internal_args] at this
  simp only [exprPotentials, exprPotential, show (callWeights (u sc)).atom = 0 from rfl] at this
  omega

/-- **So `values` fails at such a `d` for a contract with one enum, named `abi.encode`**, if some
scope charges that name and does not declare `#abiDecode`. -/
theorem enum_conflict {sc : ElabScope} (charged : 0 < u sc "abi.encode")
    (init : ∀ T x e, count (u sc) e ≤ d (.stmt (.decl T x (some e))) sc)
    (free : Undeclared sc abiDecodeName) :
    ¬ ValuesWithin { vars := [], enums := [("abi.encode", [])] } R u d := fun values =>
  absurd (enum_uncharged (E := "abi.encode") (ms := []) values init rfl rfl free)
    (Nat.ne_of_gt charged)

/-- **The premises on the potential are consistent**, for every contract and every `R`: at
`codingCost` with `ecrecover` charged, zero on every other call, and the expression height as `q`.
It pays for no statement's own requests, so it is no candidate for the final potential. -/
theorem premises_consistent (C : Contract) (R : RawExpr → RawExpr → Prop) :
    ∃ (u : ElabScope → String → Nat) (d q : Call → ElabScope → Nat), DecodeCharges u ∧
      (∀ sc e, d (.hoist e) sc = count (u sc) e) ∧
      BuiltinBoundsV2 (MemberRequest C) (Generated R) (CallLexLift.pair d q) ∧ ValuesWithin C R u d ∧
      ∀ sc e a, Undeclared sc "abi.decode" → Undeclared sc abiDecodeName →
        DecodeRequest C e a → q (.hoist a) sc < q (.hoist e) sc := by
  let u (sc : ElabScope) (f : String) := if f = "ecrecover" then 1 else codingCost sc f
  let d : Call → ElabScope → Nat := fun | .hoist e, sc => count (u sc) e | _, _ => 0
  have ⟨B, D⟩ := height_bounds C R
  refine ⟨u, d, fun | .hoist e, _ => ElabCallHeight.height e | _, _ => 0,
    ⟨codings_charges.noRise, codings_charges.shadowed, codings_charges.charged⟩, fun _ _ => rfl,
    ⟨fun sc e a h => falls_iff.mpr (.inr ⟨?_, B.request sc e a h⟩),
      fun sc e s h => falls_iff.mpr (.inr ⟨Nat.zero_le _, B.statement sc e s h⟩)⟩,
    fun _ _ _ _ _ => Nat.zero_le _, fun sc e a _ _ h => D.request sc e a h⟩
  change count (u sc) a ≤ count (u sc) e
  cases h with
  | operand h =>
    cases e with
    | call f args => exact Nat.le_trans (argument_le _ h) (Nat.le_add_left ..)
    | _ => simp only [operands, List.mem_cons, List.not_mem_nil, or_false] at h <;>
        simp only [count, exprPotential] at * <;> grind
  | ecrecover args =>
    rw [count_call, count_call]
    refine Nat.add_le_add_right (?_ : codingCost sc "abi.encode" ≤ 1) _
    unfold codingCost; split <;> decide
  | named f ns args =>
    have := named_selection_potential (callWeights (u sc)) ((C.structFields f).map (·.1)) ns args
    rw [show (callWeights (u sc)).atom = 0 from rfl, Nat.zero_max] at this
    simp only [namedCall, count, exprPotential, show (callWeights (u sc)).named = 0 from rfl]
    omega

/-- info: 'Solidity.ElabKnotLaws.RankClosed.DecodeLexLift.guarded_decode_route' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms guarded_decode_route

/-- info: 'Solidity.ElabKnotLaws.RankClosed.DecodeLexLift.pair_decode_route' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pair_decode_route

end Solidity.ElabKnotLaws.RankClosed.DecodeLexLift
