import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.Slices
import Solidity.Correctness.Elab.KnotStable.RankClosed.CallCodings
import Solidity.Correctness.Elab.KnotStable.RankClosed.Dispatch
import Solidity.Correctness.Elab.KnotStable.RankClosed.LexLift

/-!
# The hoist entry route, with built-in requests asked only at undeclared names

`RankOpen.bounds` and `RankOpen.early` are `BuiltinBoundsV2`, whose inequalities range over every
scope: also one that declares `ecrecover` or `erc7201`, where production dispatches the call as an
ordinary one and makes no such request. **The gap is real**: `bounds_fail` and `early_fail` refute
the two fields, and `rankOpen_fails` the whole of `RankOpen`, at every pair whose first component
counts the calls of undeclared encoders (`CallCodings.coding`).

* `ScopedBounds Q G p`: the inequalities of `BuiltinBoundsV2` for relations that read the scope, for
  a potential in any well-founded type. Its two instances are `MemberScoped` and `EarlyScoped`.
  Operands, named constructions, and the generated statements other than those of the hashes and the
  byte prefixes are asked in every scope. The encoding `ecrecover` requests, the statements of the
  four hashes, and, beside the operand, all that `erc7201` and `#bytesPrefix<n>` request or generate
  are asked where the scope does not declare the called name. The landed bounds imply both
  (`MemberScoped.of_bounds`, `EarlyScoped.of_bounds`).
* `hash_below`, `early_below`, `genericCall_of_routes`, `callEntry_of_routes`, `hoistEntryBelow`: the
  entry route of `HoistBuiltinDecreases` and `RankCompose` from the scoped bounds, in any transitive
  order. `OpenRoutes` is unchanged. No case needed one of these built-in inequalities at a
  declared name.
* `sliceEntry_below`: the slice and byte-index entries, whose structural premise is `MemberScoped`.
  Their own requests stay unscoped, since production selects them before it reads the scope.
* `ScopedOpen`, `stable_of_outsideAgree`, `elabKernelTotal_of_outsideAgree`: the two theorems of
  `Dispatch` with `ScopedOpen` in place of `RankOpen`, which implies it (`ScopedOpen.of_open`).

No leading count or payment is chosen, and **every hypothesis of the last theorem is open here**, so
nothing here proves `Solidity.Goals.elabKernelTotal`. The plan steps that are to discharge them:

* `ScopedOpen.bounds`, `ScopedOpen.early`: `et3r-rank-closed-leading-count` and the payment steps
  supply the parts;
* `ScopedOpen.outputs`: `OutputsPayment.outputsWithin_kept` has it at the measured knot of every rank,
  for the relation `Kept C`; `et3r-rank-open-discharge` is to use it or a relation of its own;
* `ScopedOpen.routes`, `ScopedOpen.stmt`: the steps `RankCompose` names for these fields of
  `RankOpen`. For `routes.slices`, `et3r-rank-closed-builtin-routes` uses `sliceEntry_below` and
  owes its premise on `SliceRequest` and `SliceGenerated`;
* `et3r-rank-open-discharge` composes the parts to `ScopedOpen`;
* `outside`: `RankClosed.outsideAgree` has it at `RankPotential.potential` only, and only for fresh
  names that never spell `#callValue`; `declared`: `DeclaredCallValue.declaredCallValue` at that
  potential only; `record` and `call`: no step yet, as `RankCompose` says.
-/
namespace Solidity.ElabKnotLaws.RankClosed.ScopedEntryRoute
open Semantics ElabV2 ElabAgree ElabAgree.HoistConditional ElabAgree.HoistBuiltinDecreases
open RankCompose

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {sc : ElabScope}

/-! ## The gap -/

section Gap
open CallLexLift (pair)
open CallCodings (count coding)
open LoopCodings (calls callsList)
variable {q : Call → ElabScope → Nat} {P : ElabScope → String → Bool}

/-- **`RankOpen.bounds` fails** at a pair whose first component counts the calls `P` selects, if some
scope leaves `ecrecover` free and counts `abi.encode`: `ecrecover()` is not above `abi.encode()`. -/
theorem bounds_fail {G : RawExpr → RawStmt → Prop} (free : P sc "ecrecover" = false)
    (counted : P sc "abi.encode" = true) :
    ¬BuiltinBoundsV2 (MemberRequest C) G (pair (count P) q) := fun B => by
  have := (RankPotential.LexLift.noRise_of_pair B).request sc _ _ (.ecrecover [])
  simp [count, calls, callsList, free, counted] at this

/-- **`RankOpen.early` fails** likewise at `erc7201(0)`, whose masking expression calls
`abi.encode`. -/
theorem early_fail {G : RawExpr → RawStmt → Prop} (free : P sc "erc7201" = false)
    (counted : P sc "abi.encode" = true) :
    ¬BuiltinBoundsV2 EarlyRequest G (pair (count P) q) := fun B => by
  have := (RankPotential.LexLift.noRise_of_pair B).request sc _ _ (.erc7201 (.num 0))
  simp only [count, calls, callsList, erc7201Synth, free, counted, if_true, Bool.false_eq_true,
    if_false] at this
  omega

/-- A scope that declares the function `f` alone. -/
private abbrev declares (f : String) : ElabScope := { funs := [(f, { params := [], body := [] })] }

/-- So no `RankOpen` has the count of the undeclared encoders in front, whatever the contract, the
output relation and the second component. -/
theorem rankOpen_fails [FreshNames] : ¬RankOpen C R (pair (count coding) q) := fun o =>
  bounds_fail (sc := declares "ecrecover") (by decide) (by decide) o.bounds

/-- The field `early` alone fails there too. -/
theorem coding_early_fails {G : RawExpr → RawStmt → Prop} :
    ¬BuiltinBoundsV2 EarlyRequest G (pair (count coding) q) :=
  early_fail (sc := declares "erc7201") (by decide) (by decide)

end Gap

/-! ## The scoped bounds -/

variable {α : Type} [WellFoundedRelation α] {p : Call → ElabScope → α}

/-- The strict decreases owed to the requests `Q` and the statements `G`, which may read the scope. -/
structure ScopedBounds (Q : ElabScope → RawExpr → RawExpr → Prop)
    (G : ElabScope → RawExpr → RawStmt → Prop) (p : Call → ElabScope → α) : Prop where
  request : ∀ sc e a, Q sc e a → WellFoundedRelation.rel (p (.hoist a) sc) (p (.hoist e) sc)
  statement : ∀ sc e s, G sc e s → WellFoundedRelation.rel (p (.stmt s) sc) (p (.hoist e) sc)

/-- If `e` calls a name that `builtin` selects, `sc` declares no function of that name. -/
def Undeclared (builtin : String → Bool) (sc : ElabScope) : RawExpr → Prop
  | .call f _ => builtin f = true → sc.funs.all (·.1 != f) = true
  | _ => True

theorem undeclared_of_noncall {builtin : String → Bool} {e : RawExpr}
    (h : ∀ f args, e ≠ .call f args) : Undeclared builtin sc e := by
  cases e <;> first | exact (h _ _ rfl).elim | exact True.intro

/-- `MemberRequest`, with the encoding of `ecrecover` only where the scope does not declare it. -/
inductive ScopedRequest (C : Contract) (sc : ElabScope) : RawExpr → RawExpr → Prop
  | operand {e a : RawExpr} (h : a ∈ operands e) : ScopedRequest C sc e a
  | named (f : String) (ns : List String) (args : List RawExpr) :
      ScopedRequest C sc (.named f ns args) (namedCall C f ns args)
  | ecrecover (args : List RawExpr) (h : sc.funs.all (·.1 != "ecrecover") = true) :
      ScopedRequest C sc (.call "ecrecover" args) (.call "abi.encode" args)

/-- `Generated`, with the statements of a hash only where the scope does not declare it. -/
def ScopedGenerated (R : RawExpr → RawExpr → Prop) (sc : ElabScope) (e : RawExpr) (s : RawStmt) :
    Prop := Undeclared isHashName sc e ∧ Generated R e s

/-- **The scoped form of `RankOpen.bounds`.** -/
abbrev MemberScoped (C : Contract) (R : RawExpr → RawExpr → Prop) (p : Call → ElabScope → α) :
    Prop := ScopedBounds (ScopedRequest C) (ScopedGenerated R) p

/-- **The scoped form of `RankOpen.early`**: both relations only where the scope does not declare
the called name. -/
abbrev EarlyScoped (R : RawExpr → RawExpr → Prop) (p : Call → ElabScope → α) : Prop :=
  ScopedBounds (fun sc e a => Undeclared (fun _ => true) sc e ∧ EarlyRequest e a)
    (fun sc e s => Undeclared (fun _ => true) sc e ∧ EarlyGenerated R e s) p

/-- **The landed structural bounds imply the scoped ones.** -/
theorem MemberScoped.of_bounds (B : BuiltinBoundsV2 (MemberRequest C) (Generated R) p) :
    MemberScoped C R p where
  request sc e a
    | .operand h => B.request sc e a (.operand h)
    | .named f ns args => B.request sc _ _ (.named f ns args)
    | .ecrecover args _ => B.request sc _ _ (.ecrecover args)
  statement sc e s h := B.statement sc e s h.2

/-- **The landed early bounds imply the scoped ones.** -/
theorem EarlyScoped.of_bounds (E : BuiltinBoundsV2 EarlyRequest (EarlyGenerated R) p) :
    EarlyScoped R p :=
  ⟨fun sc e a h => E.request sc e a h.2, fun sc e s h => E.statement sc e s h.2⟩

/-- The structural traversal asks for nothing at a declared name. -/
theorem MemberScoped.structural (B : MemberScoped C R p) (sc : ElabScope) :
    HoistStructuralDecreases.StructuralBounds C R p sc where
  operand e _ a h := B.request sc e a (.operand h)
  named f ns args := B.request sc _ _ (.named f ns args)
  statement e nc s h := B.statement sc e s ⟨undeclared_of_noncall nc, h⟩

/-! ## The routes of an entry -/

variable [FreshNames]

/-- `hoist_reachedV2` from the scoped bounds. -/
theorem hoist_reached (trans : Transitive α) (B : MemberScoped C R p) {k : DecodeKnot C}
    (out : OutputsWithin R k) {e a : RawExpr}
    (low : WellFoundedRelation.rel (p (.hoist a) sc) (p (.hoist e) sc))
    (st : ECtx × Nat) (memo : CallMemo) (site : DecodeSite)
    (reached : DecodeReached k (fun K => (callBodyRec C K).hoist a) sc st memo site) :
    LowerV2 C p e sc site.entry site.scope :=
  have S := B.structural sc
  reached_of_agree (LowerV2 C p e sc) (fun _ same =>
    hoist_agree_closed (Low := fun i => WellFoundedRelation.rel (p i sc) (p (.hoist e) sc))
      { operand := fun _ nc low _ h => trans (S.operand _ nc _ h) low
        named := fun f ns args low => trans (S.named f ns args) low
        statement := fun _ nc low _ h => trans (S.statement _ nc _ h) low }
      out (fun _ _ h => same _ _ (lowerV2_hoist h)) (fun _ h => same _ _ (lowerV2_stmt h))
      a low st memo) site reached

/-- `hash_belowV2` from the scoped bounds, where dispatch selects a hash. -/
theorem hash_below (trans : Transitive α) (B : MemberScoped C R p) {k : DecodeKnot C}
    (out : OutputsWithin R k) (kind : HashKind) (args : List RawExpr) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) (builtin : sc.funs.all (·.1 != kind.toStr) = true) :
    HashEntryBelow (ElabV3.weightedRank C p)
      (ElabV3.weightedRank C p (.hoist (.call kind.toStr args)) sc) k kind args sc st memo := by
  have generated {s} (h : Generated R (.call kind.toStr args) s) :
      LowerV2 C p (.call kind.toStr args) sc (.stmt s) sc :=
    lowerV2_stmt (B.statement _ _ _ ⟨fun _ => builtin, h⟩)
  unfold HashEntryBelow
  split
  · subst kind
    rintro a b c d rfl
    refine ⟨lowerV2_hoist (B.request _ _ _ (.ecrecover _ builtin)), fun v st' m' run _ => ?_,
      fun _ _ _ _ _ _ _ _ => generated (.hashWord .ecrecover _ _ _ _ _)⟩
    refine generated (.recoverBytes _ (out _ sc v ⟨st, memo, st', m', ?_⟩))
    rw [structural_entry]; exact run
  · rintro a rfl
    exact ⟨fun site h => hoist_reached trans B out
        (B.request _ _ _ (.operand (by simp [operands]))) st memo site h,
      fun v st' m' run _ => generated (.hashBytes kind _ (out a sc v ⟨st, memo, st', m', run⟩)),
      fun _ _ _ _ _ _ _ _ => generated (.hashWord kind _ _ _ _ _)⟩

/-- `bytesPrefix_below` from the scoped bounds. -/
theorem bytesPrefix_below (trans : Transitive α) (B : MemberScoped C R p) (E : EarlyScoped R p)
    {k : DecodeKnot C} (out : OutputsWithin R k) (f : String)
    (hf : f.startsWith "#bytesPrefix" = true) (args : List RawExpr) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) (builtin : sc.funs.all (·.1 != f) = true) :
    BytesPrefixBelow (ElabV3.weightedRank C p)
      (ElabV3.weightedRank C p (.hoist (.call f args)) sc) k f args sc st memo := by
  have width {n a} (acc : HoistBytesPrefix.Accepted C f args st.1 n a) :
      n ≤ 32 ∧ args = [a] := by
    have := acc.2.1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨this.2, acc.2.2.1⟩
  have operand (a : RawExpr) : WellFoundedRelation.rel
      (p (.hoist (HoistBytesPrefix.operand a)) sc) (p (.hoist (.call f [a])) sc) := by
    have arg := B.request sc (.call f [a]) a (.operand (by simp [operands]))
    unfold HoistBytesPrefix.operand
    split
    · exact trans (B.request _ _ _ (.operand (by simp [operands]))) arg
    · exact arg
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n a acc site h
    obtain ⟨-, rfl⟩ := width acc
    exact hoist_reached trans B out (operand a) st memo site h
  · intro n a acc v st' m' run _ _
    obtain ⟨-, rfl⟩ := width acc
    exact lowerV2_stmt (E.statement _ _ _
      ⟨fun _ => builtin, .prefixBytes _ hf (out _ sc v ⟨st, memo, st', m', run⟩)⟩)
  · intro n a acc _ _ _ _ _ _ _ _ _
    obtain ⟨hn, rfl⟩ := width acc
    exact stmtsBelow_of_forall _ (fun s hs =>
      E.statement sc (.call f [a]) s ⟨fun _ => builtin, .prefixStep a hf hn hs⟩) _ _
  · intro n a acc _ _ _ _ _ _ _ _ _ _ _ _ _
    obtain ⟨hn, rfl⟩ := width acc
    exact lowerV2_hoist (E.request _ _ _ ⟨fun _ => builtin, .prefixWord a _ hf hn⟩)

/-- `HoistBuiltinDecreases.early_below` from the scoped bounds. -/
theorem early_below (trans : Transitive α) (B : MemberScoped C R p) (E : EarlyScoped R p)
    {k : DecodeKnot C} (out : OutputsWithin R k) (f : String) (args : List RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (builtin : sc.funs.all (·.1 != f) = true)
    (selected : (f.startsWith "#bytesPrefix" || f == "erc7201") = true) :
    EarlyBuiltinBelow (ElabV3.weightedRank C p)
      (ElabV3.weightedRank C p (.hoist (.call f args)) sc) k f args sc st memo := by
  unfold EarlyBuiltinBelow
  rw [builtin, Bool.true_and, Bool.true_and]
  cases pre : f.startsWith "#bytesPrefix" with
  | true => rw [if_pos rfl]; exact bytesPrefix_below trans B E out f pre args sc st memo builtin
  | false =>
    rw [pre, Bool.false_or] at selected
    rw [if_neg Bool.false_ne_true, if_pos selected]
    have name : f = "erc7201" := beq_iff_eq.mp selected
    intro a h _ site reached
    subst h name
    exact hoist_reached trans B out
      (E.request sc (.call "erc7201" [a]) _ ⟨fun _ => builtin, .erc7201 a⟩) st memo site reached

/-- `RankCompose.genericCall_of_routes` from the scoped bounds. -/
theorem genericCall_of_routes (trans : Transitive α) (B : MemberScoped C R p)
    (E : EarlyScoped R p) {k : DecodeKnot C} (out : OutputsWithin R k) (routes : OpenRoutes C p k)
    (f : String) (args : List RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (generic : Conversion.dedicated f args = false)
    (literal : (RawExpr.call f args).bytesLit? = none) :
    GenericCallBelow (ElabV3.weightedRank C p)
      (ElabV3.weightedRank C p (.hoist (.call f args)) sc) k f args sc st memo := by
  have tail := routes.tail f args sc st memo generic literal
  unfold GenericCallBelow
  refine iteInduction (motive := id) (fun builtin => ?_) fun shadowed =>
    tail (by rw [Bool.eq_false_iff.mpr shadowed, Bool.false_and])
  have low := early_below trans B E out f args sc st memo builtin
  have rest : (f.startsWith "#bytesPrefix" || f == "erc7201") = false →
      Conversion.earlierBuiltin f = (isHashName f || f == "abi.encodeWithSelector" ||
        f == "abi.encodeWithSignature" || f == "abi.encodeCall" || f == "abi.encode" ||
        f == "abi.encodePacked" || f == "string.concat" || f == "bytes.concat" ||
        f == "abi.decode" || f == abiDecodeName) := fun h => by
    unfold Conversion.earlierBuiltin; rw [h, Bool.false_or]
  -- Lean would otherwise evaluate `startsWith` while checking the branches.
  generalize (f.startsWith "#bytesPrefix" || f == "erc7201") = early at low rest ⊢
  cases early with
  | true => exact low rfl
  | false =>
  replace rest := rest rfl
  rw [if_neg Bool.false_ne_true]
  cases named : HashKind.ofName? f with
  | some kind =>
    have name : f = kind.toStr := by
      unfold HashKind.ofName? at named
      split at named <;> cases named <;> rfl
    subst name
    exact hash_below trans B out kind args sc st memo builtin
  | none =>
    refine iteInduction (motive := id) (routes.encoding f args sc st memo builtin) fun encoder =>
      iteInduction (motive := id) (routes.decode f args sc st memo builtin) fun decoder => tail ?_
    simp only [Bool.not_eq_true, Bool.or_eq_false_iff] at encoder decoder
    simp only [rest, isHashName, named, Option.isSome_none, encoder,
      decoder, Bool.or_false, Bool.and_false]

/-- **`RankCompose.callEntry_of_routes` from the scoped bounds.** Arrays and byte literals are
selected before the scope is read, so their statements are bounded in every scope. -/
theorem callEntry_of_routes (trans : Transitive α) (B : MemberScoped C R p)
    (E : EarlyScoped R p) {k : DecodeKnot C} (out : OutputsWithin R k) (routes : OpenRoutes C p k)
    (f : String) (args : List RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    CallEntryBelow (ElabV3.weightedRank C p)
      (ElabV3.weightedRank C p (.hoist (.call f args)) sc) k f args sc st memo := by
  unfold CallEntryBelow
  by_cases array : f = "#array"
  · subst f; rw [if_pos rfl]
    exact fun _ _ _ _ _ h => lowerV2_stmt (B.statement _ _ _
      ⟨fun hash => absurd hash (by decide),
        .array (hoistArrayStmtReached_mem C k sc _ _ _ _ _ _ h)⟩)
  rw [if_neg array]
  by_cases slice : Conversion.dedicated f args = true
  · rw [if_pos slice]; exact routes.slices f args sc st memo array slice
  rw [if_neg slice]
  cases literal : (RawExpr.call f args).bytesLit? with
  | some bs =>
    have name : f = bytesLitName := by
      have := bytesLit_shape _ _ literal
      injection this
    exact fun _ _ _ h => lowerV2_stmt (B.statement _ _ _
      ⟨fun hash => absurd (name ▸ hash) (by decide),
        .bytes literal (hoistArrayStmtReached_mem C k sc _ _ _ _ _ _ h)⟩)
  | none =>
    exact genericCall_of_routes trans B E out routes f args sc st memo
      (Bool.eq_false_iff.mpr slice) literal

/-- **`RankCompose.hoistEntryBelow` from the scoped bounds**: every expression, reader, state and
memo, for every knot whose hoisted values `R` admits. -/
theorem hoistEntryBelow (trans : Transitive α) (B : MemberScoped C R p) (E : EarlyScoped R p)
    {k : DecodeKnot C} (out : OutputsWithin R k) (routes : OpenRoutes C p k) (e : RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    HoistEntryBelow (ElabV3.weightedRank C p)
      (ElabV3.weightedRank C p (.hoist e) sc) k e sc st memo := by
  by_cases called : ∃ f args, e = .call f args
  · obtain ⟨f, args, rfl⟩ := called
    exact callEntry_of_routes trans B E out routes f args sc st memo
  · exact HoistStructuralDecreases.hoistEntryBelow_structural (B.structural sc)
      trans out e (fun f args h => called ⟨f, args, h⟩) st memo

/-- **`HoistBuiltinDecreases.sliceEntry_below` with the scoped structural premise.** It uses that
premise at operands and in the structural traversal only. -/
theorem sliceEntry_below (trans : Transitive α) (B : MemberScoped C R p)
    (E : BuiltinBoundsV2 (SliceRequest R) (SliceGenerated R) p) {k : DecodeKnot C}
    (out : OutputsWithin R k) (f : String) (args : List RawExpr) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) (selected : f ≠ "#array")
    (dedicated : Conversion.dedicated f args = true) :
    SliceEntryBelow (ElabV3.weightedRank C p)
      (ElabV3.weightedRank C p (.hoist (.call f args)) sc) k f args sc st memo := by
  have operand {f args a} (h : a ∈ args) :
      WellFoundedRelation.rel (p (.hoist a) sc) (p (.hoist (.call f args)) sc) :=
    B.request _ _ _ (.operand h)
  have open_ {f view rest} (hf : opensView f = true) : SlicePreludeBelow (ElabV3.weightedRank C p)
      (ElabV3.weightedRank C p (.hoist (.call f (view :: rest))) sc) k view sc st memo :=
    fun _ _ _ run s _ _ h =>
      have ⟨_, ho⟩ := open_shape view _ _ _ _ _ _ run
      lowerV2_stmt (E.statement _ _ _ (.prelude rest hf ho (decodeStmt_mem h)))
  have resume {e view} {next : SliceView → RawExpr}
      (h : ∀ {t v pre}, inlineSliceOpen t view = .ok (v, pre) → SliceRequest R e (next v)) :
      SliceResumeBelow (ElabV3.weightedRank C p) (ElabV3.weightedRank C p (.hoist e) sc)
        k view next sc st memo := fun _ _ _ run site h' =>
    have ⟨_, _, ho⟩ := prefix_shape _ view _ _ _ _ _ _ run
    hoist_reached trans B out (E.request _ _ _ (h ho)) _ _ site h'
  unfold SliceEntryBelow
  split
  · refine ⟨fun site h => hoist_reached trans B out (operand (by simp)) _ _ site h, ?_⟩
    intro bh st1 m1 hb bc st2 m2 cb
    refine ⟨fun site h => hoist_reached trans B out (operand (by simp)) _ _ site h, ?_⟩
    intro ih st3 m3 hi ic st4 m4 ci _ _ _ _ site h
    exact hoist_reached trans B out (E.request _ _ _ (.shifted _
      (capture_held (out _ _ _ ⟨_, _, _, _, hb⟩) _ _ _ _ _ _ cb)
      (capture_held (out _ _ _ ⟨_, _, _, _, hi⟩) _ _ _ _ _ _ ci))) _ _ site h
  · refine ⟨fun site h => hoist_reached trans B out (operand (by simp)) _ _ site h, ?_, ?_⟩
    · intro kh Γ q m1 run _
      exact lowerV2_stmt (E.statement _ _ _ (.held _ _ _ _ (out _ _ _ ⟨_, _, _, _, run⟩)))
    · intro kh Γ q m1 run xv st2 m2 held
      refine ⟨fun site h => hoist_reached trans B out (operand (by simp)) _ _ site h, ?_⟩
      intro _ _ _ _ _ _ _ _ site h
      exact hoist_reached trans B out (E.request _ _ _ (.offset _ _ _ _ (index_atom held)))
        _ _ site h
  · exact ⟨open_ rfl, resume (.element _)⟩
  · exact ⟨open_ rfl, resume .length⟩
  · exact ⟨open_ rfl, resume (.decode _)⟩
  · refine ⟨open_ rfl, ?_⟩
    intro o Γ q m1 run A path _ ws _ L j r copy st2 m2 hc T s st3 m3 h
    obtain ⟨_, _, ho⟩ := prefix_shape _ _ _ _ _ _ _ _ run
    exact lowerV2_stmt (E.statement _ _ _ (.copy T L j r ho
      (elementCopy_shape _ _ _ _ _ _ _ _ _ _ hc) (decodeStmt_mem h)))
  · rename_i h₁ h₂ h₃ h₄ h₅ h₆
    unfold Conversion.dedicated at dedicated
    split at dedicated
    · exact h₁ _ _ _ rfl rfl
    · exact h₂ _ _ _ _ rfl rfl
    · exact h₃ _ _ rfl rfl
    · exact h₄ _ rfl rfl
    · exact h₅ _ _ rfl rfl
    · exact h₆ _ rfl rfl
    · exact selected rfl
    · cases dedicated

/-! ## Stability and the goal, conditionally -/

variable [DecidableRel (WellFoundedRelation.rel (α := α))]

/-- **`RankOpen` with the two scoped bounds**: what the hoist and statement arms leave open at one
potential and one `R`, at the measured knot. The last three fields are those of `RankOpen`. -/
structure ScopedOpen (C : Contract) (R : RawExpr → RawExpr → Prop) (p : Call → ElabScope → α) :
    Prop where
  bounds : MemberScoped C R p
  early : EarlyScoped R p
  outputs : OutputsWithin R (knotWith (ElabV3.weightedRank C p) C)
  routes : OpenRoutes C p (knotWith (ElabV3.weightedRank C p) C)
  stmt : StmtArmConditional.StmtSelectedDecreases C p

/-- It asks no more than `RankOpen`. -/
theorem ScopedOpen.of_open (o : RankOpen C R p) : ScopedOpen C R p :=
  ⟨.of_bounds o.bounds, .of_bounds o.early, o.outputs, o.routes, o.stmt⟩

/-- `RankClosed.stable_of_outsideAgree` from the scoped bounds. -/
theorem stable_of_outsideAgree (o : ScopedOpen C R p) (trans : Transitive α)
    (outside : OutsideAgree C p) (declared : DeclaredCallValue C p) :
    Stable (ElabV3.weightedRank C p) (knotF C) (knotWith (ElabV3.weightedRank C p) C) :=
  stableOfArms C _
    (fun e sc => funext fun st => funext fun memo => hoist_cut_agreement _ _ e sc st memo
      (hoistEntryBelow trans o.bounds o.early o.outputs o.routes e sc st memo))
    (StmtArmConditional.stmtArm C p o.stmt)
    fun f args res w t c rn sf sc => funext fun st => funext fun memo => Eq.symm <|
      if d : CallArm.Dispatches sc f c then by
        obtain ⟨rfl, d⟩ := d
        cases all : sc.funs.all (·.1 != f) with
        | true => exact outside f args res w t rn sf sc all st memo
        | false =>
          obtain rfl : f = callValueName := d.resolve_right (by simp [all])
          exact declared args res w t rn sf sc all st memo
      else CallArm.call_cut_agreeV2 C p _ sc f args res w t c rn sf (fun hd => absurd hd d) st memo

omit [FreshNames] in
/-- **The public goal conditionally**, as `RankClosed.elabKernelTotal_of_outsideAgree` with
`ScopedOpen` in place of `RankOpen`. No hypothesis is proved here; as there, the case of a fresh name
that is `#callValue` is open. -/
theorem elabKernelTotal_of_outsideAgree (trans : Transitive α)
    (p : Contract → Call → ElabScope → α)
    (R : ∀ [FreshNames], Contract → RawExpr → RawExpr → Prop)
    (parts : ∀ [FreshNames] (C : Contract), ScopedOpen C (R C) (p C))
    (outside : ∀ [FreshNames] (C : Contract), OutsideAgree C (p C))
    (declared : ∀ [FreshNames] (C : Contract), DeclaredCallValue C (p C))
    (record : ∀ [FreshNames] (C : Contract),
      elabRec C () = elabRecV2 (ElabV3.weightedRank C (p C)) C ())
    (call : ∀ [FreshNames] (C : Contract) f args res resW targets ctor resNew selfFrame,
      elabCallRet C f args res resW targets ctor resNew selfFrame =
        elabCallRetV2 (ElabV3.weightedRank C (p C)) C
          f args res resW targets ctor resNew selfFrame) :
    Goals.elabKernelTotal :=
  kernelTotalOfMeasured (fun C => ElabV3.weightedRank C (p C))
    (fun C => stable_of_outsideAgree (parts C) trans (outside C) (declared C)) record call

/-- info: 'Solidity.ElabKnotLaws.RankClosed.ScopedEntryRoute.rankOpen_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rankOpen_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.ScopedEntryRoute.coding_early_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms coding_early_fails
/-- info: 'Solidity.ElabKnotLaws.RankClosed.ScopedEntryRoute.MemberScoped.of_bounds' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms MemberScoped.of_bounds
/-- info: 'Solidity.ElabKnotLaws.RankClosed.ScopedEntryRoute.EarlyScoped.of_bounds' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms EarlyScoped.of_bounds
/-- info: 'Solidity.ElabKnotLaws.RankClosed.ScopedEntryRoute.hoistEntryBelow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms hoistEntryBelow
/-- info: 'Solidity.ElabKnotLaws.RankClosed.ScopedEntryRoute.sliceEntry_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sliceEntry_below
/-- info: 'Solidity.ElabKnotLaws.RankClosed.ScopedEntryRoute.stable_of_outsideAgree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms stable_of_outsideAgree
/-- info: 'Solidity.ElabKnotLaws.RankClosed.ScopedEntryRoute.elabKernelTotal_of_outsideAgree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms elabKernelTotal_of_outsideAgree

end Solidity.ElabKnotLaws.RankClosed.ScopedEntryRoute
