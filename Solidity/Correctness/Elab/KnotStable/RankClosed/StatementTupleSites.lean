import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryRawPrelude
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryStatementTuples
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementClosed
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementTupleClosed

/-!
# The two tuple fields from strict drops at related pairs

`StatementTupleClosed` proves the fields `tupleDecl` and `tupleAssign` of `StatementClosed.Open` from
`Comparisons C p`. Some of those inputs speak of the measured knot of `p`, so they do not carry over to
another potential. `Related C R s sc i sc'` names the pairs of a tuple statement `s` at `sc` and a
requested child `i` at `sc'`, without a potential. Its scopes are always equal.

| pairs | constructor |
|---|---|
| the statements of builtin `abi.decode` | `Emits.decl`, `Emits.assign` |
| the declarations of a tuple declaration | `Direct.literalLocal`, `Direct.declLocal` |
| the components of a literal tuple | `Direct.declLiteral`, `Direct.assignLiteral`, `Routed.component` |
| the conditional of a ternary, the local of a computed callee | `Routed.conditional`, `Routed.callee` |
| the captures and the tree of a dispatch | `Dispatch`, in `Routed.valueDispatch`, `Routed.namedDispatch` |
| an operand, a late copy, the result and the writes of an ordinary call | `Ordinary` |

**The drops are hypotheses** (`Drops C R p`), as is the output relation `WithinV2 C R p`. No rank and no
charge is chosen, no comparison is proved at a concrete potential, and neither hypothesis is claimed to
hold at one: `EntryStatementTupleDecode.write_ties` has a decoded write that ties with its assignment at a
rank of that module. That is not repaired here. `Solidity.Goals.elabKernelTotal` is not proved.

* `fields`: drops and the output relation at `p` give both fields. `comparisons` gives `Comparisons C p`.
* `fields_transfer`: the same at `p'`, where at each related pair a drop of `p`, or a comparison
  supplied directly, gives a drop of `p'`.
* `fields_ahead`: at `EntryRawPrelude.ahead d p`, from the claim `Level C R d` that `d` does not rise at a
  related pair. `ahead_drops` shows that this claim is exact where `p` drops.
* `Related.reached`: a pair off the builtin decoding is in `EntryStatementTuples.Reached` at some context.
  That relation drops guards, so it does not replace this one.

`RaisedStatementTuples.dispatch_rises` and `result_rises` have requests of the shapes `Dispatch.tree` and
`Ordinary.result` that rise in both of its components. Whether they are related pairs is not checked here;
where they are, `Level` fails for such a component.

**Run premises.** A declaration without a value hands nothing to the knot, so the premise that the
declarations have succeeded is kept as a run of `declare`, which has no potential: `declare_run` shows
it equal to the run at every measured knot. The self-read check mentions no knot and stays as it is.
The premises on an ordinary call are runs of hoisting and of the call at the measured knot. They are
replaced by facts on what these return, in `Ordinary`.

**Converse.** `comparisons_iff`: `Comparisons C p` is exactly the drops at `Direct` pairs with
`CallComparisons` at each ordinary call. For the four constructors of `Ordinary` no converse is proved:

* `operand`, `lateCopy`: the field `preparation` certifies a trace at each state; `Requests` and
  the late copies list what hoisting may request, for any type and name;
* `result`: its field speaks of the arguments that a run returned, not of all that `Prepared` admits;
* `write`: its field speaks of the names that a run of the call returned, not of all lists as long.
-/
namespace Solidity.ElabKnotLaws.RankClosed.StatementTupleSites
open Semantics ElabV2 ElabAgree
open ElabAgree.StmtDecreases
open ElabAgree.HoistCallTailDecreases (Requests)
open StatementCasesV2 (Always)
open AnyHoistV2 (WithinV2)
open StatementTupleDispatch (DispatchBounds Miss Signature tree)
open StatementTupleEntry (Targets AfterAbi noSelfRead)
open StatementTupleTail (CallComparisons FallThrough resultRequest)
open StatementTupleClosed (Comparisons TailComparisons measured)
open EntryRawPrelude (ahead ahead_iff)

/-! ## The declarations, without a potential -/
section Declarations
variable [FreshNames] (C : Contract)

/-- The knot that refuses every request. -/
def refusing : DecodeKnot C := fun _ => throw ""

/-- The declarations `T x;` of a tuple declaration, each by its own arm. They request nothing, so the
knot below them can refuse everything. -/
def declare (vs : List (Option (RawTy × String))) : ElabM (SProg C) :=
  elabStmtsPWith C (fun s => knotF C (refusing C) (.stmt s)) (Targets.decl vs).declarations

variable {C}

private theorem bare (K : DecodeKnot C) (T : RawTy) (x : String) :
    knotF C K (.stmt (.decl T x none)) = knotF C (refusing C) (.stmt (.decl T x none)) := by
  funext sc st memo
  obtain ⟨sites, trace, none⟩ :=
    decl_below (C := C) (k := K) (B := fun _ => False) T x sc st memo
  refine (trace.cut_run (fun _ _ => 0) 0 fun site m => (none site m).elim).trans ?_
  exact congrArg (fun k => knotF C k (.stmt (.decl T x Option.none)) sc st memo)
    (funext fun _ => funext fun _ => if_neg (Nat.lt_irrefl 0))

/-- **The run of the declarations is the same at every measured knot**, whatever the measure. -/
theorem declare_run {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))] (μ : Call → ElabScope → α)
    (vs : List (Option (RawTy × String))) :
    (callBodyRec C (knotWith μ C)).elabStmtsP (Targets.decl vs).declarations = declare C vs := by
  change elabStmtsPWith C (fun s => knotWith μ C (.stmt s)) _ = _
  have each : ∀ s ∈ (Targets.decl vs).declarations,
      knotWith μ C (.stmt s) = knotF C (refusing C) (.stmt s) := by
    intro s member
    obtain ⟨_, _, eq⟩ := List.mem_filterMap.mp member
    obtain ⟨⟨T, x⟩, rfl, rfl⟩ := Option.map_eq_some_iff.mp eq
    exact funext fun sc => (fix_eq μ (knotF C) _ sc).trans (congrFun (bare _ T x) sc)
  unfold declare
  generalize (Targets.decl vs).declarations = ss at each
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [elabStmtsPWith, each s (.head _), ih fun t ht => each t (.tail _ ht)]

end Declarations

/-! ## The related pairs -/
section Relation
variable [FreshNames] (C : Contract) (R : RawExpr → RawExpr → Prop)

/-- The statements that the tuple statement `s` at `sc` becomes where the passes leave a builtin
`abi.decode`, with the guards of `Comparisons.declDecode` and `Comparisons.assignDecode`. -/
inductive Emits : RawStmt → ElabScope → RawStmt → Prop
  | decl {vs r sc Γ r₁ d ts t} (x : String) :
      (∀ view rest, r ≠ .call "#sliceDecode" (view :: rest)) →
      sc.funs.all (·.1 != "abi.decode") = true → r.orderNamed sc.funs = .ok r₁ →
      fnPure C Γ r₁ = .ok (.call "abi.decode" [d, .tuple ts]) → vs.length = ts.length →
      t ∈ StatementAbiDecodeTuples.decodeDecls C x vs d ts → Emits (.tupleDecl vs r) sc t
  | assign {ls r sc Γ r₁ ls₁ ls₂ d ts t} (x : String) :
      (∀ view rest, r ≠ .call "#sliceDecode" (view :: rest)) →
      sc.funs.all (·.1 != "abi.decode") = true →
      (RawStmt.tupleAssign ls r).mapExprsM (·.orderNamed sc.funs) = .ok (.tupleAssign ls₁ r₁) →
      (RawStmt.tupleAssign ls₁ r₁).mapExprsM (fnPure C Γ) =
        .ok (.tupleAssign ls₂ (.call "abi.decode" [d, .tuple ts])) → ls₂.length = ts.length →
      t ∈ StatementAbiDecodeTuples.decodeAssigns C x ls₂ d ts → Emits (.tupleAssign ls r) sc t

/-- The requests of `DispatchBounds`: the captures, then the tree of candidates. -/
inductive Dispatch (sc : ElabScope) (ts : List (Option RawExpr)) (h ty : String)
    (args : List RawExpr) : Call → Prop
  | capture {ps rs cands pre tag actuals s} : Signature C ty ts args ps rs →
      ElabAgree.Out sc (internalDispatchCandidates C sc h ty) cands →
      ElabAgree.Out sc (dispatchCaptures C (.name h) ty ps args) (pre, tag, actuals) → s ∈ pre →
      Dispatch sc ts h ty args (.stmt s)
  | tree {ps rs cands pre tag actuals} : Signature C ty ts args ps rs →
      ElabAgree.Out sc (internalDispatchCandidates C sc h ty) cands →
      ElabAgree.Out sc (dispatchCaptures C (.name h) ty ps args) (pre, tag, actuals) →
      Dispatch sc ts h ty args (.stmt (tree ts tag actuals cands (StatementTupleDispatch.failure sc)))

/-- The requests of the final tuple at `sc` and `st`, by the prepared right side: those of
`TailComparisons`, but for an ordinary call. -/
inductive Routed (sc : ElabScope) (st : ECtx × Nat) (direct : Bool) (ts : List (Option RawExpr)) :
    RawExpr → Call → Prop
  | component {es t} : es.length = ts.length → Component direct ts es t →
      Routed sc st direct ts (.tuple es) (.stmt t)
  | conditional (c a b) : Routed sc st direct ts (.ternary c a b)
      (.stmt (.ite c [.tupleAssign ts a] [.tupleAssign ts b]))
  | callee {h rest ty} : fnTyOfExpr C st.1 h = some ty →
      Routed sc st direct ts (.call callValueName (h :: rest))
        (.stmt (.decl (.named ty) (CallArm.seName st.2) (some h)))
  | valueDispatch {h rest ty i} : fnTyOfExpr C st.1 h = some ty →
      Dispatch C sc ts (CallArm.seName st.2) ty rest i →
      Routed sc st direct ts (.call callValueName (h :: rest)) i
  | namedDispatch {f args ty i} : Miss C st.1 f args → sc.funs.all (·.1 != f) = true →
      fnTyOf? C st.1 f = some ty → Dispatch C sc ts f ty args i →
      Routed sc st direct ts (.call f args) i

/-- **The requests of an ordinary call** `f(args)`: of its operands, the copies that the source-order
schedule runs late, the call at the prepared arguments, and the writes of its results. In place of the
runs at a knot, `result` has what preparation keeps of the source arguments, and `write` has the number
of results. `StatementTupleCallTernary.OrdinaryBounds` has the same four entries as a structure of
bounds, and lets preparation return fewer arguments; `Reached` needs as many, which every run returns. -/
inductive Ordinary (sc : ElabScope) (ts : List (Option RawExpr)) (f : String) (args : List RawExpr) :
    Call → Prop
  | operand {a i} : a ∈ args → Requests C R a i → Ordinary sc ts f args i
  | lateCopy (T y x) : C.evalOrder.binaryLeftToRight = true →
      f = "constructor" ∨ sc.funs.any (·.1 == f) = true →
      Ordinary sc ts f args (.stmt (.declMemory T y (some (.name x))))
  | result {as} : HoistCallTailDecreases.Prepared R args as → as.length = args.length →
      Ordinary sc ts f args (resultRequest f as)
  | write {rs : List (Var × LocalTy)} {t r ty} : rs.length = ts.length → (some t, (r, ty)) ∈ ts.zip rs →
      Ordinary sc ts f args (.stmt (.assign t (.name (toString r))))

/-- `s` at `sc`, not a literal, not an early `#sliceDecode` and not decoded, reaches the final tuple with
the targets `ts` and the right side `r`, at the state `st`. For a declaration this is the state after its
locals. -/
inductive Arrives (sc : ElabScope) :
    RawStmt → Bool → List (Option RawExpr) → ECtx × Nat → RawExpr → Prop
  | decl {vs r r'} {st checked reached : ECtx × Nat} {memo cm rm P} : (∀ es, r ≠ .tuple es) →
      (∀ view rest, r ≠ .call "#sliceDecode" (view :: rest)) →
      AfterAbi C sc st.1 (.tupleDecl vs r) (.tupleDecl vs r') →
      noSelfRead vs r' sc st memo = .ok ((⟨⟩, checked), cm) →
      declare C vs sc checked cm = .ok ((P, reached), rm) →
      Arrives sc (.tupleDecl vs r) true (Targets.decl vs).places reached r'
  | assign {ls r ls' r'} {st : ECtx × Nat} : (∀ es, r ≠ .tuple es) →
      (∀ view rest, r ≠ .call "#sliceDecode" (view :: rest)) →
      AfterAbi C sc st.1 (.tupleAssign ls r) (.tupleAssign ls' r') →
      Arrives sc (.tupleAssign ls r) false ls' st r'

/-- **The related pairs off an ordinary call.** `Comparisons` asks for a drop at each of them. -/
inductive Direct : RawStmt → ElabScope → Call → ElabScope → Prop
  | decoded {s sc t} : Emits C s sc t → Direct s sc (.stmt t) sc
  | literalLocal {vs es sc Γ es' t} :
      Prepared C sc Γ (.tupleDecl vs (.tuple es)) (.tupleDecl vs (.tuple es')) →
      (∀ v ∈ vs.filterMap id, (RawExpr.tuple es').mentions v.2 = false) →
      t ∈ (Targets.decl vs).declarations → Direct (.tupleDecl vs (.tuple es)) sc (.stmt t) sc
  | declLiteral {vs es sc Γ es' t} :
      Prepared C sc Γ (.tupleDecl vs (.tuple es)) (.tupleDecl vs (.tuple es')) →
      (∀ v ∈ vs.filterMap id, (RawExpr.tuple es').mentions v.2 = false) →
      (∃ start startMemo P finish finishMemo,
        declare C vs sc start startMemo = .ok ((P, finish), finishMemo)) →
      es'.length = vs.length → Component true (Targets.decl vs).places es' t →
      Direct (.tupleDecl vs (.tuple es)) sc (.stmt t) sc
  | declLocal {vs r sc Γ r' t} : (∀ es, r ≠ .tuple es) →
      (∀ view rest, r ≠ .call "#sliceDecode" (view :: rest)) →
      AfterAbi C sc Γ (.tupleDecl vs r) (.tupleDecl vs r') →
      t ∈ (Targets.decl vs).declarations → Direct (.tupleDecl vs r) sc (.stmt t) sc
  | assignLiteral {ls es sc Γ ls' es' t} :
      Prepared C sc Γ (.tupleAssign ls (.tuple es)) (.tupleAssign ls' (.tuple es')) →
      es'.length = ls'.length → Component false ls' es' t →
      Direct (.tupleAssign ls (.tuple es)) sc (.stmt t) sc
  | routed {s sc direct ts st r i} : Arrives C sc s direct ts st r → Routed C sc st direct ts r i →
      Direct s sc i sc

/-- **A tuple statement and a child it requests**, each with its scope. -/
inductive Related : RawStmt → ElabScope → Call → ElabScope → Prop
  | direct {s sc i sc'} : Direct C s sc i sc' → Related s sc i sc'
  | ordinary {s sc direct ts st f args i} : Arrives C sc s direct ts st (.call f args) →
      FallThrough C sc st.1 f args → (castTy? f).isNone = true → Ordinary C R sc ts f args i →
      Related s sc i sc

/-- **The hypothesis on `p`**: a strict drop at every related pair. -/
abbrev Drops {α : Type} [WellFoundedRelation α] (p : Call → ElabScope → α) : Prop :=
  ∀ s sc i sc', Related C R s sc i sc' → WellFoundedRelation.rel (p i sc') (p (.stmt s) sc)

/-- **The hypothesis on a component** put in front: it does not rise at a related pair. -/
abbrev Level (d : Call → ElabScope → Nat) : Prop :=
  ∀ s sc i sc', Related C R s sc i sc' → d i sc' ≤ d (.stmt s) sc

end Relation

variable [FreshNames] {C : Contract} {R : RawExpr → RawExpr → Prop}
  {α : Type} [WellFoundedRelation α] {p : Call → ElabScope → α}

/-- **Off the builtin decoding, a related pair is one of the landed relation**, at some context `Γ`.
What is proved at `EntryStatementTuples.Reached` for every `Γ` then holds at it. -/
theorem Related.reached {s : RawStmt} {sc sc' : ElabScope} {i : Call} (q : Related C R s sc i sc') :
    sc' = sc ∧ ((∃ t, i = .stmt t ∧ Emits C s sc t) ∨
      ∃ Γ, EntryStatementTuples.Reached C R sc Γ s i) := by
  have declared {vs r t} (m : t ∈ (Targets.decl vs).declarations) (Γ) :
      EntryStatementTuples.Reached C R sc Γ (.tupleDecl vs r) (.stmt t) := by
    obtain ⟨_, inside, eq⟩ := List.mem_filterMap.mp m
    obtain ⟨⟨T, x⟩, rfl, rfl⟩ := Option.map_eq_some_iff.mp eq
    exact .declare rfl inside
  have final {direct ts st r} (arrives : Arrives C sc s direct ts st r)
      (request : EntryStatementTuples.Request C R sc direct ts r i) :
      ∃ Γ, EntryStatementTuples.Reached C R sc Γ s i := by
    have after {Γ s s'} : AfterAbi C sc Γ s s' → Prepared C sc Γ s s' :=
      fun ⟨_, _, _, ⟨_, one, two⟩, _, three, four⟩ => ⟨_, _, _, one, two, three, four⟩
    cases arrives with
    | decl _ _ passes => exact ⟨_, .request (after passes) (.decl _ _) request⟩
    | assign _ _ passes => exact ⟨_, .request (after passes) (.assign _ _) request⟩
  have dispatch {direct ts f args h ty rest}
      (runs : EntryStatementTuples.Runs C sc f args h ty rest) (q : Dispatch C sc ts h ty rest i) :
      EntryStatementTuples.Request C R sc direct ts (.call f args) i := by
    cases q with
    | capture sig _ run m => exact .capture runs sig run m
    | tree sig scan run => exact .chain runs sig scan run
  cases q with
  | direct q =>
    cases q with
    | decoded e => exact ⟨rfl, .inl ⟨_, rfl, e⟩⟩
    | literalLocal _ _ m | declLocal _ _ _ m => exact ⟨rfl, .inr ⟨[], declared m _⟩⟩
    | declLiteral prep _ _ _ c => exact ⟨rfl, .inr ⟨_, .request prep (.decl _ _) (.component c)⟩⟩
    | assignLiteral prep _ c => exact ⟨rfl, .inr ⟨_, .request prep (.assign _ _) (.component c)⟩⟩
    | routed arrives q =>
      refine ⟨rfl, .inr (final arrives ?_)⟩
      cases q with
      | component _ c => exact .component c
      | conditional c a b => exact .ternary c a b
      | callee typed => exact .callee _ typed
      | valueDispatch typed q => exact dispatch (.value _ typed) q
      | namedDispatch _ free typed q => exact dispatch (.named free typed) q
  | ordinary arrives fall cast q =>
    have plain : EntryStatementTuples.Plain C sc _ _ := ⟨Option.isNone_iff_eq_none.mp cast, _, fall⟩
    refine ⟨rfl, .inr (final arrives ?_)⟩
    cases q with
    | operand m q => exact .operand plain m q
    | lateCopy T y x order known => exact .lateCopy T y x plain order known
    | result prep same => exact .result plain prep same
    | write _ m => exact .write _ plain (List.of_mem_zip m).1

/-! ## The comparisons, from the drops -/

/-- `DispatchBounds` is a drop at every pair of `Dispatch`. -/
theorem dispatch_iff {parent : α} {sc ts h ty args} : DispatchBounds C p parent sc ts h ty args ↔
    ∀ i, Dispatch C sc ts h ty args i → WellFoundedRelation.rel (p i sc) parent where
  mp b i q := by
    cases q with
    | capture sig scan run m => exact b.captures sig scan run _ m
    | tree sig scan run => exact b.fold sig scan run
  mpr low := ⟨fun sig scan run _ m => low _ (.capture sig scan run m),
    fun sig scan run => low _ (.tree sig scan run)⟩

/-- **What the output relation says of the result request**, at any knot: preparation returns as many
arguments as it was given, each a source argument, a name, or related by `R` to a source argument.
`callComparisons` uses nothing else of `WithinV2` for that request; for the requests of the operands it
passes `WithinV2` on to `StatementTupleTail.preparation_of_requests`. -/
theorem prepared_of_within {k : DecodeKnot C} (out : HoistBuiltinDecreases.OutputsWithin R k)
    (f : String) (args : List RawExpr) :
    ElabControlProof.Obs ((callBodyRec C k).hoistCallArgs f args) fun v =>
      HoistCallTailDecreases.Prepared R args v.2 ∧ v.2.length = args.length :=
  fun sc st memo v st' memo' run =>
    ⟨HoistCallTailDecreases.prepared_of_outputs
        (fun e sc st memo v st' memo' run => out e sc v ⟨st, memo, st', memo', run⟩)
        _ f args sc st memo v st' memo' run,
      ReceiverPushDecreases.callArgs_count _ _ f args sc st memo v st' memo' run⟩

variable [DecidableRel (WellFoundedRelation.rel (α := α))]

/-- **The comparisons of an ordinary call**, its preparation among them, at the measured knot and the
weighted rank of `p`, from drops of `p`. -/
theorem callComparisons (out : WithinV2 C R p) (s : RawStmt) (sc : ElabScope)
    (ts : List (Option RawExpr)) (f : String) (args : List RawExpr)
    (low : ∀ i, Ordinary C R sc ts f args i →
      WellFoundedRelation.rel (p i sc) (p (.stmt s) sc)) :
    CallComparisons (measured C p) (ElabV3.weightedRank C p)
      (ElabV3.weightedRank C p (.stmt s) sc) ts f args sc where
  preparation st memo := StatementTupleTail.preparation_of_requests f args sc st memo
    (fun e sc _ _ v _ _ run => out e sc v ⟨_, _, _, _, run⟩)
    (fun _ m i q => ReceiverPushDecreasesV2.underV2_request (st := st) (memo := memo) q
      (low i (.operand m q)))
    fun order known T y x => Prod.Lex.right _ (low _ (.lateCopy T y x order known))
  result _ _ _ _ _ _ run :=
    have ⟨prep, same⟩ := prepared_of_within out f args _ _ _ _ _ _ run
    Prod.Lex.right _ (low _ (.result prep same))
  write _ _ _ _ _ _ _ _ _ same _ _ _ m := Prod.Lex.right _ (low _ (.write same m))

/-- **`Comparisons` is exactly the drops at the pairs off an ordinary call, with `CallComparisons` at
each ordinary call.** So `Direct` asks for no more than `Comparisons` does. -/
theorem comparisons_iff : Comparisons C p ↔
    (∀ s sc i sc', Direct C s sc i sc' → WellFoundedRelation.rel (p i sc') (p (.stmt s) sc)) ∧
    ∀ s sc direct ts st f args, Arrives C sc s direct ts st (.call f args) →
      FallThrough C sc st.1 f args → (castTy? f).isNone = true →
      CallComparisons (measured C p) (ElabV3.weightedRank C p)
        (ElabV3.weightedRank C p (.stmt s) sc) ts f args sc := by
  constructor
  · intro cmp
    have arrived {s sc direct ts st r} (arrives : Arrives C sc s direct ts st r) :
        TailComparisons C p s ts direct sc st r := by
      cases arrives with
      | decl nonliteral ordinary passes check run =>
        exact cmp.declTail _ _ _ _ _ _ nonliteral ordinary passes _ _ check _ _ _
          (by rw [declare_run]; exact run)
      | assign nonliteral ordinary passes =>
        exact cmp.assignTail _ _ _ _ _ _ nonliteral ordinary passes
    refine ⟨fun s sc i sc' q => ?_, fun _ _ _ _ _ _ _ arrives fall cast =>
      (arrived arrives).ordinary _ _ rfl fall cast⟩
    cases q with
    | decoded e =>
      cases e with
      | decl x early free one two arity m =>
        exact cmp.declDecode _ _ _ early free _ _ _ _ one two arity x _ m
      | assign x early free one two arity m =>
        exact cmp.assignDecode _ _ _ early free _ _ _ _ _ _ one two arity x _ m
    | literalLocal prep safe m => exact cmp.declLiteralLocals _ _ _ _ _ prep safe _ m
    | declLiteral prep safe run arity c =>
      exact cmp.declLiteral _ _ _ _ _ prep safe (by simpa only [declare_run] using run) arity _ c
    | declLocal nonliteral early passes m => exact cmp.declLocals _ _ _ _ _ nonliteral early passes _ m
    | assignLiteral prep arity c => exact cmp.assignLiteral _ _ _ _ _ _ prep arity _ c
    | routed arrives q =>
      have tail := arrived arrives
      cases q with
      | component arity c => exact tail.component _ rfl arity _ c
      | conditional c a b => exact tail.conditional c a b rfl
      | callee typed => exact tail.callee _ _ _ rfl typed
      | valueDispatch typed q => exact Iff.mp dispatch_iff (tail.valueDispatch _ _ _ rfl typed) _ q
      | namedDispatch miss free typed q =>
        exact Iff.mp dispatch_iff (tail.namedDispatch _ _ _ rfl miss free typed) _ q
  · rintro ⟨low, call⟩
    have tail {s sc direct ts st r} (arrives : Arrives C sc s direct ts st r) :
        TailComparisons C p s ts direct sc st r := by
      have low {i} (q : Routed C sc st direct ts r i) := low s sc i sc (.routed arrives q)
      constructor
      · rintro es rfl arity t c; exact low (.component arity c)
      · rintro c a b rfl; exact low (.conditional c a b)
      · rintro h rest ty rfl typed; exact low (.callee typed)
      · rintro h rest ty rfl typed; exact Iff.mpr dispatch_iff fun _ q => low (.valueDispatch typed q)
      · rintro f args ty rfl miss free typed
        exact Iff.mpr dispatch_iff fun _ q => low (.namedDispatch miss free typed q)
      · rintro f args rfl fall cast; exact call _ _ _ _ _ _ _ arrives fall cast
    constructor
    · intro vs r sc early free Γ r₁ d ts one two arity x t m
      exact low _ _ _ _ (.decoded (.decl x early free one two arity m))
    · intro vs es sc Γ es' prep safe t m; exact low _ _ _ _ (.literalLocal prep safe m)
    · intro vs es sc Γ es' prep safe run arity t c
      exact low _ _ _ _ (.declLiteral prep safe (by simpa only [declare_run] using run) arity c)
    · intro vs r sc Γ r' nonliteral early passes t m
      exact low _ _ _ _ (.declLocal nonliteral early passes m)
    · intro vs r sc st memo r' nonliteral early passes checked cm check P reached rm run
      exact tail (.decl nonliteral early passes check (by rw [declare_run] at run; exact run))
    · intro ls r sc early free Γ r₁ ls₁ ls₂ d ts one two arity x t m
      exact low _ _ _ _ (.decoded (.assign x early free one two arity m))
    · intro ls es sc Γ ls' es' prep arity t c; exact low _ _ _ _ (.assignLiteral prep arity c)
    · intro ls r sc st ls' r' nonliteral early passes; exact tail (.assign nonliteral early passes)

/-- **All comparisons of the tuple fields**, from a strict drop at every related pair and the output
relation. -/
theorem comparisons (out : WithinV2 C R p) (low : Drops C R p) : Comparisons C p :=
  comparisons_iff.mpr ⟨fun s sc i sc' q => low s sc i sc' (.direct q),
    fun s sc _ ts _ f args arrives fall cast => callComparisons out s sc ts f args fun i q =>
      low s sc i sc (.ordinary arrives fall cast q)⟩

/-! ## The two fields -/

variable (C p) in
/-- The fields `tupleDecl` and `tupleAssign` of `StatementClosed.Open`, as they stand there. The early
`#sliceDecode` right sides belong to `tupleDeclSlice` and `tupleAssignSlice` of `StatementFamilies`. -/
structure Fields : Prop where
  tupleDecl : ∀ vs e, (∀ view rest, e ≠ .call "#sliceDecode" (view :: rest)) →
    Always C p (.tupleDecl vs e)
  tupleAssign : ∀ ls e, (∀ view rest, e ≠ .call "#sliceDecode" (view :: rest)) →
    Always C p (.tupleAssign ls e)

/-- **Both tuple fields**, from a strict drop at every related pair and the output relation. -/
theorem fields (out : WithinV2 C R p) (low : Drops C R p) : Fields C p :=
  ⟨StatementTupleClosed.tupleDecl (comparisons out low),
    StatementTupleClosed.tupleAssign (comparisons out low)⟩

/-- `Fields` fills the two fields of `Open`. -/
example (own : Fields C p) (others : StatementClosed.Open C p) : StatementClosed.Open C p :=
  { others with tupleDecl := own.tupleDecl, tupleAssign := own.tupleAssign }

/-! ## At another potential -/

omit [DecidableRel (WellFoundedRelation.rel (α := α))] in
/-- **The transfer to `p'`**: at each related pair `p` drops or a comparison is `Supplied`, and either
gives a drop of `p'`. The output relation is asked at `p'`, whose measured knot is another. -/
theorem fields_transfer {β : Type} [WellFoundedRelation β]
    [DecidableRel (WellFoundedRelation.rel (α := β))] {p' : Call → ElabScope → β}
    (Supplied : RawStmt → ElabScope → Call → ElabScope → Prop) (out : WithinV2 C R p')
    (low : ∀ s sc i sc', Related C R s sc i sc' →
      WellFoundedRelation.rel (p i sc') (p (.stmt s) sc) ∨ Supplied s sc i sc')
    (carry : ∀ s sc i sc', Related C R s sc i sc' →
      WellFoundedRelation.rel (p i sc') (p (.stmt s) sc) ∨ Supplied s sc i sc' →
      WellFoundedRelation.rel (p' i sc') (p' (.stmt s) sc)) : Fields C p' :=
  fields out fun s sc i sc' q => carry s sc i sc' q (low s sc i sc' q)

omit [DecidableRel (WellFoundedRelation.rel (α := α))] in
/-- **A component in front**: where `p` drops at every related pair, `ahead d p` does so exactly if `d`
does not rise at any. -/
theorem ahead_drops {d : Call → ElabScope → Nat} (low : Drops C R p) :
    Drops C R (ahead d p) ↔ Level C R d :=
  ⟨fun h s sc i sc' q => (ahead_iff (low s sc i sc' q)).mp (h s sc i sc' q),
    fun h s sc i sc' q => (ahead_iff (low s sc i sc' q)).mpr (h s sc i sc' q)⟩

omit [DecidableRel (WellFoundedRelation.rel (α := α))] in
/-- **Both tuple fields with a component `d` in front**: `d` does not rise at a related pair, and drops
where `p` does not. -/
theorem fields_ahead [DecidableRel (WellFoundedRelation.rel (α := Nat × α))]
    {d : Call → ElabScope → Nat} (out : WithinV2 C R (ahead d p)) (level : Level C R d)
    (low : ∀ s sc i sc', Related C R s sc i sc' →
      WellFoundedRelation.rel (p i sc') (p (.stmt s) sc) ∨ d i sc' < d (.stmt s) sc) :
    Fields C (ahead d p) :=
  fields_transfer (fun s sc i sc' => d i sc' < d (.stmt s) sc) out low fun s sc i sc' q h =>
    h.elim (fun h => (ahead_iff h).mpr (level s sc i sc' q)) (.left _ _)

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementTupleSites.comparisons_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms comparisons_iff
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementTupleSites.fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fields
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementTupleSites.fields_transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fields_transfer
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementTupleSites.ahead_drops' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms ahead_drops
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementTupleSites.fields_ahead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fields_ahead
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementTupleSites.Related.reached' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Related.reached

end Solidity.ElabKnotLaws.RankClosed.StatementTupleSites
