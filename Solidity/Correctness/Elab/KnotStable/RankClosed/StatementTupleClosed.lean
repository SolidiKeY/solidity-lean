import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementAbiDecodeTuples
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementLiteralTuples
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementTupleDispatch
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementTupleEntry
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementTupleFallback
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementTupleTail

/-!
# The two ordinary tuple fields of the Stmt arm, from named comparisons

`tupleDecl` and `tupleAssign` have the statements of the fields of the same names of
`StatementCasesV2.StatementFamilies`, for a potential `p` in any type with a decidable
well-founded relation. A right side that is an early `#sliceDecode` call belongs to other fields.

**Conditional.** Every comparison is a hypothesis, a field of `Comparisons` or `TailComparisons`;
the step `et3r-rank-closed-stmt-final-calls` is to discharge them at the final rank. None is proved
at a concrete potential, their joint consistency is not claimed, and
`Solidity.Goals.elabKernelTotal` is not proved here. `OrdinaryCall` is a further hypothesis: it is
the statement of `callOrdinary`, which the step `et3r-rank-closed-tuple-call-ternary` adds to
`StatementTupleTail`, at the measured knot and the weighted rank. That theorem has not landed here.

The split follows production:

| right side | certificate |
|---|---|
| a literal tuple in the source | `StatementLiteralTuples` |
| `abi.decode(d, (…))` after `orderNamed` and `fnPure`, no `abi.decode` in scope | `StatementAbiDecodeTuples` |
| any other, also when a pass fails or `abi.decode` is declared | `StatementTupleEntry`, then `tail` on the prepared right side |

| prepared right side in `tail` | certificate |
|---|---|
| a literal tuple of the targets' length | `StmtDecreases.tuple_literal` |
| `callValueName` with a typed callee | `StatementTupleDispatch.callValue` |
| an undeclared name with a function type | `StatementTupleDispatch.named` |
| any other call | `OrdinaryCall` |
| a ternary | `StatementTupleTail.ternary` |
| a literal tuple of another length, any other form | `refused`: no request |
-/
namespace Solidity.ElabKnotLaws.RankClosed.StatementTupleClosed
open Semantics ElabV2 ElabAgree
open ElabAgree.StmtDecreases
open StatementCasesV2 (Always StatementFamilies)
open StatementTupleDispatch (DispatchBounds Miss)
open StatementTupleEntry (Targets AfterAbi BeforeAbi abiSelector noSelfRead)
open StatementTupleFallback (IsFallback)
open StatementTupleTail (CallComparisons FallThrough Low)
open scoped ElabAgree.StmtDecreases

/-! ## The hypotheses -/
section Hypotheses
variable [FreshNames] (C : Contract) {α : Type} [WellFoundedRelation α]

/-- An ordinary call decreases once both function-value probes miss: the statement of the open
`callOrdinary` (see the module header) at the knot `k`, potential `q` and `bound`. -/
def OrdinaryCall (k : DecodeKnot C) (q : Call → ElabScope → α) (bound : α) : Prop :=
  ∀ (ts : List (Option RawExpr)) (f : String) (args : List RawExpr) (direct : Bool)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo), FallThrough C sc st.1 f args →
    ((castTy? f).isNone = true → CallComparisons k q bound ts f args sc) →
    Below C k (Low q bound) (fun K => (callBodyRec C K).elabTuple ts (.call f args) direct) sc st memo

variable (p : Call → ElabScope → α)

/-- The statement `t` is below the statement `s`, both at `sc`. -/
abbrev Lower (t s : RawStmt) (sc : ElabScope) : Prop :=
  WellFoundedRelation.rel (p (.stmt t) sc) (p (.stmt s) sc)

variable [DecidableRel (WellFoundedRelation.rel (α := α))]

/-- The production knot, cut at the weighted rank of `p`. -/
abbrev measured : DecodeKnot C := knotWith (ElabV3.weightedRank C p) C

/-- The comparisons at the final tuple `elabTuple ts rhs direct`, reached at `sc` and `st` from the
statement `s`. Each has at least the guards of the certificate that the module's table names. -/
structure TailComparisons (s : RawStmt) (ts : List (Option RawExpr)) (direct : Bool)
    (sc : ElabScope) (st : ECtx × Nat) (rhs : RawExpr) : Prop where
  /-- The captures, writes and dropped values of a literal tuple. -/
  component : ∀ es, rhs = .tuple es → es.length = ts.length →
    ∀ t, Component direct ts es t → Lower p t s sc
  /-- The conditional of a ternary. -/
  conditional : ∀ c a b, rhs = .ternary c a b →
    Lower p (.ite c [.tupleAssign ts a] [.tupleAssign ts b]) s sc
  /-- The local that holds a computed callee. -/
  callee : ∀ h rest ty, rhs = .call callValueName (h :: rest) → fnTyOfExpr C st.1 h = some ty →
    Lower p (.decl (.named ty) (CallArm.seName st.2) (some h)) s sc
  /-- The dispatch on that local. -/
  valueDispatch : ∀ h rest ty, rhs = .call callValueName (h :: rest) →
    fnTyOfExpr C st.1 h = some ty →
    DispatchBounds C p (p (.stmt s) sc) sc ts (CallArm.seName st.2) ty rest
  /-- The dispatch on a named function value. -/
  namedDispatch : ∀ f args ty, rhs = .call f args → Miss C st.1 f args →
    sc.funs.all (·.1 != f) = true → fnTyOf? C st.1 f = some ty →
    DispatchBounds C p (p (.stmt s) sc) sc ts f ty args
  /-- An ordinary call, at the weighted rank: its preparation is itself a certificate. -/
  ordinary : ∀ f args, rhs = .call f args → FallThrough C sc st.1 f args →
    (castTy? f).isNone = true → CallComparisons (measured C p) (ElabV3.weightedRank C p)
      (ElabV3.weightedRank C p (.stmt s) sc) ts f args sc

/-- **The comparisons of both tuple fields**, with the guards of the theorems that consume them. -/
structure Comparisons : Prop where
  /-- The statements that builtin `abi.decode` generates for a declaration. -/
  declDecode : ∀ vs r sc, (∀ view rest, r ≠ .call "#sliceDecode" (view :: rest)) →
    sc.funs.all (·.1 != "abi.decode") = true → ∀ Γ r₁ d ts, r.orderNamed sc.funs = .ok r₁ →
    fnPure C Γ r₁ = .ok (.call "abi.decode" [d, .tuple ts]) → vs.length = ts.length →
    ∀ x, ∀ t ∈ StatementAbiDecodeTuples.decodeDecls C x vs d ts, Lower p t (.tupleDecl vs r) sc
  /-- The declarations issued before a literal of the source is assigned. -/
  declLiteralLocals : ∀ vs es sc Γ es',
    Prepared C sc Γ (.tupleDecl vs (.tuple es)) (.tupleDecl vs (.tuple es')) →
    (∀ v ∈ vs.filterMap id, (RawExpr.tuple es').mentions v.2 = false) →
    ∀ t ∈ (Targets.decl vs).declarations, Lower p t (.tupleDecl vs (.tuple es)) sc
  /-- The writes and dropped values of a literal of the source, once its declarations have succeeded. -/
  declLiteral : ∀ vs es sc Γ es',
    Prepared C sc Γ (.tupleDecl vs (.tuple es)) (.tupleDecl vs (.tuple es')) →
    (∀ v ∈ vs.filterMap id, (RawExpr.tuple es').mentions v.2 = false) →
    (∃ start startMemo P finish finishMemo,
      (callBodyRec C (measured C p)).elabStmtsP (Targets.decl vs).declarations
        sc start startMemo = .ok ((P, finish), finishMemo)) →
    es'.length = vs.length → ∀ t, Component true (Targets.decl vs).places es' t →
      Lower p t (.tupleDecl vs (.tuple es)) sc
  /-- The declarations issued before any other right side is assigned. -/
  declLocals : ∀ vs r sc Γ r', (∀ es, r ≠ .tuple es) →
    (∀ view rest, r ≠ .call "#sliceDecode" (view :: rest)) →
    AfterAbi C sc Γ (.tupleDecl vs r) (.tupleDecl vs r') →
    ∀ t ∈ (Targets.decl vs).declarations, Lower p t (.tupleDecl vs r) sc
  /-- The final tuple, at the state that the declarations leave. -/
  declTail : ∀ vs r sc (st : ECtx × Nat) memo r', (∀ es, r ≠ .tuple es) →
    (∀ view rest, r ≠ .call "#sliceDecode" (view :: rest)) →
    AfterAbi C sc st.1 (.tupleDecl vs r) (.tupleDecl vs r') →
    ∀ checked cm, noSelfRead vs r' sc st memo = .ok ((⟨⟩, checked), cm) →
    ∀ P reached rm, (callBodyRec C (measured C p)).elabStmtsP (Targets.decl vs).declarations sc
      checked cm = .ok ((P, reached), rm) →
    TailComparisons C p (.tupleDecl vs r) (Targets.decl vs).places true sc reached r'
  /-- The statements that builtin `abi.decode` generates for an assignment. -/
  assignDecode : ∀ ls r sc, (∀ view rest, r ≠ .call "#sliceDecode" (view :: rest)) →
    sc.funs.all (·.1 != "abi.decode") = true → ∀ Γ r₁ ls₁ ls₂ d ts,
    (RawStmt.tupleAssign ls r).mapExprsM (·.orderNamed sc.funs) = .ok (.tupleAssign ls₁ r₁) →
    (RawStmt.tupleAssign ls₁ r₁).mapExprsM (fnPure C Γ) =
      .ok (.tupleAssign ls₂ (.call "abi.decode" [d, .tuple ts])) → ls₂.length = ts.length →
    ∀ x, ∀ t ∈ StatementAbiDecodeTuples.decodeAssigns C x ls₂ d ts,
      Lower p t (.tupleAssign ls r) sc
  /-- The captures, writes and dropped values of a literal of the source. -/
  assignLiteral : ∀ ls es sc Γ ls' es',
    Prepared C sc Γ (.tupleAssign ls (.tuple es)) (.tupleAssign ls' (.tuple es')) →
    es'.length = ls'.length → ∀ t, Component false ls' es' t →
      Lower p t (.tupleAssign ls (.tuple es)) sc
  /-- The final tuple of any other right side, at the rewritten targets. -/
  assignTail : ∀ ls r sc (st : ECtx × Nat) ls' r', (∀ es, r ≠ .tuple es) →
    (∀ view rest, r ≠ .call "#sliceDecode" (view :: rest)) →
    AfterAbi C sc st.1 (.tupleAssign ls r) (.tupleAssign ls' r') →
    TailComparisons C p (.tupleAssign ls r) ls' false sc st r'

end Hypotheses

variable [FreshNames] {C : Contract} {α : Type} [WellFoundedRelation α]
  {p : Call → ElabScope → α}

/-! ## The final tuple -/

/-- A literal tuple of another length and the forms of `IsFallback` request nothing. -/
private theorem refused {k : DecodeKnot C} {B : DecodeSite → Prop} (ts : List (Option RawExpr))
    (rhs : RawExpr) (direct : Bool) (sc st memo)
    (form : IsFallback rhs ∨ ∃ es, rhs = .tuple es ∧ es.length ≠ ts.length) :
    Below C k B (fun K => (callBodyRec C K).elabTuple ts rhs direct) sc st memo := by
  change Below C k B
    (fun K => elabTupleWith C (callBodyRec C K) (ElabRefine.prodOf K) ts rhs direct) sc st memo
  unfold elabTupleWith
  tuple_checks
  rcases form with fallback | ⟨es, rfl, arity⟩
  · cases rhs <;> first | exact fallback.elim | exact .const _ _ _ _
  · exact .ite (fun same => (arity (eq_of_beq same)).elim) fun _ => .refused _ _ _ _ _

/-- Dispatch comparisons at `p` hold at the weighted rank: every request keeps the reader. -/
private theorem weighted {s : RawStmt} {sc : ElabScope} {ts h ty args}
    (b : DispatchBounds C p (p (.stmt s) sc) sc ts h ty args) :
    DispatchBounds C (ElabV3.weightedRank C p) (ElabV3.weightedRank C p (.stmt s) sc)
      sc ts h ty args where
  captures sig scan cap t ht := Prod.Lex.right _ (b.captures sig scan cap t ht)
  fold sig scan cap := Prod.Lex.right _ (b.fold sig scan cap)

variable [DecidableRel (WellFoundedRelation.rel (α := α))]

/-- The final tuple at every prepared right side. -/
theorem tail (call : ∀ bound, OrdinaryCall C (measured C p) (ElabV3.weightedRank C p) bound)
    (s : RawStmt) (ts : List (Option RawExpr)) (direct : Bool) (rhs : RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (cmp : TailComparisons C p s ts direct sc st rhs) :
    Below C (measured C p) (Under C p s sc)
      (fun K => (callBodyRec C K).elabTuple ts rhs direct) sc st memo := by
  cases rhs with
  | tuple es =>
    by_cases arity : es.length = ts.length
    · exact tuple_literal ts es direct sc st memo fun t ht _ _ =>
        Prod.Lex.right _ (cmp.component es rfl arity t ht)
    · exact refused ts _ direct sc st memo (.inr ⟨es, rfl, arity⟩)
  | ternary c a b =>
    exact StatementTupleTail.ternary (p := ElabV3.weightedRank C p) ts c a b direct sc st memo
      (Prod.Lex.right _ (cmp.conditional c a b rfl))
  | call f args =>
    by_cases value : ∃ h rest ty, f = callValueName ∧ args = h :: rest ∧
        fnTyOfExpr C st.1 h = some ty
    · obtain ⟨h, rest, ty, rfl, rfl, typed⟩ := value
      exact StatementTupleDispatch.callValue (p := ElabV3.weightedRank C p) sc ts h rest ty direct
        st memo typed (Prod.Lex.right _ (cmp.callee h rest ty rfl typed))
        (weighted (cmp.valueDispatch h rest ty rfl typed))
    have miss : Miss C st.1 f args := fun h rest name shape =>
      Option.eq_none_iff_forall_ne_some.mpr fun ty typed => value ⟨h, rest, ty, name, shape, typed⟩
    by_cases named : sc.funs.all (·.1 != f) = true ∧ ∃ ty, fnTyOf? C st.1 f = some ty
    · obtain ⟨undeclared, ty, typed⟩ := named
      exact StatementTupleDispatch.named (p := ElabV3.weightedRank C p) sc ts f args ty direct
        st memo miss undeclared typed
        (weighted (cmp.namedDispatch f args ty rfl miss undeclared typed))
    have fall : FallThrough C sc st.1 f args :=
      ⟨fun name h rest shape => miss h rest (eq_of_beq name) shape, fun undeclared =>
        Option.eq_none_iff_forall_ne_some.mpr fun ty typed => named ⟨undeclared, ty, typed⟩⟩
    exact call _ ts f args direct sc st memo fall (cmp.ordinary f args rfl fall)
  | _ => exact refused ts _ direct sc st memo (.inl trivial)

/-! ## The builtin decoding -/

/-- The passes turn `r` into the payload of `abi.decode`. If a pass fails, they do not. -/
private def Decodes (C : Contract) (sc : ElabScope) (Γ : ECtx) (r : RawExpr) : Prop :=
  ∃ r₁ d ts, r.orderNamed sc.funs = .ok r₁ ∧
    fnPure C Γ r₁ = .ok (.call "abi.decode" [d, .tuple ts])

omit [WellFoundedRelation α] [DecidableRel (WellFoundedRelation.rel (α := α))] in
private theorem Decodes.shape {sc : ElabScope} {Γ : ECtx} {r : RawExpr} (h : Decodes C sc Γ r) :
    ∀ r₁ r₂, r.orderNamed sc.funs = .ok r₁ → fnPure C Γ r₁ = .ok r₂ →
      ∃ d ts, r₂ = .call "abi.decode" [d, .tuple ts] := by
  obtain ⟨_, d, ts, one, two⟩ := h
  intro _ _ one' two'
  cases one.symm.trans one'
  cases two.symm.trans two'
  exact ⟨d, ts, rfl⟩

/-- Where production selects the decoding, the passes give its payload. -/
private theorem selected {sc : ElabScope} {Γ : ECtx} {source targets : Targets}
    {r rhs d : RawExpr} {ts : List RawExpr} (passes : BeforeAbi C sc Γ (source.stmt r) targets rhs)
    (chosen : abiSelector (targets.stmt rhs) = some (d, ts)) : Decodes C sc Γ r := by
  have payload : rhs = .call "abi.decode" [d, .tuple ts] := by
    unfold abiSelector at chosen
    split at chosen <;> cases chosen <;> rename_i eq <;> cases targets <;> cases eq <;> rfl
  subst payload
  obtain ⟨_, first, second⟩ := passes
  cases source with
  | decl vs =>
    obtain ⟨r₁, one, eq⟩ := bind_ok first; cases eq
    obtain ⟨r₂, two, eq⟩ := bind_ok second
    cases targets <;> cases eq
    exact ⟨_, _, _, one, two⟩
  | assign ls =>
    obtain ⟨_, _, first⟩ := bind_ok first
    obtain ⟨r₁, one, eq⟩ := bind_ok first; cases eq
    obtain ⟨_, _, second⟩ := bind_ok second
    obtain ⟨r₂, two, eq⟩ := bind_ok second
    cases targets <;> cases eq
    exact ⟨_, _, _, one, two⟩

/-! ## The two fields -/

/-- No condition on hoisted values: the entry certificates pass theirs on without using it. -/
private theorem anyOutput : AnyHoistV2.WithinV2 C (fun _ _ => True) p := fun _ _ _ _ => trivial

/-- **The field `StatementFamilies.tupleDecl`**, from the comparisons. -/
theorem tupleDecl (call : ∀ bound, OrdinaryCall C (measured C p) (ElabV3.weightedRank C p) bound)
    (cmp : Comparisons C p) (vs : List (Option (RawTy × String))) (e : RawExpr)
    (ordinary : ∀ view rest, e ≠ .call "#sliceDecode" (view :: rest)) :
    Always C p (.tupleDecl vs e) := by
  intro sc st memo
  by_cases literal : ∃ es, e = .tuple es
  · obtain ⟨es, rfl⟩ := literal
    exact StatementLiteralTuples.tupleDecl vs es sc st memo anyOutput
      (cmp.declLiteralLocals vs es sc st.1) (cmp.declLiteral vs es sc st.1)
  have nonliteral : ∀ es, e ≠ .tuple es := fun es same => literal ⟨es, same⟩
  by_cases decoded : sc.funs.all (·.1 != "abi.decode") = true ∧ Decodes C sc st.1 e
  · exact StatementAbiDecodeTuples.tupleDecl vs e sc st memo ordinary decoded.1 decoded.2.shape
      (cmp.declDecode vs e sc ordinary decoded.1)
  exact StatementTupleEntry.tupleDecl vs e sc st memo nonliteral ordinary anyOutput
    (fun r' => cmp.declLocals vs e sc st.1 r' nonliteral ordinary)
    (fun _ _ _ _ _ passes chosen free =>
      (decoded ⟨free, selected (source := .decl vs) passes chosen⟩).elim)
    fun _ r' passes checked cm check P reached rm run => tail call _ _ true r' sc reached rm
      (cmp.declTail vs e sc st memo r' nonliteral ordinary passes checked cm check P reached rm run)

/-- **The field `StatementFamilies.tupleAssign`**, from the comparisons. -/
theorem tupleAssign (call : ∀ bound, OrdinaryCall C (measured C p) (ElabV3.weightedRank C p) bound)
    (cmp : Comparisons C p) (ls : List (Option RawExpr)) (e : RawExpr)
    (ordinary : ∀ view rest, e ≠ .call "#sliceDecode" (view :: rest)) :
    Always C p (.tupleAssign ls e) := by
  intro sc st memo
  by_cases literal : ∃ es, e = .tuple es
  · obtain ⟨es, rfl⟩ := literal
    exact StatementLiteralTuples.tupleAssign ls es sc st memo anyOutput
      (cmp.assignLiteral ls es sc st.1)
  have nonliteral : ∀ es, e ≠ .tuple es := fun es same => literal ⟨es, same⟩
  by_cases decoded : sc.funs.all (·.1 != "abi.decode") = true ∧ Decodes C sc st.1 e
  · exact StatementAbiDecodeTuples.tupleAssign ls e sc st memo ordinary decoded.1 decoded.2.shape
      (cmp.assignDecode ls e sc ordinary decoded.1)
  exact StatementTupleEntry.tupleAssign ls e sc st memo nonliteral ordinary anyOutput
    (fun _ _ _ _ _ passes chosen free =>
      (decoded ⟨free, selected (source := .assign ls) passes chosen⟩).elim)
    fun _ ls' r' passes => tail call _ ls' false r' sc st memo
      (cmp.assignTail ls e sc st ls' r' nonliteral ordinary passes)

/-- Both theorems fill the fields as they stand. -/
example (call : ∀ bound, OrdinaryCall C (measured C p) (ElabV3.weightedRank C p) bound)
    (cmp : Comparisons C p) (others : StatementFamilies C p) : StatementFamilies C p :=
  { others with tupleDecl := tupleDecl call cmp, tupleAssign := tupleAssign call cmp }

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementTupleClosed.tupleDecl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tupleDecl
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementTupleClosed.tupleAssign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tupleAssign

end Solidity.ElabKnotLaws.RankClosed.StatementTupleClosed
