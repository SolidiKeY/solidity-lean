import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementCasesV2

/-! The reached builtin `abi.decode` branches of tuple declarations and
assignments. Each theorem takes a comparison for the statements generated
after `orderNamed` and `fnPure`, at the reader used by the production list. -/
namespace Solidity.ElabKnotLaws.RankClosed.StatementAbiDecodeTuples
open Semantics ElabV2 ElabAgree StmtTraceExistence ElabControlProof
open ElabAgree.StmtArmConditional (StmtSelectedDecreasesAt)
open ElabAgree.StmtDecreases

private def captureData (x : String) (d : RawExpr) : List RawStmt :=
  if d.isSliceView then [] else [.declMemory (.named "bytes") x (some d)]

/-- The declarations passed to production's statement-list elaborator. -/
def decodeDecls (C : Contract) (x : String) (vs : List (Option (RawTy × String)))
    (d : RawExpr) (ts : List RawExpr) : List RawStmt :=
  let one := (abiDecodeHeads C x ts (if d.isSliceView then d else .name x)).2
  captureData x d ++ vs.zipIdx.filterMap fun (v, i) => v.map fun (T, y) =>
    match T with
    | .named t =>
      if dynBytesTy t || (C.structName? t).isSome then .declMemory T y (some (one i))
      else .decl T y (some (one i))
    | _ => .declMemory T y (some (one i))

/-- The optional data capture followed by assignments to the rewritten targets. -/
def decodeAssigns (C : Contract) (x : String) (ls : List (Option RawExpr))
    (d : RawExpr) (ts : List RawExpr) : List RawStmt :=
  let one := (abiDecodeHeads C x ts (if d.isSliceView then d else .name x)).2
  captureData x d ++ ls.zipIdx.filterMap fun (l, i) => l.map fun l => .assign l (one i)

private theorem mapTupleAssign {ls : List (Option RawExpr)} {r : RawExpr}
    {f : RawExpr → Except String RawExpr} {s : RawStmt}
    (h : (RawStmt.tupleAssign ls r).mapExprsM f = .ok s) :
    ∃ ls' r', s = .tupleAssign ls' r' ∧ f r = .ok r' := by
  obtain ⟨_, _, tail⟩ := bind_ok h
  obtain ⟨_, rhs, eq⟩ := bind_ok tail
  cases eq
  exact ⟨_, _, rfl, rhs⟩

variable [FreshNames] {C : Contract} {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))] {p : Call → ElabScope → α}

private theorem decodeList_below (whole : RawStmt) (pre parts : List RawStmt) (sc st memo)
    (low : ∀ s ∈ pre ++ parts, WellFoundedRelation.rel (p (.stmt s) sc) (p (.stmt whole) sc)) :
    Below C (knotWith (ElabV3.weightedRank C p) C) (Under C p whole sc)
      (fun K => do
        let rest ← pure parts
        let result ← elabStmtsPWith C (fun s => K (.stmt s)) (pre ++ rest)
        pure result) sc st memo :=
  .start _ _ (.bind (stmts_below _ sc _ _ fun s mem _ _ => Prod.Lex.right _ (low s mem))
    fun _ _ _ _ => .const _ _ _ _)

/-- A tuple declaration reaching builtin decoding decreases when each emitted
statement decreases at the tuple's reader. A length mismatch is refused. -/
theorem tupleDecl (vs : List (Option (RawTy × String))) (r : RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (noSlice : ∀ view rest, r ≠ .call "#sliceDecode" (view :: rest))
    (free : sc.funs.all (·.1 != "abi.decode") = true)
    (decode : ∀ r₁ r₂, r.orderNamed sc.funs = .ok r₁ → fnPure C st.1 r₁ = .ok r₂ →
      ∃ d ts, r₂ = .call "abi.decode" [d, .tuple ts])
    (low : ∀ Γ r₁ d ts, r.orderNamed sc.funs = .ok r₁ →
      fnPure C Γ r₁ = .ok (.call "abi.decode" [d, .tuple ts]) →
      vs.length = ts.length → ∀ x, ∀ s ∈ decodeDecls C x vs d ts,
        WellFoundedRelation.rel (p (.stmt s) sc) (p (.stmt (.tupleDecl vs r)) sc)) :
    StmtSelectedDecreasesAt C p (.tupleDecl vs r) sc st memo := by
  have early : slicedDecode? (.tupleDecl vs r) = none := by
    unfold slicedDecode?
    split <;> simp_all
  refine Below.transfer (fun K => elabStmtPClosedWith_fallback _ _ _ _ (by simp) early _ _) ?_
  unfold elabStmtPWith
  refine Below.known rfl ?_
  split
  · cases ‹RawStmt.tupleDecl _ _ = RawStmt.tupleAssign _ _›
  · cases ‹RawStmt.tupleDecl _ _ = RawStmt.tupleDecl _ _›; cases early
  repeat refine Below.known rfl ?_
  recorded_pass first
  obtain ⟨r₁, one, eq⟩ := bind_ok first
  cases eq
  repeat refine Below.known rfl ?_
  recorded_pass second
  obtain ⟨r₂, two, eq⟩ := bind_ok second
  cases eq
  obtain ⟨d, ts, rfl⟩ := decode _ _ one two
  have drops := low _ _ _ _ one two
  refine Below.bind (.const _ _ _ _) (fun _ _ _ run => ?_)
  cases run
  refine Below.ite (fun _ => ?_) (fun no => absurd free no)
  refine Below.bind (.const _ _ _ _) (fun x _ _ _ => ?_)
  repeat refine Below.known rfl ?_
  dsimp only
  refine Below.ite (fun same => .known rfl ?_) (fun _ => .refused _ _ _ _ _)
  exact decodeList_below _ _ _ sc _ _ (drops (by simpa using same) (toString x))

/-- A tuple assignment reaching builtin decoding decreases when each emitted
statement decreases at the tuple's reader, using the targets after both passes. -/
theorem tupleAssign (ls : List (Option RawExpr)) (r : RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (noSlice : ∀ view rest, r ≠ .call "#sliceDecode" (view :: rest))
    (free : sc.funs.all (·.1 != "abi.decode") = true)
    (decode : ∀ r₁ r₂, r.orderNamed sc.funs = .ok r₁ → fnPure C st.1 r₁ = .ok r₂ →
      ∃ d ts, r₂ = .call "abi.decode" [d, .tuple ts])
    (low : ∀ Γ r₁ ls₁ ls₂ d ts,
      (RawStmt.tupleAssign ls r).mapExprsM (·.orderNamed sc.funs) = .ok (.tupleAssign ls₁ r₁) →
      (RawStmt.tupleAssign ls₁ r₁).mapExprsM (fnPure C Γ) =
        .ok (.tupleAssign ls₂ (.call "abi.decode" [d, .tuple ts])) →
      ls₂.length = ts.length → ∀ x, ∀ s ∈ decodeAssigns C x ls₂ d ts,
        WellFoundedRelation.rel (p (.stmt s) sc) (p (.stmt (.tupleAssign ls r)) sc)) :
    StmtSelectedDecreasesAt C p (.tupleAssign ls r) sc st memo := by
  have early : slicedDecode? (.tupleAssign ls r) = none := by
    unfold slicedDecode?
    split <;> simp_all
  refine Below.transfer (fun K => elabStmtPClosedWith_fallback _ _ _ _ (by simp) early _ _) ?_
  unfold elabStmtPWith
  refine Below.known rfl ?_
  split
  · cases ‹RawStmt.tupleAssign _ _ = RawStmt.tupleAssign _ _›; cases early
  · cases ‹RawStmt.tupleAssign _ _ = RawStmt.tupleDecl _ _›
  repeat refine Below.known rfl ?_
  recorded_pass first
  obtain ⟨ls₁, r₁, rfl, one⟩ := mapTupleAssign first
  repeat refine Below.known rfl ?_
  recorded_pass second
  obtain ⟨ls₂, r₂, rfl, two⟩ := mapTupleAssign second
  obtain ⟨d, ts, rfl⟩ := decode _ _ one two
  have drops := low _ _ _ _ _ _ first second
  refine Below.bind (.const _ _ _ _) (fun _ _ _ run => ?_)
  cases run
  refine Below.ite (fun _ => ?_) (fun no => absurd free no)
  refine Below.bind (.const _ _ _ _) (fun x _ _ _ => ?_)
  repeat refine Below.known rfl ?_
  dsimp only
  refine Below.ite (fun same => .known rfl ?_) (fun _ => .refused _ _ _ _ _)
  exact decodeList_below _ _ _ sc _ _ (drops (by simpa using same) (toString x))

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementAbiDecodeTuples.tupleDecl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tupleDecl

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementAbiDecodeTuples.tupleAssign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms tupleAssign

end Solidity.ElabKnotLaws.RankClosed.StatementAbiDecodeTuples
