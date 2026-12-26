import Solidity.Correctness.Elab.KnotStable.StmtDecreases.TupleAssign

/-! `(T x, U y) = abi.decode(d, (T, U));` and `(l, m) = abi.decode(d, (T, U));`: production
reads the data once into a fresh name, then declares or assigns each component from its word
of the head. The slice form `abi.decode(b[i:j], …)` is treated in `Slice`. -/
namespace Solidity.ElabAgree.StmtDecreases
open Semantics ElabV2 StmtTraceExistence ElabControlProof

variable {C : Contract} [FreshNames] {sc : ElabScope} {p : Call → ElabScope → Nat}

/-- The data read once, unless it is a slice view, which each component reads in place. -/
def decodeData (x : String) (d : RawExpr) : List RawStmt :=
  if d.isSliceView then [] else [.declMemory (.named "bytes") x (some d)]

/-- Component `i` of the head of `ts`. -/
def decodeAt (C : Contract) (x : String) (d : RawExpr) (ts : List RawExpr) (i : Nat) : RawExpr :=
  (abiDecodeHeads C x ts (if d.isSliceView then d else .name x)).2 i

/-- The declaration of one component. -/
def decodeDecl (C : Contract) (T : RawTy) (y : String) (e : RawExpr) : RawStmt :=
  match T with
  | .named t => if dynBytesTy t || (C.structName? t).isSome then .declMemory T y (some e) else .decl T y (some e)
  | _ => .declMemory T y (some e)

/-- What a tuple declared from `abi.decode(d, ts)` is elaborated to. -/
def decodeDecls (C : Contract) (x : String) (vs : List (Option (RawTy × String))) (d : RawExpr)
    (ts : List RawExpr) : List RawStmt :=
  decodeData x d ++ vs.zipIdx.filterMap fun (v, i) => v.map fun (T, y) => decodeDecl C T y (decodeAt C x d ts i)

/-- What a tuple assigned from `abi.decode(d, ts)` is elaborated to. -/
def decodeAssigns (C : Contract) (x : String) (ls : List (Option RawExpr)) (d : RawExpr)
    (ts : List RawExpr) : List RawStmt :=
  decodeData x d ++ ls.zipIdx.filterMap fun (l, i) => l.map fun l => .assign l (decodeAt C x d ts i)

/-- The production stage of that statement, below any statement `whole` that pays for it. -/
theorem tupleDecodeAssign_stage (whole : RawStmt) (ls : List (Option RawExpr)) (r : RawExpr) (st memo)
    (slice : slicedDecode? (.tupleAssign ls r) = none) (free : sc.funs.all (·.1 != "abi.decode") = true)
    (decode : ∀ r₁ r₂, r.orderNamed sc.funs = .ok r₁ → fnPure C st.1 r₁ = .ok r₂ → ∃ d ts, r₂ = .call "abi.decode" [d, .tuple ts])
    (low : ∀ Γ r₁ ls₁ ls₂ d ts, (RawStmt.tupleAssign ls r).mapExprsM (·.orderNamed sc.funs) = .ok (.tupleAssign ls₁ r₁) →
      (RawStmt.tupleAssign ls₁ r₁).mapExprsM (fnPure C Γ) = .ok (.tupleAssign ls₂ (.call "abi.decode" [d, .tuple ts])) →
      ls₂.length = ts.length → ∀ x, ∀ s ∈ decodeAssigns C x ls₂ d ts, p (.stmt s) sc < p (.stmt whole) sc) :
    Below C (knotWith (ElabV3.weightedRank C p) C) (Under C p whole sc)
      (fun K => elabStmtPWith C (callBodyRec C K) (.tupleAssign ls r)) sc st memo := by
  unfold elabStmtPWith
  refine Below.known rfl ?_
  split
  · cases ‹RawStmt.tupleAssign _ _ = RawStmt.tupleAssign _ _›; cases slice
  · cases ‹RawStmt.tupleAssign _ _ = RawStmt.tupleDecl _ _›
  repeat refine Below.known rfl ?_
  refine Below.bind (Below.const _ _ _ _) fun s₁ _ _ run => ?_
  obtain ⟨first, same⟩ := lift_ok run; cases same; clear run
  obtain ⟨ls₁, r₁, rfl, one⟩ := map_tuple first
  repeat refine Below.known rfl ?_
  refine Below.bind (Below.const _ _ _ _) fun s₂ _ _ run => ?_
  obtain ⟨second, same⟩ := lift_ok run; cases same; clear run
  obtain ⟨ls₂, r₂, rfl, two⟩ := map_tuple second
  obtain ⟨d, ts, rfl⟩ := decode _ _ one two
  have low := low _ _ _ _ _ _ first second
  refine .bind (.const _ _ _ _) fun _ _ _ here => ?_
  cases here
  refine .ite (fun _ => ?_) fun no => absurd free no
  refine .bind (.const _ _ _ _) fun x _ _ _ => ?_
  repeat refine Below.known rfl ?_
  dsimp only
  refine .ite (fun same => .known rfl ?_) fun _ => .refused _ _ _ _ _
  exact .start _ _ (.bind (stmts_below _ sc _ _ fun s m _ _ => Prod.Lex.right _ (low (by simpa using same) _ s m)) fun _ _ _ _ => .const _ _ _ _)

/-- **`(l, m) = abi.decode(d, (T, U));`**: the data's declaration and one assignment per
component, at the name production chose for the data. -/
theorem anyTupleDecodeAssign (ls : List (Option RawExpr)) (r : RawExpr) (st memo)
    (slice : slicedDecode? (.tupleAssign ls r) = none) (free : sc.funs.all (·.1 != "abi.decode") = true)
    (decode : ∀ r₁ r₂, r.orderNamed sc.funs = .ok r₁ → fnPure C st.1 r₁ = .ok r₂ → ∃ d ts, r₂ = .call "abi.decode" [d, .tuple ts])
    (low : ∀ Γ r₁ ls₁ ls₂ d ts, (RawStmt.tupleAssign ls r).mapExprsM (·.orderNamed sc.funs) = .ok (.tupleAssign ls₁ r₁) →
      (RawStmt.tupleAssign ls₁ r₁).mapExprsM (fnPure C Γ) = .ok (.tupleAssign ls₂ (.call "abi.decode" [d, .tuple ts])) →
      ls₂.length = ts.length → ∀ x, ∀ s ∈ decodeAssigns C x ls₂ d ts, p (.stmt s) sc < p (.stmt (.tupleAssign ls r)) sc) :
    StmtArmConditional.StmtSelectedDecreasesAt C p (.tupleAssign ls r) sc st memo :=
  Below.transfer (fun K => elabStmtPClosedWith_fallback _ _ _ _ (by simp) slice _ _)
    (tupleDecodeAssign_stage _ ls r st memo slice free decode low)

/-- The production stage of that statement, below any statement `whole` that pays for it. -/
theorem tupleDecodeDecl_stage (whole : RawStmt) (vs : List (Option (RawTy × String))) (r : RawExpr) (st memo)
    (slice : slicedDecode? (.tupleDecl vs r) = none) (free : sc.funs.all (·.1 != "abi.decode") = true)
    (decode : ∀ r₁ r₂, r.orderNamed sc.funs = .ok r₁ → fnPure C st.1 r₁ = .ok r₂ → ∃ d ts, r₂ = .call "abi.decode" [d, .tuple ts])
    (low : ∀ Γ r₁ d ts, r.orderNamed sc.funs = .ok r₁ → fnPure C Γ r₁ = .ok (.call "abi.decode" [d, .tuple ts]) →
      vs.length = ts.length → ∀ x, ∀ s ∈ decodeDecls C x vs d ts, p (.stmt s) sc < p (.stmt whole) sc) :
    Below C (knotWith (ElabV3.weightedRank C p) C) (Under C p whole sc)
      (fun K => elabStmtPWith C (callBodyRec C K) (.tupleDecl vs r)) sc st memo := by
  unfold elabStmtPWith
  refine Below.known rfl ?_
  split
  · cases ‹RawStmt.tupleDecl _ _ = RawStmt.tupleAssign _ _›
  · cases ‹RawStmt.tupleDecl _ _ = RawStmt.tupleDecl _ _›; cases slice
  repeat refine Below.known rfl ?_
  refine Below.bind (Below.const _ _ _ _) fun _ _ _ run => ?_
  obtain ⟨first, same⟩ := lift_ok run; cases same; clear run
  obtain ⟨r₁, one, eq⟩ := bind_ok first; cases eq
  repeat refine Below.known rfl ?_
  refine Below.bind (Below.const _ _ _ _) fun _ _ _ run => ?_
  obtain ⟨second, same⟩ := lift_ok run; cases same; clear run
  obtain ⟨r₂, two, eq⟩ := bind_ok second; cases eq
  obtain ⟨d, ts, rfl⟩ := decode _ _ one two
  have low := low _ _ _ _ one two
  refine .bind (.const _ _ _ _) fun _ _ _ here => ?_
  cases here
  refine .ite (fun _ => ?_) fun no => absurd free no
  refine .bind (.const _ _ _ _) fun x _ _ _ => ?_
  repeat refine Below.known rfl ?_
  dsimp only
  refine .ite (fun same => .known rfl ?_) fun _ => .refused _ _ _ _ _
  exact .start _ _ (.bind (stmts_below _ sc _ _ fun s m _ _ => Prod.Lex.right _ (low (by simpa using same) _ s m)) fun _ _ _ _ => .const _ _ _ _)

/-- **`(T x, U y) = abi.decode(d, (T, U));`**: the data's declaration and one declaration per
component. -/
theorem anyTupleDecodeDecl (vs : List (Option (RawTy × String))) (r : RawExpr) (st memo)
    (slice : slicedDecode? (.tupleDecl vs r) = none) (free : sc.funs.all (·.1 != "abi.decode") = true)
    (decode : ∀ r₁ r₂, r.orderNamed sc.funs = .ok r₁ → fnPure C st.1 r₁ = .ok r₂ → ∃ d ts, r₂ = .call "abi.decode" [d, .tuple ts])
    (low : ∀ Γ r₁ d ts, r.orderNamed sc.funs = .ok r₁ → fnPure C Γ r₁ = .ok (.call "abi.decode" [d, .tuple ts]) →
      vs.length = ts.length → ∀ x, ∀ s ∈ decodeDecls C x vs d ts, p (.stmt s) sc < p (.stmt (.tupleDecl vs r)) sc) :
    StmtArmConditional.StmtSelectedDecreasesAt C p (.tupleDecl vs r) sc st memo :=
  Below.transfer (fun K => elabStmtPClosedWith_fallback _ _ _ _ (by simp) slice _ _)
    (tupleDecodeDecl_stage _ vs r st memo slice free decode low)

end Solidity.ElabAgree.StmtDecreases
