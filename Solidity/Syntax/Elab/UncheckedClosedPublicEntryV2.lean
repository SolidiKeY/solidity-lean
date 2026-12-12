import Solidity.Correctness.Elab.ModifiedCallbackFunctionalV2

/-!
# PN3 public entry at a closed triple

The upper module of the additive public entry. Everything here is stated for a
recursive triple `k` with `Closed C k` (`step C k = k`), where every level of
branch, scope, statement-list, call and panic callback is the guarded v2
functional. No closed triple is constructed or imported yet: these are the
equations the published closure will be instantiated at, not a public entry on
their own, and not a certificate for `elabKernelTotal`.

`closed_iff_knot` and `Closed.of_knot` reduce the hypothesis to a fixed point of
the indexed functional `modifiedKnotF`; they do not supply one.
-/
namespace Solidity.UncheckedClosedPublicEntryV2

open UncheckedPublicEntryV2 UncheckedNegationProducerV2

variable [FreshNames]

/-- The recursive triple is a fixed point of the three-entry functional. -/
def Closed (C : Contract) (k : Callbacks C) : Prop := step C k = k

/-- `depth` nested `unchecked { … }` blocks around one statement. -/
def nest : Nat → RawStmt → RawStmt
  | 0, s => s
  | depth+1, s => .unchecked [nest depth s]

/-- `depth` nested unchecked branch scopes around one action. -/
def scopes {α : Type} : Nat → ElabM α → ElabM α
  | 0, x => x
  | depth+1, x => uncheckedScope (scopes depth x)

variable {C : Contract} {k : Callbacks C}

/-- The statement entry is the guarded functional over the triple itself. -/
theorem Closed.statement (h : Closed C k) : k.statement = statementWith C k :=
  (congrArg Callbacks.statement h).symm

/-- The call-return entry is the frozen arm over the triple's own record. -/
theorem Closed.callRet (h : Closed C k) : k.callRet = fun f args res w t c rn sf =>
    elabCallRetWith C (callbacks C k) f args res w t c rn sf :=
  (congrArg Callbacks.callRet h).symm

/-- The call-expansion entry is the frozen arm over the triple's own record. -/
theorem Closed.hoistCall (h : Closed C k) : k.hoistCall = hoistWith C (callbacks C k) :=
  (congrArg Callbacks.hoistCall h).symm

/-- The closed self callback: the statement entry is the guarded endpoint over
the record whose direct self callback is that same entry. -/
theorem Closed.closed_self (h : Closed C k) :
    k.statement = statementRaw C {callbacks C k with elabStmtP := k.statement} := by
  have closed := statementWith_closed_self C k
  rw [← h.statement] at closed
  exact closed

/-- The lower module's public names are the triple's own entries. -/
theorem Closed.public (h : Closed C k) :
    UncheckedPublicEntryV2.statement C k = k.statement ∧
    record C k = callbacks C k ∧ scope C k = (callbacks C k).elabScope := by
  have names := installed C k h
  refine ⟨names.2.1, names.2.2, ?_⟩
  funext Γ ss
  exact congrArg (fun rc : ElabRec C => rc.elabScope Γ ss) names.2.2

/-- The panic producer of the record calls back into the frozen call-return
arm over the same record, and its lists and scopes run the statement entry. -/
theorem Closed.panic (h : Closed C k) :
    let pr := panicProducerWithCallbacks C k.statement k.callRet
    @PanicProducerRec.elabCallRet C pr = (fun f args res w t c rn sf =>
      elabCallRetWith C (callbacks C k) f args res w t c rn sf) ∧
    pr.elabStmtsP = elabStmtsPWith C k.statement ∧
    pr.elabScope = elabScopeWith C (elabBranchWith C k.statement) :=
  ⟨h.callRet, rfl, rfl⟩

/-- Checked mode keeps every whole frozen closed statement action. -/
theorem Closed.checked (h : Closed C k) (s : RawStmt) (sc : ElabScope) (Γ : ECtx)
    (n : Nat) (memo : CallMemo) (checked : sc.unchecked = false) :
    k.statement s sc (Γ,n) memo = elabStmtPClosedWith C (callbacks C k) s sc (Γ,n) memo := by
  rw [h.statement]
  exact statementWith_checked C k s sc Γ n memo checked

/-- Every explicit `unchecked { … }`: preprocessing first, then the list over
the same statement entry with `unchecked := true` and `top := false`, the
caller's context restored, the final counter and the memo kept. -/
theorem Closed.unchecked (h : Closed C k) (ss : List RawStmt)
    (sc : ElabScope) (Γ : ECtx) (n : Nat) (memo : CallMemo) :
    k.statement (.unchecked ss) sc (Γ,n) memo = (do
      let prepared ← uncheckStmts ss
      let ((out, finalState), finalMemo) ←
        elabStmtsPWith C k.statement prepared
          { sc with unchecked := true, top := false } (Γ,n) memo
      pure ((out, (Γ, finalState.2)), finalMemo)) := by
  have run := statement_unchecked C k ss sc Γ n memo
  rw [h.public.1, ← h.statement] at run
  exact run

/-- An explicit unchecked signed negation at the statement entry is the
published raw producer under the branch scope, for an arbitrary record `rc`. -/
theorem Closed.negation (h : Closed C k) (rc : ElabRec C) (Γ : ECtx)
    (d a : String) (m n counter : Nat) (rd ra : List (String × Nat))
    (sc : ElabScope) (memo : CallMemo)
    (hd : Semantics.lookupBy d Γ = some (.val .int m rd))
    (ha : Semantics.lookupBy a Γ = some (.val .int n ra)) :
    k.statement (.unchecked [.assign (.name d) (.unop .neg (.name a))]) sc (Γ,counter) memo =
      uncheckedScope (produceRaw C rc n d a) sc (Γ,counter) memo := by
  rw [← h.public.1]
  exact statement_unchecked_negation C k rc Γ d a m n counter rd ra sc memo hd ha

/-- Preprocessing leaves a nested unchecked negation as written. -/
theorem uncheck_nest (d a : String) (depth : Nat) :
    uncheckStmts [nest depth (.assign (.name d) (.unop .neg (.name a)))] =
      .ok [nest depth (.assign (.name d) (.unop .neg (.name a)))] := by
  induction depth with
  | zero =>
    simp only [nest, uncheckStmts, RawStmt.mapExprsM, RawExpr.uncheck,
      RawExpr.mapM, RawExpr.fuel, RawExpr.mapMSlack]
    rw [show 4294967296 + (1 + strFuel d) = (4294967296 + strFuel d) + 1 by omega,
      show 4294967296 + (2 + (1 + strFuel a)) =
        ((4294967296 + strFuel a) + 1) + 1 + 1 by omega]
    simp [RawExpr.mapMFuel, RawExpr.foldConst, RawExpr.constRat?]
    rfl
  | succ depth ih =>
    simp only [nest, uncheckStmts, ih]
    rfl

/-- **Recursive receipt.** At every nesting depth the statement entry reaches
the published producer through its own callback: each level preprocesses, runs
the branch in unchecked mode with `top := false`, restores the caller's context
and keeps the final counter and memo. -/
theorem Closed.nested (h : Closed C k) (rc : ElabRec C) (Γ : ECtx)
    (d a : String) (m n counter : Nat) (rd ra : List (String × Nat)) (memo : CallMemo)
    (hd : Semantics.lookupBy d Γ = some (.val .int m rd))
    (ha : Semantics.lookupBy a Γ = some (.val .int n ra)) (depth : Nat) (sc : ElabScope) :
    k.statement (nest (depth+1) (.assign (.name d) (.unop .neg (.name a))))
      sc (Γ,counter) memo =
    scopes (depth+1) (produceRaw C rc n d a) sc (Γ,counter) memo := by
  induction depth generalizing sc with
  | zero => exact h.negation rc Γ d a m n counter rd ra sc memo hd ha
  | succ depth ih =>
    have single (s : RawStmt) : elabStmtsPWith C k.statement [s] = k.statement s := by
      simp [elabStmtsPWith]
    rw [nest, h.unchecked, uncheck_nest, scopes, uncheckedScope_run]
    simp only [bind, Except.bind]
    rw [single, ih]

/-- **Placement receipt.** The record's scope places the unchecked negation by
the actual `SProg.chain`, restoring the caller's context. -/
theorem Closed.placed (h : Closed C k) (rc : ElabRec C) (Γ : ECtx)
    (d a : String) (m n counter : Nat) (rd ra : List (String × Nat))
    (sc : ElabScope) (memo : CallMemo)
    (hd : Semantics.lookupBy d Γ = some (.val .int m rd))
    (ha : Semantics.lookupBy a Γ = some (.val .int n ra)) :
    (callbacks C k).elabScope Γ.toNCtx
      [.unchecked [.assign (.name d) (.unop .neg (.name a))]] sc (Γ,counter) memo = (do
      let ((program, st), mm) ← placedRaw C rc n d a
        {sc with unchecked := true, top := false} Γ counter memo
      pure ((program, (Γ,st.2)),mm)) := by
  rw [← h.public.2.2]
  exact scope_unchecked_negation C k rc Γ d a m n counter rd ra sc memo hd ha

/-! ## The indexed knot -/

open ModifiedCallbackClosureV2 in
/-- A triple is closed exactly when its indexed form is a fixed point of the
modified three-entry functional. -/
theorem closed_iff_knot (C : Contract) (k : Callbacks C) :
    Closed C k ↔ modifiedKnotF C (toKnot C k) = toKnot C k := by
  constructor
  · intro h
    rw [← step_correspondence, h]
  · intro h
    have back := congrArg (fromKnot C) ((step_correspondence C k).trans h)
    rwa [fromKnot_toKnot, fromKnot_toKnot] at back

open ModifiedCallbackClosureV2 in
/-- Any fixed point of the indexed functional, read back as a public triple, is
closed; every receipt of this module then holds at it. -/
theorem Closed.of_knot (C : Contract)
    (K : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) (fixed : modifiedKnotF C K = K) :
    Closed C (fromKnot C K) := by
  rw [closed_iff_knot, toKnot_fromKnot]
  exact fixed

end Solidity.UncheckedClosedPublicEntryV2
