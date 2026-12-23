import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.Reached

/-!
# Decreases of the Hoist arm at built-in calls

The routes of `HoistConditional.CallEntryBelow` whose generated syntax is bounded
by `BuiltinBounds`, at `ElabV3.weightedRank C p` with the call's own rank as
cutoff: the `#array` literal, byte literals and the four hashes. Each theorem
holds at every knot whose hoisted values `R` admits, hence at every knot for the
always-true `R`, and at every reader, state and memo.

This is part of the decrease premise of `hoist_cut_agreement` only. It defines
no `rankV3` and does not prove `Solidity.Goals.elabKernelTotal`; the dedicated
slice shapes, encodings, `abi.decode`, `EarlyBuiltinBelow` and `CallTailBelow`
stay premises of `callEntry_below`.
-/
namespace Solidity.ElabAgree.HoistBuiltinDecreases
open Semantics HoistConditional
variable {C : Contract} {R : RawExpr → RawExpr → Prop} {p : Potential}

/-- The weighted rank a route must stay below, with the call as cutoff. -/
abbrev Lower (C : Contract) (p : Potential) (e : RawExpr) (sc : ElabScope)
    (i : ElabV2.Call) (sc' : ElabScope) : Prop :=
  WellFoundedRelation.rel (ElabV3.weightedRank C p i sc')
    (ElabV3.weightedRank C p (.hoist e) sc)

/-- A potential decrease at the same scope is a decrease of the weighted rank. -/
theorem lower_hoist {e a : RawExpr} {sc : ElabScope} (h : p (.hoist a) sc < p (.hoist e) sc) :
    Lower C p e sc (.hoist a) sc := Prod.Lex.right _ h

/-- The same for a generated statement. -/
theorem lower_stmt {e : RawExpr} {s : RawStmt} {sc : ElabScope}
    (h : p (.stmt s) sc < p (.hoist e) sc) : Lower C p e sc (.stmt s) sc := Prod.Lex.right _ h

variable [FreshNames]

/-- Every site reached while a lower expression is hoisted stays below the call. -/
theorem hoist_reached (B : BuiltinBounds R p) {k : DecodeKnot C} (out : OutputsWithin R k)
    {e a : RawExpr} {sc : ElabScope} (low : p (.hoist a) sc < p (.hoist e) sc)
    (st : ECtx × Nat) (memo : CallMemo) (site : DecodeSite)
    (reached : DecodeReached k (fun K => (callBodyRec C K).hoist a) sc st memo site) :
    Lower C p e sc site.entry site.scope :=
  reached_of_agree (Lower C p e sc) (fun _ same => hoist_agree B out
    ⟨fun _ h => same _ sc (lower_hoist h), fun _ h => same _ sc (lower_stmt h)⟩ a low st memo)
    site reached

/-- **`#array`**: the allocation and the element writes. -/
theorem array_below (B : BuiltinBounds R p) (k : DecodeKnot C) (args : List RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ∀ T, inlineArrayTy C st.1 args = .ok T → ∀ s next store,
      HoistArrayStmtReached C k sc (inlineArrayBody T args (toString (Var.fresh "mv" st.2)))
        (st.1, st.2 + 1) memo s next store →
      Lower C p (.call "#array" args) sc (.stmt s) sc := fun _ _ _ _ _ h =>
  lower_stmt (B.statement _ _ _ (.array (hoistArrayStmtReached_mem C k sc _ _ _ _ _ _ h)))

/-- **Byte literals**: the allocation and the byte writes. -/
theorem bytesLiteral_below (B : BuiltinBounds R p) (k : DecodeKnot C) (f : String)
    (args : List RawExpr) (bs : List Nat) (literal : (RawExpr.call f args).bytesLit? = some bs)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    ∀ s next store, HoistArrayStmtReached C k sc
        (bytesLiteralBody bs (toString (Var.fresh "mv" st.2))) (st.1, st.2 + 1) memo s next store →
      Lower C p (.call f args) sc (.stmt s) sc := fun _ _ _ h =>
  lower_stmt (B.statement _ _ _
    (.bytes literal (hoistArrayStmtReached_mem C k sc _ _ _ _ _ _ h)))

/-- **Hashes**: `keccak256`, `sha256`, `ripemd160` and `ecrecover`, with the
memory capture of the hashed value and the declaration of the result. -/
theorem hash_below (B : BuiltinBounds R p) {k : DecodeKnot C} (out : OutputsWithin R k)
    (kind : HashKind) (args : List RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    HashEntryBelow (ElabV3.weightedRank C p)
      (ElabV3.weightedRank C p (.hoist (.call kind.toStr args)) sc) k kind args sc st memo := by
  unfold HashEntryBelow
  split
  · subst kind
    rintro a b c d rfl
    refine ⟨lower_hoist (B.request _ _ _ (.ecrecover _)), fun v st' m' run _ => ?_,
      fun _ _ _ _ _ _ _ _ => lower_stmt (B.statement _ _ _ (.hashWord .ecrecover _ _ _ _ _))⟩
    refine lower_stmt (B.statement _ _ _ (.recoverBytes _ (out _ sc v ⟨st, memo, st', m', ?_⟩)))
    rw [structural_entry]; exact run
  · rintro a rfl
    exact ⟨fun site h => hoist_reached B out (B.request _ _ _ (.operand (by simp [operands])))
        st memo site h,
      fun v st' m' run _ => lower_stmt (B.statement _ _ _
        (.hashBytes kind _ (out a sc v ⟨st, memo, st', m', run⟩))),
      fun _ _ _ _ _ _ _ _ => lower_stmt (B.statement _ _ _ (.hashWord kind _ _ _ _ _))⟩

/-- The routes of `GenericCallBelow` left to later parts of the step. -/
def GenericOpen (C : Contract) (p : Potential) (k : DecodeKnot C) (f : String)
    (args : List RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) : Prop :=
  Conversion.dedicated f args = false → (RawExpr.call f args).bytesLit? = none →
    (sc.funs.all (·.1 != f) = true → HashKind.ofName? f = none) →
    GenericCallBelow (ElabV3.weightedRank C p)
      (ElabV3.weightedRank C p (.hoist (.call f args)) sc) k f args sc st memo

/-- **The call entry**, from the bounds and the decreases of the open routes. -/
theorem callEntry_below (B : BuiltinBounds R p) {k : DecodeKnot C} (out : OutputsWithin R k)
    (f : String) (args : List RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (slices : f ≠ "#array" → Conversion.dedicated f args = true → SliceEntryBelow
      (ElabV3.weightedRank C p)
      (ElabV3.weightedRank C p (.hoist (.call f args)) sc) k f args sc st memo)
    (rest : GenericOpen C p k f args sc st memo) :
    CallEntryBelow (ElabV3.weightedRank C p)
      (ElabV3.weightedRank C p (.hoist (.call f args)) sc) k f args sc st memo := by
  unfold CallEntryBelow
  split
  · subst f; exact array_below B k args sc st memo
  split
  · exact slices ‹_› ‹_›
  split
  · exact bytesLiteral_below B k f args _ ‹_› sc st memo
  by_cases h : sc.funs.all (·.1 != f) = true ∧ ∃ kind, HashKind.ofName? f = some kind
  · obtain ⟨builtin, kind, h⟩ := h
    have name : f = kind.toStr := by
      unfold HashKind.ofName? at h
      split at h <;> cases h <;> rfl
    subst name
    have early : (kind.toStr.startsWith "#bytesPrefix" || kind.toStr == "erc7201") = false := by
      have : kind.toStr.startsWith "#bytesPrefix" = false :=
        prefix_first_ne_export _ _ (by decide) (by cases kind <;> decide)
      rw [this]; cases kind <;> decide
    unfold GenericCallBelow
    rw [if_pos builtin, early, if_neg Bool.false_ne_true, h]
    exact hash_below B out kind args sc st memo
  · exact rest (Bool.eq_false_iff.mpr ‹_›) ‹_› fun b =>
      Option.eq_none_iff_forall_ne_some.mpr fun k s => h ⟨b, k, s⟩

end Solidity.ElabAgree.HoistBuiltinDecreases
