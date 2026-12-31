import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.BoundsV2

/-!
# Reached sites in an arbitrary well-founded order

`hoist_agreeV2` confines the structural hoister below a call in any transitive order:
the lower requests are closed under its steps (`hoist_agree_closed`), and only
`MemberRequest` is asked for. Arrays, byte literals and hashes follow as in version 1.
The hoisted outputs of the knot must lie in `R` (`OutputsWithin`), a separate premise
that is trivial only where `R` is always true. This defines no `rankV3` and does not
prove `Solidity.Goals.elabKernelTotal`.
-/
namespace Solidity.ElabAgree.HoistBuiltinDecreases
open Semantics HoistConditional

variable {C : Contract} {R : RawExpr → RawExpr → Prop}
  {α : Type} [WellFoundedRelation α] {p : ElabV2.Call → ElabScope → α} [FreshNames]

/-- Knots alike below the call `e₀` run alike on a lower expression. -/
theorem hoist_agreeV2 (trans : Transitive α)
    (B : BuiltinBoundsV2 (MemberRequest C) (Generated R) p) {k K : DecodeKnot C}
    (out : OutputsWithin R k) {e₀ e : RawExpr} {sc : ElabScope}
    (low : WellFoundedRelation.rel (p (.hoist e) sc) (p (.hoist e₀) sc))
    (same : ∀ i sc', LowerV2 C p e₀ sc i sc' → ∀ st m, k i sc' st m = K i sc' st m) :
    Agree sc ((callBodyRec C k).hoist e) ((callBodyRec C K).hoist e) :=
  hoist_agree_closed (Low := fun i => WellFoundedRelation.rel (p i sc) (p (.hoist e₀) sc))
    { operand := fun _ _ low _ ha => trans (B.request sc _ _ (.operand ha)) low
      named := fun f ns args low => trans (B.request sc _ _ (.named f ns args)) low
      statement := fun _ _ low _ hs => trans (B.statement sc _ _ hs) low }
    out (fun _ _ h => same _ _ (lowerV2_hoist h)) (fun _ h => same _ _ (lowerV2_stmt h)) e low

/-- Every site reached while a lower expression is hoisted stays below the call. -/
theorem hoist_reachedV2 (trans : Transitive α)
    (B : BuiltinBoundsV2 (MemberRequest C) (Generated R) p) {k : DecodeKnot C}
    (out : OutputsWithin R k)
    {e a : RawExpr} {sc : ElabScope}
    (low : WellFoundedRelation.rel (p (.hoist a) sc) (p (.hoist e) sc))
    (st : ECtx × Nat) (memo : CallMemo) (site : DecodeSite)
    (reached : DecodeReached k (fun K => (callBodyRec C K).hoist a) sc st memo site) :
    LowerV2 C p e sc site.entry site.scope :=
  reached_of_agree (LowerV2 C p e sc) (fun _ same => hoist_agreeV2 trans B out low same st memo)
    site reached

/-- `array_below` in any order. -/
theorem array_belowV2 (B : BuiltinBoundsV2 (MemberRequest C) (Generated R) p)
    (k : DecodeKnot C) (args : List RawExpr) (sc : ElabScope) (st : ECtx × Nat)
    (memo : CallMemo) :
    ∀ T, inlineArrayTy C st.1 args = .ok T → ∀ s next store,
      HoistArrayStmtReached C k sc (inlineArrayBody T args (toString (Var.fresh "mv" st.2)))
        (st.1, st.2 + 1) memo s next store →
      LowerV2 C p (.call "#array" args) sc (.stmt s) sc := fun _ _ _ _ _ h =>
  lowerV2_stmt (B.statement _ _ _ (.array (hoistArrayStmtReached_mem C k sc _ _ _ _ _ _ h)))

/-- `bytesLiteral_below` in any order. -/
theorem bytesLiteral_belowV2 (B : BuiltinBoundsV2 (MemberRequest C) (Generated R) p)
    (k : DecodeKnot C) (f : String) (args : List RawExpr) (bs : List Nat)
    (literal : (RawExpr.call f args).bytesLit? = some bs) (sc : ElabScope) (st : ECtx × Nat)
    (memo : CallMemo) :
    ∀ s next store, HoistArrayStmtReached C k sc
        (bytesLiteralBody bs (toString (Var.fresh "mv" st.2))) (st.1, st.2 + 1) memo s next store →
      LowerV2 C p (.call f args) sc (.stmt s) sc := fun _ _ _ h =>
  lowerV2_stmt (B.statement _ _ _
    (.bytes literal (hoistArrayStmtReached_mem C k sc _ _ _ _ _ _ h)))

/-- `hash_below` in any order. -/
theorem hash_belowV2 (trans : Transitive α)
    (B : BuiltinBoundsV2 (MemberRequest C) (Generated R) p) {k : DecodeKnot C}
    (out : OutputsWithin R k) (kind : HashKind) (args : List RawExpr) (sc : ElabScope)
    (st : ECtx × Nat) (memo : CallMemo) :
    HashEntryBelow (ElabV3.weightedRank C p)
      (ElabV3.weightedRank C p (.hoist (.call kind.toStr args)) sc) k kind args sc st memo := by
  unfold HashEntryBelow
  split
  · subst kind
    rintro a b c d rfl
    refine ⟨lowerV2_hoist (B.request _ _ _ (.ecrecover _)), fun v st' m' run _ => ?_,
      fun _ _ _ _ _ _ _ _ => lowerV2_stmt (B.statement _ _ _ (.hashWord .ecrecover _ _ _ _ _))⟩
    refine lowerV2_stmt (B.statement _ _ _ (.recoverBytes _ (out _ sc v ⟨st, memo, st', m', ?_⟩)))
    rw [structural_entry]; exact run
  · rintro a rfl
    exact ⟨fun site h => hoist_reachedV2 trans B out
        (B.request _ _ _ (.operand (by simp [operands]))) st memo site h,
      fun v st' m' run _ => lowerV2_stmt (B.statement _ _ _
        (.hashBytes kind _ (out a sc v ⟨st, memo, st', m', run⟩))),
      fun _ _ _ _ _ _ _ _ => lowerV2_stmt (B.statement _ _ _ (.hashWord kind _ _ _ _ _))⟩

end Solidity.ElabAgree.HoistBuiltinDecreases
