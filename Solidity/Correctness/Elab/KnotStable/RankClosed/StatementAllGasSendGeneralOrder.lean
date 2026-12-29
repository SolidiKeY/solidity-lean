import Solidity.Correctness.Elab.KnotStable.RankClosed.AnyHoistV2
import Solidity.Correctness.Elab.KnotStable.StmtDecreases.ValueCall

/-! Decrease of an all-gas value send in a decidable well-founded order.
`anyValueSendV2` uses `send_route` for preparation and `gas_final` for the
eligible `receive` call, the outcome writes and the plain-send fallback. -/
namespace Solidity.ElabKnotLaws.RankClosed.StatementAllGasSendGeneralOrder
open Semantics ElabV2 ElabAgree StmtDecreases
open ElabAgree.HoistCallTailDecreases (Requests)
open AnyHoistV2 (WithinV2 low_hoistsV2)

variable [FreshNames] {C : Contract} {R : RawExpr → RawExpr → Prop}
  {α : Type} [WellFoundedRelation α] [DecidableRel (WellFoundedRelation.rel (α := α))]
  {p : Call → ElabScope → α}

/-- **`(x, ) = r.call{value: a}("");`**: bounds for the receiver and amount hoists, the eligible
receive callback and the outcome assignments. -/
theorem anyValueSendV2 (out : WithinV2 C R p) (T : Option RawTy) (x r a : RawExpr) (sc st memo)
    (receiver : ∀ Γ x' r' a', Prepared C sc Γ (.send T x r a true) (.send T x' r' a' true) →
      ∀ i, Requests C R r' i → WellFoundedRelation.rel (p i sc) (p (.stmt (.send T x r a true)) sc))
    (amount : ∀ Γ x' r' a', Prepared C sc Γ (.send T x r a true) (.send T x' r' a' true) →
      ∀ i, Requests C R a' i → WellFoundedRelation.rel (p i sc) (p (.stmt (.send T x r a true)) sc))
    (body : ∀ Γ x' r' a', Prepared C sc Γ (.send T x r a true) (.send T x' r' a' true) →
      ∀ v, R a' v → ∀ d, sc.funs.find? (·.1 == "receive") = some ("receive", d) →
      (d.params.isEmpty && d.rets.isEmpty && d.mods.isEmpty) = true →
        WellFoundedRelation.rel
          (p (.callRet "receive" [v] none 256 true false false true) (receiveReader d sc))
          (p (.stmt (.send T x r a true)) sc))
    (write : ∀ Γ x' r' a', Prepared C sc Γ (.send T x r a true) (.send T x' r' a' true) → ∀ b,
      WellFoundedRelation.rel (p (.stmt (.assign x' (.bool b))) sc)
        (p (.stmt (.send T x r a true)) sc))
    (nested : ∀ Γ x' r' a', Prepared C sc Γ (.send T x r a true) (.send T x' r' a' true) →
      WellFoundedRelation.rel (p (.stmt (.assign x' (.bool false))) {sc with top := false})
        (p (.stmt (.send T x r a true)) sc)) :
    StmtArmConditional.StmtSelectedDecreasesAt C p (.send T x r a true) sc st memo := by
  refine send_route T x r a true sc st memo ?_ ?_
  · intro x' r' a' prep e selected
    rcases selected with same | same
    · rw [same]
      exact low_hoistsV2 out (receiver _ x' r' a' prep)
    · rw [same]
      exact low_hoistsV2 out (amount _ x' r' a' prep)
  · intro x' r' a' prep c v reached st' memo'
    refine gas_final T x' c v sc st' memo' ⟨?_, ?_, ?_⟩
    · intro d found plain callbackState callbackMemo
      obtain ⟨_, _, _, _, _, run⟩ := reached
      have level : (receiveReader d sc).callRank C false = sc.callRank C false := by
        simp [ElabScope.callRank, receiveReader, ElabScope.unframedCount]
      change Prod.Lex _ _ ((receiveReader d sc).callRank C false, _) (sc.callRank C false, _)
      rw [level]
      exact Prod.Lex.right _ (body _ x' r' a' prep v (out a' sc _ ⟨_, _, _, _, run⟩) d found plain)
    · exact fun b _ _ => Prod.Lex.right _ (write _ x' r' a' prep b)
    · exact fun _ _ => V2.under_branch rfl rfl rfl (nested _ x' r' a' prep)

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementAllGasSendGeneralOrder.anyValueSendV2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms anyValueSendV2

end Solidity.ElabKnotLaws.RankClosed.StatementAllGasSendGeneralOrder
