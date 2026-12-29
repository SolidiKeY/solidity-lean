import Solidity.Correctness.Elab.KnotStable.RankClosed.DecodeLexLift
import Solidity.Correctness.Elab.KnotStable.RankClosed.ScopedEntryRoute

/-!
# The decoder route from scoped member bounds

`decode_route` supplies `RankCompose.OpenRoutes.decode` from the scoped structural comparisons,
the guarded decoder comparisons and outputs in `R`.
-/
namespace Solidity.ElabKnotLaws.RankClosed.DecodeScopedRoute
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.HoistConditional ElabAgree.HoistBuiltinDecreases
open ElabAgree.HoistBuiltinDecreases.Decode
open Correctness.Lowering.Total

variable {α : Type} [WellFoundedRelation α] [FreshNames]
  {C : Contract} {R : RawExpr → RawExpr → Prop} {p : Call → ElabScope → α}

/-- The public request uses the guard on `abi.decode` alone. The generated copy, block and bytes
statements use the guard on `#abiDecode`. Both hoist callbacks use the scoped structural bounds
in the decoder's reader scope. -/
theorem decode_route (trans : Transitive α) (B : ScopedEntryRoute.MemberScoped C R p)
    (D : DecodeLexLift.DecodeBounds C R p) {k : DecodeKnot C} (out : OutputsWithin R k) :
    ∀ f args sc st memo, sc.funs.all (·.1 != f) = true →
      (f == "abi.decode" || f == abiDecodeName) = true →
      ∀ site, DecodeReached k (fun K => hoistDecode C K f args) sc st memo site →
        LowerV2 C p (.call f args) sc site.entry site.scope := by
  intro f args sc st memo free decoder
  refine reached_of_agree (LowerV2 C p (.call f args) sc) fun K same => ?_
  have agreeStmt (s : RawStmt)
      (low : WellFoundedRelation.rel (p (.stmt s) sc) (p (.hoist (.call f args)) sc)) :
      Agree sc (k (.stmt s)) (K (.stmt s)) :=
    same _ _ (lowerV2_stmt low)
  have S := ScopedEntryRoute.MemberScoped.structural B sc
  have hoist {a : RawExpr}
      (low : WellFoundedRelation.rel (p (.hoist a) sc) (p (.hoist (.call f args)) sc)) :
      Agree sc ((callBodyRec C k).hoist a) ((callBodyRec C K).hoist a) :=
    hoist_agree_closed
      (Low := fun i => WellFoundedRelation.rel (p i sc) (p (.hoist (.call f args)) sc))
      { operand := fun _ nc bound _ h => trans (S.operand _ nc _ h) bound
        named := fun name names operands bound => trans (S.named name names operands) bound
        statement := fun _ nc bound _ h => trans (S.statement _ nc _ h) bound }
      out (fun _ _ h => same _ _ (lowerV2_hoist h)) agreeStmt a low
  suffices Agree sc (hoistDecode C k f args) (hoistDecode C K f args) from this st memo
  simp only [Bool.or_eq_true, beq_iff_eq] at decoder
  rcases decoder with rfl | rfl
  · by_cases shape : ∃ b T, args = [b, T]
    · obtain ⟨b, T, rfl⟩ := shape
      exact abiDecodeWith_public_agree C _ _ _ _ _ _ _ _ sc b T fun single =>
        hoist (D.request _ _ _ free (.internal b T single))
    · exact abiDecodeWith_refusal_agree C _ _ _ _ _ _ _ _ sc _ _
        (fun _ b T h => shape ⟨b, T, h⟩) fun h => (h rfl).elim
  · by_cases shape : ∃ b T i n, args = [b, T, .num i, .num n]
    · obtain ⟨b, T, i, n, rfl⟩ := shape
      have stmt {s} (h : DecodeGenerated C R (.call abiDecodeName [b, T, .num i, .num n]) s) :
          Agree sc (k (.stmt s)) (K (.stmt s)) :=
        agreeStmt s (D.statement _ _ _ free h)
      refine abiDecodeWith_agree C _ _ _ _ _ _ _ _ sc _ b T i n ?_ ?_ ?_ ?_
      · exact fun _ _ => hoist (B.request _ _ _ (.operand (List.mem_cons_self ..)))
      · exact fun _ ordinary P b' run => memBytes_agree b' fun x =>
          stmt (.copy _ _ _ x ordinary (out _ _ _ run))
      · exact fun _ d ss src other hs => elabStmtsPWith_agree C _ _ sc ss fun s h =>
          stmt (.block (.of_source src) other hs h)
      · rintro _ ty d rfl dyn src
        exact decodeBytes_agree ty d _ n fun o L x j s h =>
          stmt (.bytes o L x j (.of_source src) dyn h)
    · exact abiDecodeWith_refusal_agree C _ _ _ _ _ _ _ _ sc _ _
        (fun h => absurd h (by decide)) fun _ b T i n h => shape ⟨b, T, i, n, h⟩

/-- info: 'Solidity.ElabKnotLaws.RankClosed.DecodeScopedRoute.decode_route' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms decode_route

end Solidity.ElabKnotLaws.RankClosed.DecodeScopedRoute
