import Solidity.Correctness.Elab.KnotStable.Hoist

/-! Compound assignment at the actual Hoist entry cut. Only the singleton
statement callback needs a decrease. Concrete ranks and whole-Hoist stability
remain obligations of the consuming lane. -/
namespace Solidity.ElabKnotLaws.Hoist

open Semantics

variable {C : Contract} [FreshNames]
variable {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]

attribute [local irreducible] hoistWith

/-- `l op= r` with a successful target guard reaches the original singleton
statement at `sc`. Its strict decrease derives callback agreement for every
context, counter and memo, including the complete callback refusal result. -/
theorem opAssign_success_entry_cut
    (μ : ElabV2.Call → ElabScope → α) (op : BinOp) (l r : RawExpr)
    (sc : ElabScope) (_pure_target : l.hasIncDec = false)
    (decrease : WellFoundedRelation.rel (μ (.stmt (.opAssign op l r)) sc)
      (μ (.hoist (.opAssign op l r)) sc)) :
    (knotF C (ElabV2.cut μ (μ (.hoist (.opAssign op l r)) sc)
      (knotWith μ C)) (.hoist (.opAssign op l r))).run sc =
    (knotF C (knotWith μ C) (.hoist (.opAssign op l r))).run sc := by
  funext st memo
  change hoistWith C (ElabAgree.callBodyRec C
      (ElabV2.cut μ (μ (.hoist (.opAssign op l r)) sc) (knotWith μ C)))
      (.opAssign op l r) sc st memo =
    hoistWith C (ElabAgree.callBodyRec C (knotWith μ C))
      (.opAssign op l r) sc st memo
  exact ElabAgree.hoistWith_opAssign_agree C _ _ sc op l r (by
    intro _
    change ElabAgree.Agree sc
      (elabStmtsPWith C (fun s => ElabV2.cut μ
        (μ (.hoist (.opAssign op l r)) sc) (knotWith μ C) (.stmt s)) [.opAssign op l r])
      (elabStmtsPWith C (fun s => knotWith μ C (.stmt s)) [.opAssign op l r])
    apply ElabAgree.elabStmtsPWith_agree C
    intro s hs st memo
    have same : s = .opAssign op l r := by simpa only [List.mem_singleton] using hs
    subst s
    simp only [ElabV2.cut, if_pos decrease]
    rfl) st memo

/-- All compound operators and operands at the measured knot's entry cut.
The effectful-target case reuses the refusal dispatch and needs no decrease;
the other case asks only for the precise reached statement's strict decrease.
This conditional local result does not construct a rank or prove totality. -/
theorem opAssign_entry_cut
    (μ : ElabV2.Call → ElabScope → α) (op : BinOp) (l r : RawExpr)
    (sc : ElabScope)
    (decrease : l.hasIncDec = false →
      WellFoundedRelation.rel (μ (.stmt (.opAssign op l r)) sc)
        (μ (.hoist (.opAssign op l r)) sc)) :
    (knotF C (ElabV2.cut μ (μ (.hoist (.opAssign op l r)) sc)
      (knotWith μ C)) (.hoist (.opAssign op l r))).run sc =
    (knotF C (knotWith μ C) (.hoist (.opAssign op l r))).run sc := by
  cases guard : l.hasIncDec with
  | false => exact opAssign_success_entry_cut μ op l r sc guard (decrease guard)
  | true =>
    apply opAssign_refusal_dispatch
    change l.hasIncDec = true
    exact guard

end Solidity.ElabKnotLaws.Hoist
