import Solidity.Correctness.Elab.KnotStable.CallDispatchConditional
import Solidity.Correctness.Elab.Congruence

/-! The three dispatch premises plug into `elabCallRetCore_agree` unchanged:
with the remaining body and frame obligations, the full and cut records agree
on the parent call. -/
namespace Solidity.ElabAgree.CallDispatchConditional.Checks
open Semantics ElabV2
variable (C : Contract) [FreshNames]
variable {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]

example (μ : Call → ElabScope → α) (k : Knot Call (Call.Res C))
    (sc : ElabScope) (f : String) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (w : Nat) (targets ctor resNew selfFrame : Bool)
    (decreases : DispatchDecreases C μ
      (μ (.callRet f args res w targets ctor resNew selfFrame) sc)
      k sc f args res w resNew)
    (hin : ∀ sc' body, sc'.top = false → sc'.recs = sc.recs →
      (ctor = true ∨ ∃ i, sc.funs.findIdx? (·.1 == f) = some i ∧ sc'.funs = sc.funs.take i) →
      Agree sc' ((rec C k).elabStmtsP body)
        ((rec C (cut μ (μ (.callRet f args res w targets ctor resNew selfFrame) sc) k)).elabStmtsP body))
    (hfr : isRecursiveC C f = true → sc.recs.find? (·.name == f) = none →
      ∀ (rf : RecFrame) (sc' : ElabScope) body, rf.name = f → sc'.top = false →
        sc'.recs = rf :: sc.recs → Agree sc' ((rec C k).elabStmtsP body)
          ((rec C (cut μ (μ (.callRet f args res w targets ctor resNew selfFrame) sc) k)).elabStmtsP body)) :
    Agree sc (elabCallRetCore C (rec C k) f args res w targets ctor resNew selfFrame)
      (elabCallRetCore C (rec C (cut μ (μ (.callRet f args res w targets ctor resNew selfFrame) sc) k))
        f args res w targets ctor resNew selfFrame) :=
  have d := dispatch_premises_cut C μ k sc f args res w targets ctor resNew selfFrame decreases
  elabCallRetCore_agree C _ _ sc f args res w targets ctor resNew selfFrame d.1 d.2.1 d.2.2 hin hfr

end Solidity.ElabAgree.CallDispatchConditional.Checks
