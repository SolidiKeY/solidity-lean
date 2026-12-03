import Solidity.Correctness.Elab.Congruence
import Solidity.Syntax.Elab.KnotV2
import Solidity.Syntax.Elab.MeasureV3.Foundation

/-! Body entry of the actual Call arm is independent of syntax potential.
Dispatch stability remains the three invocation premises of the call congruence. -/
namespace Solidity.ElabAgree
open Semantics
variable (C : Contract) [FreshNames]

/-- The callback record used verbatim by `knotF`, with a supplied full knot. -/
abbrev callBodyRec (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C)) : ElabRec C :=
  elabRecWithProducers C
    (elabRecWithCallbacks C
      (hoistWithCallbacks C (fun e => k (.hoist e)) (fun s => k (.stmt s))
        (fun f args res w targets ctor resNew selfFrame =>
          k (.callRet f args res w targets ctor resNew selfFrame)))
      (fun s => k (.stmt s))
      (fun f args res w targets ctor resNew selfFrame =>
        k (.callRet f args res w targets ctor resNew selfFrame)))
    (panicProducerWithCallbacks C (fun s => k (.stmt s))
      (fun f args res w targets ctor resNew selfFrame =>
        k (.callRet f args res w targets ctor resNew selfFrame)))

variable {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]

/-- Every statement of an entered body survives the actual parent's weighted
cut, including the production reader scopes of newly pushed recursive frames. -/
theorem callBody_cut_agree (p : ElabV2.Call → ElabScope → α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc sc' : ElabScope) (body : List RawStmt) (f : String) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (resW : Nat) (targets ctor resNew selfFrame : Bool)
    (ht : sc'.top = false)
    (h : (sc'.recs = sc.recs ∧ (ctor = true ∨
          ∃ i, sc.funs.findIdx? (·.1 == f) = some i ∧ sc'.funs = sc.funs.take i)) ∨
      (isRecursiveC C f = true ∧ sc.recs.find? (·.name == f) = none ∧
        ∃ rf : RecFrame, rf.name = f ∧ sc'.recs = rf :: sc.recs)) :
    Agree sc' ((callBodyRec C k).elabStmtsP body)
      ((callBodyRec C (ElabV2.cut (ElabV3.weightedRank C p)
        (ElabV3.weightedRank C p (.callRet f args res resW targets ctor resNew selfFrame) sc)
        k)).elabStmtsP body) := by
  apply elabStmtsPWith_agree
  intro s _ st memo
  have hlt := ElabV3.weightedRank_body C p sc sc' s f args res resW
    targets ctor resNew selfFrame ht h
  simp only [ElabV2.cut, if_pos hlt]
  rfl

/-- Actual Call-arm stability, conditional only on the memory, function-value
and scalar dispatch invocations. Agreement retains all numbering, context and
memo state; the congruence also covers recursive `runFrom` and memo hits. -/
theorem knotF_call_cut_agree (p : ElabV2.Call → ElabScope → α)
    (k : ElabV2.Knot ElabV2.Call (ElabV2.Call.Res C))
    (sc : ElabScope) (f : String) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (resW : Nat) (targets ctor resNew selfFrame : Bool)
    (hm : ∀ h ty as, (args = h :: as ∨ (h = .name f ∧ as = args)) →
      Agree sc ((callBodyRec C k).fnMemoryDispatch h ty as)
        ((callBodyRec C (ElabV2.cut (ElabV3.weightedRank C p)
          (ElabV3.weightedRank C p (.callRet f args res resW targets ctor resNew selfFrame) sc) k)).fnMemoryDispatch h ty as))
    (hv : ∀ h as, args = h :: as →
      Agree sc ((callBodyRec C k).callValue h as res resW resNew)
        ((callBodyRec C (ElabV2.cut (ElabV3.weightedRank C p)
          (ElabV3.weightedRank C p (.callRet f args res resW targets ctor resNew selfFrame) sc) k)).callValue h as res resW resNew))
    (hd : ∀ ty, Agree sc ((callBodyRec C k).fnDispatch f ty args res resW resNew)
      ((callBodyRec C (ElabV2.cut (ElabV3.weightedRank C p)
        (ElabV3.weightedRank C p (.callRet f args res resW targets ctor resNew selfFrame) sc) k)).fnDispatch f ty args res resW resNew)) :
    Agree sc (knotF C k (.callRet f args res resW targets ctor resNew selfFrame))
      (knotF C (ElabV2.cut (ElabV3.weightedRank C p)
        (ElabV3.weightedRank C p (.callRet f args res resW targets ctor resNew selfFrame) sc) k)
        (.callRet f args res resW targets ctor resNew selfFrame)) := by
  apply elabCallRetWith_agree
  apply elabCallRetCore_agree
  · exact hm
  · exact hv
  · exact hd
  · intro sc' body ht hr hs
    exact callBody_cut_agree C p k sc sc' body f args res resW targets ctor resNew selfFrame
      ht (Or.inl ⟨hr, hs⟩)
  · intro hrec hnone rf sc' body hn ht hr
    exact callBody_cut_agree C p k sc sc' body f args res resW targets ctor resNew selfFrame
      ht (Or.inr ⟨hrec, hnone, rf, hn, hr⟩)

end Solidity.ElabAgree
